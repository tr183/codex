import Lex.Panels

open Finset

namespace Lex.PanelsJoint

open Lex.Panels

theorem fiber_split {ι κ : Type*} (I : Finset ι) (K : Finset κ) (f : ι → κ → ℚ) (p : ι → κ → Prop)
    [∀ i k, Decidable (p i k)] (vt vf : ℚ) :
    ∑ i ∈ I, ∑ k ∈ K, f i k * (if p i k then vt else vf)
      = (∑ i ∈ I, ∑ k ∈ K, f i k) * vf + (∑ i ∈ I, ∑ k ∈ K, if p i k then f i k else 0) * (vt - vf) := by
  rw [sum_mul, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_mul, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  split_ifs <;> ring

def zClash (μ : Triple → ℚ) (z : ℕ) : ℚ := ∑ a ∈ PA, ∑ b ∈ PB, if Clash (a, b, z) then μ (a, b, z) else 0

def aClash (μ : Triple → ℚ) (a : ℕ) : ℚ := ∑ b ∈ PB, ∑ z ∈ PZ, if Clash (a, b, z) then μ (a, b, z) else 0

def bClash (μ : Triple → ℚ) (b : ℕ) : ℚ := ∑ a ∈ PA, ∑ z ∈ PZ, if Clash (a, b, z) then μ (a, b, z) else 0

def valZ (μ : Triple → ℚ) (v : ℕ → Bool → ℚ) : ℚ :=
  ∑ z ∈ PZ, ∑ a ∈ PA, ∑ b ∈ PB, μ (a, b, z) * (if Clash (a, b, z) then v z true else v z false)

def valA (μ : Triple → ℚ) (v : ℕ → Bool → ℚ) : ℚ :=
  ∑ a ∈ PA, ∑ b ∈ PB, ∑ z ∈ PZ, μ (a, b, z) * (if Clash (a, b, z) then v a true else v a false)

def valB (μ : Triple → ℚ) (v : ℕ → Bool → ℚ) : ℚ :=
  ∑ b ∈ PB, ∑ a ∈ PA, ∑ z ∈ PZ, μ (a, b, z) * (if Clash (a, b, z) then v b true else v b false)

theorem valZ_eq (μ : Triple → ℚ) (v : ℕ → Bool → ℚ) :
    valZ μ v = ∑ z ∈ PZ, (zMass μ z * v z false + zClash μ z * (v z true - v z false)) := by
  unfold valZ zMass zClash
  exact sum_congr rfl fun z _ => fiber_split PA PB (fun a b => μ (a, b, z)) (fun a b => Clash (a, b, z)) _ _

theorem valA_eq (μ : Triple → ℚ) (v : ℕ → Bool → ℚ) :
    valA μ v = ∑ a ∈ PA, (aMass μ a * v a false + aClash μ a * (v a true - v a false)) := by
  unfold valA aMass aClash
  exact sum_congr rfl fun a _ => fiber_split PB PZ (fun b z => μ (a, b, z)) (fun b z => Clash (a, b, z)) _ _

theorem valB_eq (μ : Triple → ℚ) (v : ℕ → Bool → ℚ) :
    valB μ v = ∑ b ∈ PB, (bMass μ b * v b false + bClash μ b * (v b true - v b false)) := by
  unfold valB bMass bClash
  exact sum_congr rfl fun b _ => fiber_split PA PZ (fun a z => μ (a, b, z)) (fun a z => Clash (a, b, z)) _ _

theorem term_le (m c c' vt vf : ℚ) (hc : c' ≤ c) (hv : vt ≤ vf) :
    m * vf + c * (vt - vf) ≤ m * vf + c' * (vt - vf) := by nlinarith

theorem valZ_le (μ ν : Triple → ℚ) (v : ℕ → Bool → ℚ) (hm : ∀ z ∈ PZ, zMass μ z = zMass ν z)
    (hc : ∀ z ∈ PZ, zClash ν z ≤ zClash μ z) (hv : ∀ z, v z true ≤ v z false) : valZ μ v ≤ valZ ν v := by
  rw [valZ_eq, valZ_eq]
  refine sum_le_sum fun z hz => ?_
  rw [hm z hz]; exact term_le _ _ _ _ _ (hc z hz) (hv z)

theorem valA_le (μ ν : Triple → ℚ) (v : ℕ → Bool → ℚ) (hm : ∀ a ∈ PA, aMass μ a = aMass ν a)
    (hc : ∀ a ∈ PA, aClash ν a ≤ aClash μ a) (hv : ∀ a, v a true ≤ v a false) : valA μ v ≤ valA ν v := by
  rw [valA_eq, valA_eq]
  refine sum_le_sum fun a ha => ?_
  rw [hm a ha]; exact term_le _ _ _ _ _ (hc a ha) (hv a)

theorem valB_le (μ ν : Triple → ℚ) (v : ℕ → Bool → ℚ) (hm : ∀ b ∈ PB, bMass μ b = bMass ν b)
    (hc : ∀ b ∈ PB, bClash ν b ≤ bClash μ b) (hv : ∀ b, v b true ≤ v b false) : valB μ v ≤ valB ν v := by
  rw [valB_eq, valB_eq]
  refine sum_le_sum fun b hb => ?_
  rw [hm b hb]; exact term_le _ _ _ _ _ (hc b hb) (hv b)

def wInd (_ : Triple) : ℕ := 1
def muInd (t : Triple) : ℚ := (wInd t : ℚ) / 8000

theorem ite_cast (C : Prop) [Decidable C] (w : ℕ) (c : ℚ) :
    (if C then (w : ℚ) / c else 0) = ((if C then w else 0 : ℕ) : ℚ) / c := by
  split_ifs <;> simp

theorem wInd_A : ∀ a ∈ PA, ∑ b ∈ PB, ∑ z ∈ PZ, wInd (a, b, z) = 400 := by decide +kernel
theorem wInd_B : ∀ b ∈ PB, ∑ a ∈ PA, ∑ z ∈ PZ, wInd (a, b, z) = 400 := by decide +kernel
theorem wInd_Z : ∀ z ∈ PZ, ∑ a ∈ PA, ∑ b ∈ PB, wInd (a, b, z) = 400 := by decide +kernel
theorem wInd_clash : ∑ t ∈ Triples.filter Clash, wInd t = 7680 := by decide +kernel

theorem ind_A : ∀ a ∈ PA, aMass muInd a = 1 / 20 := by
  intro a ha; unfold aMass muInd
  rw [sum2_div_cast PB PZ (fun b z => wInd (a, b, z)), wInd_A a ha]; norm_num
theorem ind_B : ∀ b ∈ PB, bMass muInd b = 1 / 20 := by
  intro b hb; unfold bMass muInd
  rw [sum2_div_cast PA PZ (fun a z => wInd (a, b, z)), wInd_B b hb]; norm_num
theorem ind_Z : ∀ z ∈ PZ, zMass muInd z = 1 / 20 := by
  intro z hz; unfold zMass muInd
  rw [sum2_div_cast PA PB (fun a b => wInd (a, b, z)), wInd_Z z hz]; norm_num

theorem ind_clash : clashMass muInd = 24 / 25 := by
  unfold clashMass muInd; rw [sum_div_cast, wInd_clash]; norm_num

theorem cnt_A : ∀ a ∈ PA, 40 * (∑ b ∈ PB, ∑ z ∈ PZ, if Clash (a, b, z) then wCal (a, b, z) else 0)
    ≤ 3 * (∑ b ∈ PB, ∑ z ∈ PZ, if Clash (a, b, z) then wInd (a, b, z) else 0) := by decide +kernel
theorem cnt_B : ∀ b ∈ PB, 40 * (∑ a ∈ PA, ∑ z ∈ PZ, if Clash (a, b, z) then wCal (a, b, z) else 0)
    ≤ 3 * (∑ a ∈ PA, ∑ z ∈ PZ, if Clash (a, b, z) then wInd (a, b, z) else 0) := by decide +kernel
theorem cnt_Z : ∀ z ∈ PZ, 40 * (∑ a ∈ PA, ∑ b ∈ PB, if Clash (a, b, z) then wCal (a, b, z) else 0)
    ≤ 3 * (∑ a ∈ PA, ∑ b ∈ PB, if Clash (a, b, z) then wInd (a, b, z) else 0) := by decide +kernel

theorem cnt_Z_strict : 416 ∈ PZ ∧ (∑ a ∈ PA, ∑ b ∈ PB, if Clash (a, b, 416) then wCal (a, b, 416) else 0) = 0 ∧
    0 < (∑ a ∈ PA, ∑ b ∈ PB, if Clash (a, b, 416) then wInd (a, b, 416) else 0) := by decide +kernel

theorem cast2 {ι κ : Type*} (I : Finset ι) (K : Finset κ) (C : ι → κ → Prop) [∀ i k, Decidable (C i k)]
    (w : ι → κ → ℕ) (c : ℚ) :
    (∑ i ∈ I, ∑ k ∈ K, if C i k then (w i k : ℚ) / c else 0)
      = ((∑ i ∈ I, ∑ k ∈ K, (if C i k then w i k else 0) : ℕ) : ℚ) / c := by
  rw [← sum2_div_cast]
  exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => ite_cast _ _ _

theorem le_of_cnt {S T : ℕ} (h : 40 * S ≤ 3 * T) : (S : ℚ) / 600 ≤ (T : ℚ) / 8000 := by
  have : (40 : ℚ) * S ≤ 3 * T := by exact_mod_cast h
  rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; nlinarith

theorem cal_le_ind_A : ∀ a ∈ PA, aClash muCal a ≤ aClash muInd a := by
  intro a ha; unfold aClash muCal muInd
  rw [cast2 PB PZ (fun b z => Clash (a, b, z)) (fun b z => wCal (a, b, z)),
    cast2 PB PZ (fun b z => Clash (a, b, z)) (fun b z => wInd (a, b, z))]
  exact le_of_cnt (cnt_A a ha)
theorem cal_le_ind_B : ∀ b ∈ PB, bClash muCal b ≤ bClash muInd b := by
  intro b hb; unfold bClash muCal muInd
  rw [cast2 PA PZ (fun a z => Clash (a, b, z)) (fun a z => wCal (a, b, z)),
    cast2 PA PZ (fun a z => Clash (a, b, z)) (fun a z => wInd (a, b, z))]
  exact le_of_cnt (cnt_B b hb)
theorem cal_le_ind_Z : ∀ z ∈ PZ, zClash muCal z ≤ zClash muInd z := by
  intro z hz; unfold zClash muCal muInd
  rw [cast2 PA PB (fun a b => Clash (a, b, z)) (fun a b => wCal (a, b, z)),
    cast2 PA PB (fun a b => Clash (a, b, z)) (fun a b => wInd (a, b, z))]
  exact le_of_cnt (cnt_Z z hz)

theorem cal_beats_ind (v : ℕ → Bool → ℚ) (hv : ∀ j, v j true ≤ v j false) :
    valA muInd v ≤ valA muCal v ∧ valB muInd v ≤ valB muCal v ∧ valZ muInd v ≤ valZ muCal v :=
  ⟨valA_le _ _ v (fun a ha => by rw [ind_A a ha, cal_A a ha]) cal_le_ind_A hv,
   valB_le _ _ v (fun b hb => by rw [ind_B b hb, cal_B b hb]) cal_le_ind_B hv,
   valZ_le _ _ v (fun z hz => by rw [ind_Z z hz, cal_Z z hz]) cal_le_ind_Z hv⟩

theorem cal_beats_ind_strict (v : ℕ → Bool → ℚ) (hv : ∀ j, v j true < v j false) :
    valZ muInd v < valZ muCal v := by
  rw [valZ_eq, valZ_eq]
  obtain ⟨h416, h0, hpos⟩ := cnt_Z_strict
  refine sum_lt_sum (fun z hz => ?_) ⟨416, h416, ?_⟩
  · rw [ind_Z z hz, cal_Z z hz]; exact term_le _ _ _ _ _ (cal_le_ind_Z z hz) (hv z).le
  · rw [ind_Z 416 h416, cal_Z 416 h416]
    have hc : zClash muCal 416 = 0 := by
      unfold zClash muCal
      rw [cast2 PA PB (fun a b => Clash (a, b, 416)) (fun a b => wCal (a, b, 416)), h0]; simp
    have hi : 0 < zClash muInd 416 := by
      unfold zClash muInd
      rw [cast2 PA PB (fun a b => Clash (a, b, 416)) (fun a b => wInd (a, b, 416))]
      have : (0 : ℚ) < ((∑ a ∈ PA, ∑ b ∈ PB, (if Clash (a, b, 416) then wInd (a, b, 416) else 0) : ℕ) : ℚ) := by
        exact_mod_cast hpos
      positivity
    rw [hc]; have := hv 416; nlinarith

theorem ind_idle (v : ℕ → Bool → ℚ) (hv : ∀ j, v j true = v j false) :
    valA muInd v = valA muCal v ∧ valB muInd v = valB muCal v ∧ valZ muInd v = valZ muCal v := by
  refine ⟨?_, ?_, ?_⟩
  · rw [valA_eq, valA_eq]; refine sum_congr rfl fun a ha => ?_; rw [ind_A a ha, cal_A a ha, hv a]; ring
  · rw [valB_eq, valB_eq]; refine sum_congr rfl fun b hb => ?_; rw [ind_B b hb, cal_B b hb, hv b]; ring
  · rw [valZ_eq, valZ_eq]; refine sum_congr rfl fun z hz => ?_; rw [ind_Z z hz, cal_Z z hz, hv z]; ring

theorem wCal_clashZ : ∀ z ∈ PZ, (∑ a ∈ PA, ∑ b ∈ PB, if Clash (a, b, z) then wCal (a, b, z) else 0)
    = if X z ∧ Y z then 30 else 0 := by decide +kernel
theorem wEq_clashZ : ∀ z ∈ PZ, (∑ a ∈ PA, ∑ b ∈ PB, if Clash (a, b, z) then wEq (a, b, z) else 0) = 0 := by
  decide +kernel
theorem wBN_clashZ : ∀ z ∈ PZ, (∑ a ∈ PA, ∑ b ∈ PB, if Clash (a, b, z) then wBN (a, b, z) else 0)
    = if X z ∧ Y z then 30 else 0 := by decide +kernel

theorem calZ_clash : ∀ z ∈ PZ, zClash muCal z = if X z ∧ Y z then 1 / 20 else 0 := by
  intro z hz; unfold zClash muCal
  rw [cast2 PA PB (fun a b => Clash (a, b, z)) (fun a b => wCal (a, b, z)), wCal_clashZ z hz]
  split_ifs <;> norm_num
theorem eqZ_clash : ∀ z ∈ PZ, zClash muEq z = 0 := by
  intro z hz; unfold zClash muEq
  rw [cast2 PA PB (fun a b => Clash (a, b, z)) (fun a b => wEq (a, b, z)), wEq_clashZ z hz]; simp
theorem bnZ_clash : ∀ z ∈ PZ, zClash muBN z = if X z ∧ Y z then 1 / 8 else 0 := by
  intro z hz; unfold zClash muBN
  rw [cast2 PA PB (fun a b => Clash (a, b, z)) (fun a b => wBN (a, b, z)), wBN_clashZ z hz]
  split_ifs <;> norm_num

theorem keep_le_cal (μ : Triple → ℚ) (h0 : ∀ t, 0 ≤ μ t) (hZ : ∀ z ∈ PZ, zMass μ z = 1 / 20)
    (v : ℕ → Bool → ℚ) (hv : ∀ z, v z true ≤ v z false) : valZ μ v ≤ valZ muCal v := by
  refine valZ_le μ muCal v (fun z hz => by rw [hZ z hz, cal_Z z hz]) (fun z hz => ?_) hv
  rw [calZ_clash z hz]
  split_ifs with hb
  · rw [← hZ z hz]; unfold zClash zMass
    apply le_of_eq; apply sum_congr rfl; intro a ha; apply sum_congr rfl; intro b hb'
    simp [clash_of_both a ha b hb' z hz hb]
  · unfold zClash
    exact sum_nonneg fun a _ => sum_nonneg fun b _ => by split_ifs <;> simp [h0]

def vT (u : ℚ → ℚ) (eb en e1 : ℚ) (z : ℕ) (s : Bool) : ℚ :=
  let e := if X z ∧ Y z then eb else if ¬ X z ∧ ¬ Y z then en else e1
  e * u (if s then 8 else 10) + (1 - e) * u (if s then 108 else 110)

theorem zCards : (PZ.filter (fun z => X z ∧ Y z)).card = 4 ∧
    ((PZ.filter (fun z => ¬ (X z ∧ Y z))).filter (fun z => ¬ X z ∧ ¬ Y z)).card = 4 ∧
    ((PZ.filter (fun z => ¬ (X z ∧ Y z))).filter (fun z => ¬ (¬ X z ∧ ¬ Y z))).card = 12 := by decide +kernel

theorem sum_type (A B C : ℚ) :
    ∑ z ∈ PZ, (if X z ∧ Y z then A else if ¬ X z ∧ ¬ Y z then B else C) = 4 * A + 4 * B + 12 * C := by
  rw [sum_ite, sum_ite, filter_filter, filter_filter, sum_const, sum_const, sum_const]
  have h1 := zCards.1
  have h2 := zCards.2.1
  have h3 := zCards.2.2
  rw [filter_filter] at h2 h3
  rw [h1, h2, h3]; simp only [nsmul_eq_mul]; push_cast; ring

theorem val_cal (u : ℚ → ℚ) (eb en e1 : ℚ) : valZ muCal (vT u eb en e1) = EU u (1 / 5) eb en e1 := by
  rw [valZ_eq]
  have : ∀ z ∈ PZ, zMass muCal z * vT u eb en e1 z false
      + zClash muCal z * (vT u eb en e1 z true - vT u eb en e1 z false)
      = if X z ∧ Y z then (eb * u 8 + (1 - eb) * u 108) / 20
        else if ¬ X z ∧ ¬ Y z then (en * u 10 + (1 - en) * u 110) / 20
        else (e1 * u 10 + (1 - e1) * u 110) / 20 := by
    intro z hz
    rw [cal_Z z hz, calZ_clash z hz]; unfold vT
    by_cases hx : X z <;> by_cases hy : Y z <;> simp [hx, hy] <;> ring
  rw [sum_congr rfl this, sum_type]; unfold EU; ring

theorem val_eq (u : ℚ → ℚ) (eb en e1 : ℚ) : valZ muEq (vT u eb en e1) = EU u 0 eb en e1 := by
  rw [valZ_eq]
  have : ∀ z ∈ PZ, zMass muEq z * vT u eb en e1 z false
      + zClash muEq z * (vT u eb en e1 z true - vT u eb en e1 z false)
      = if X z ∧ Y z then 0 else if ¬ X z ∧ ¬ Y z then 0 else (e1 * u 10 + (1 - e1) * u 110) / 12 := by
    intro z hz
    rw [eqIncl_Z z hz, eqZ_clash z hz]; unfold vT
    by_cases hx : X z <;> by_cases hy : Y z <;> simp [Panels.One, hx, hy] <;> ring
  rw [sum_congr rfl this, sum_type]; unfold EU; ring

theorem val_bn (u : ℚ → ℚ) (eb en e1 : ℚ) : valZ muBN (vT u eb en e1) = EU u (1 / 2) eb en e1 := by
  rw [valZ_eq]
  have : ∀ z ∈ PZ, zMass muBN z * vT u eb en e1 z false
      + zClash muBN z * (vT u eb en e1 z true - vT u eb en e1 z false)
      = if X z ∧ Y z then (eb * u 8 + (1 - eb) * u 108) / 8
        else if ¬ X z ∧ ¬ Y z then (en * u 10 + (1 - en) * u 110) / 8 else 0 := by
    intro z hz
    rw [bn_Z z hz, bnZ_clash z hz]; unfold vT
    by_cases hx : X z <;> by_cases hy : Y z <;> simp [Panels.One, hx, hy] <;> ring
  rw [sum_congr rfl this, sum_type]; unfold EU; ring

theorem vT_mono (u : ℚ → ℚ) (hu : Monotone u) {eb en e1 : ℚ} (hb : 0 ≤ eb ∧ eb ≤ 1) (hn : 0 ≤ en ∧ en ≤ 1)
    (h1 : 0 ≤ e1 ∧ e1 ≤ 1) (z : ℕ) : vT u eb en e1 z true ≤ vT u eb en e1 z false := by
  have a1 := hu (show (8 : ℚ) ≤ 10 by norm_num)
  have a2 := hu (show (108 : ℚ) ≤ 110 by norm_num)
  unfold vT
  by_cases hx : X z <;> by_cases hy : Y z <;> simp [hx, hy] <;> nlinarith

theorem valZ_neg (μ : Triple → ℚ) (v : ℕ → Bool → ℚ) : valZ μ (fun z s => -v z s) = -valZ μ v := by
  unfold valZ; rw [← sum_neg_distrib]
  apply sum_congr rfl; intro z _; rw [← sum_neg_distrib]
  apply sum_congr rfl; intro a _; rw [← sum_neg_distrib]
  apply sum_congr rfl; intro b _
  split_ifs <;> ring

theorem keep_below_ten (μ : Triple → ℚ) (h0 : ∀ t, 0 ≤ μ t) (hZ : ∀ z ∈ PZ, zMass μ z = 1 / 20)
    {eb en e1 : ℚ} (hb : 0 ≤ eb) (hn : 0 ≤ en) (h1 : 0 ≤ e1) :
    eb / 5 ≤ valZ μ (vT (fun w => if w < 10 then 1 else 0) eb en e1) ∧
      valZ muEq (vT (fun w => if w < 10 then 1 else 0) eb en e1) = 0 := by
  constructor
  · have hv : ∀ z, -vT (fun w : ℚ => if w < 10 then (1 : ℚ) else 0) eb en e1 z true
        ≤ -vT (fun w : ℚ => if w < 10 then (1 : ℚ) else 0) eb en e1 z false := by
      intro z; unfold vT
      by_cases hx : X z <;> by_cases hy : Y z <;> simp [hx, hy] <;> norm_num <;> linarith
    have h := keep_le_cal μ h0 hZ
      (fun z s => -vT (fun w : ℚ => if w < 10 then (1 : ℚ) else 0) eb en e1 z s) hv
    rw [valZ_neg, valZ_neg, val_cal, below_ten] at h
    linarith
  · rw [val_eq, below_ten]; ring

theorem complete_beaten_L (μ : Triple → ℚ) (h0 : ∀ t, 0 ≤ μ t) (hZ : ∀ z ∈ PZ, zMass μ z = 1 / 20)
    (u : ℚ → ℚ) (hu : Monotone u) :
    valZ μ (vT u (54 / 125) (47 / 125) (124 / 375)) ≤ valZ muEq (vT u (54 / 125) (47 / 125) (124 / 375)) := by
  calc valZ μ (vT u (54 / 125) (47 / 125) (124 / 375))
      ≤ valZ muCal (vT u (54 / 125) (47 / 125) (124 / 375)) :=
        keep_le_cal μ h0 hZ _ (vT_mono u hu (by norm_num) (by norm_num) (by norm_num))
    _ = EU u (1 / 5) (54 / 125) (47 / 125) (124 / 375) := val_cal _ _ _ _
    _ ≤ EU u 0 (54 / 125) (47 / 125) (124 / 375) := L_lower_r_better u hu (by norm_num)
    _ = valZ muEq (vT u (54 / 125) (47 / 125) (124 / 375)) := (val_eq _ _ _ _).symm

theorem complete_beaten_L_strict (μ : Triple → ℚ) (h0 : ∀ t, 0 ≤ μ t) (hZ : ∀ z ∈ PZ, zMass μ z = 1 / 20) :
    valZ μ (vT id (54 / 125) (47 / 125) (124 / 375)) < valZ muEq (vT id (54 / 125) (47 / 125) (124 / 375)) := by
  calc valZ μ (vT id (54 / 125) (47 / 125) (124 / 375))
      ≤ valZ muCal (vT id (54 / 125) (47 / 125) (124 / 375)) :=
        keep_le_cal μ h0 hZ _ (vT_mono id monotone_id (by norm_num) (by norm_num) (by norm_num))
    _ = EU id (1 / 5) (54 / 125) (47 / 125) (124 / 375) := val_cal _ _ _ _
    _ < EU id 0 (54 / 125) (47 / 125) (124 / 375) := L_strict (by norm_num)
    _ = valZ muEq (vT id (54 / 125) (47 / 125) (124 / 375)) := (val_eq _ _ _ _).symm

theorem complete_beaten_H_mean (μ : Triple → ℚ) (h0 : ∀ t, 0 ≤ μ t) (hZ : ∀ z ∈ PZ, zMass μ z = 1 / 20) :
    valZ μ (vT id (41 / 125) (34 / 125) (2 / 5)) < valZ muBN (vT id (41 / 125) (34 / 125) (2 / 5)) := by
  calc valZ μ (vT id (41 / 125) (34 / 125) (2 / 5))
      ≤ valZ muCal (vT id (41 / 125) (34 / 125) (2 / 5)) :=
        keep_le_cal μ h0 hZ _ (vT_mono id monotone_id (by norm_num) (by norm_num) (by norm_num))
    _ = EU id (1 / 5) (41 / 125) (34 / 125) (2 / 5) := val_cal _ _ _ _
    _ < EU id (1 / 2) (41 / 125) (34 / 125) (2 / 5) := by unfold EU; norm_num
    _ = valZ muBN (vT id (41 / 125) (34 / 125) (2 / 5)) := (val_bn _ _ _ _).symm

theorem means : EU id (1 / 5) (54 / 125) (47 / 125) (124 / 375) = 368 / 5 ∧
    EU id (1 / 5) (41 / 125) (34 / 125) (2 / 5) = 368 / 5 ∧
    EU id 0 (54 / 125) (47 / 125) (124 / 375) = 1154 / 15 ∧ EU id (1 / 2) (41 / 125) (34 / 125) (2 / 5) = 79 := by
  unfold EU; norm_num

end Lex.PanelsJoint
