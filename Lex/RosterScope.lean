import Lex.LineageCharter
import Lex.Elections

namespace Lex.RosterScope

open Finset

def Sup {L : Type*} (v : (ℝ → ℝ) → L → ℝ) (a b : L) : Prop :=
  (∀ φ, Chooser φ → v φ b ≤ v φ a) ∧ v id b < v id a

theorem sup_trans {L : Type*} {v : (ℝ → ℝ) → L → ℝ} {a b c : L} (h1 : Sup v a b) (h2 : Sup v b c) : Sup v a c :=
  ⟨fun φ hφ => le_trans (h2.1 φ hφ) (h1.1 φ hφ), lt_trans h2.2 h1.2⟩

theorem sup_asymm {L : Type*} {v : (ℝ → ℝ) → L → ℝ} {a b : L} (h1 : Sup v a b) : ¬ Sup v b a :=
  fun h2 => lt_asymm h1.2 h2.2

theorem chord {φ : ℝ → ℝ} (hφ : Chooser φ) (x : ℝ) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    (1 - t) * φ 0 + t * φ x ≤ φ (t * x) := by
  have h := hφ.2.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ x) (by linarith : (0 : ℝ) ≤ 1 - t) t0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add] at h
  exact h

inductive L
  | X
  | Y
  | Z
  | D
  deriving DecidableEq

noncomputable def wA : L → ℝ
  | .X => 1
  | _ => 0

noncomputable def wB : L → ℝ
  | .Y => 4 / 5
  | _ => 0

noncomputable def wC : L → ℝ
  | .Z => 11 / 10
  | .D => 1 / 10
  | _ => 0

def sent : L → Bool
  | .Z => true
  | .D => true
  | _ => false

noncomputable def vOut (φ : ℝ → ℝ) (l : L) : ℝ := φ (wA l) + φ (wB l)

noncomputable def vIn (φ : ℝ → ℝ) (l : L) : ℝ := φ (wA l) / 2 + φ (wC l) / 2 + φ (wB l)

noncomputable def pairV (a b : L) : (ℝ → ℝ) → L → ℝ := if sent a || sent b then vIn else vOut

theorem xy_out : Sup vOut .X .Y := by
  refine ⟨fun φ hφ => ?_, ?_⟩
  · simp only [vOut, wA, wB]
    have := hφ.1 (show (4 / 5 : ℝ) ≤ 1 by norm_num)
    linarith
  · simp only [vOut, wA, wB, id]; norm_num

theorem yz_in : Sup vIn .Y .Z := by
  refine ⟨fun φ hφ => ?_, ?_⟩
  · simp only [vIn, wA, wB, wC]
    have h1 := chord hφ (11 / 10) (show (0 : ℝ) ≤ 8 / 11 by norm_num) (by norm_num)
    have h2 := hφ.1 (show (0 : ℝ) ≤ 11 / 10 by norm_num)
    norm_num at h1
    nlinarith
  · simp only [vIn, wA, wB, wC, id]; norm_num

theorem zx_in : Sup vIn .Z .X := by
  refine ⟨fun φ hφ => ?_, ?_⟩
  · simp only [vIn, wA, wB, wC]
    have := hφ.1 (show (1 : ℝ) ≤ 11 / 10 by norm_num)
    linarith
  · simp only [vIn, wA, wB, wC, id]; norm_num

theorem yx_in : Sup vIn .Y .X := by
  refine ⟨fun φ hφ => ?_, ?_⟩
  · simp only [vIn, wA, wB, wC]
    have h1 := chord hφ 1 (show (0 : ℝ) ≤ 4 / 5 by norm_num) (by norm_num)
    have h2 := hφ.1 (show (0 : ℝ) ≤ 1 by norm_num)
    norm_num at h1
    nlinarith
  · simp only [vIn, wA, wB, wC, id]; norm_num

theorem xd_in : Sup vIn .X .D := by
  refine ⟨fun φ hφ => ?_, ?_⟩
  · simp only [vIn, wA, wB, wC]
    have := hφ.1 (show (1 / 10 : ℝ) ≤ 1 by norm_num)
    linarith
  · simp only [vIn, wA, wB, wC, id]; norm_num

theorem yd_in : Sup vIn .Y .D := by
  refine ⟨fun φ hφ => ?_, ?_⟩
  · simp only [vIn, wA, wB, wC]
    have h1 := hφ.1 (show (1 / 10 : ℝ) ≤ 4 / 5 by norm_num)
    have h2 := hφ.1 (show (0 : ℝ) ≤ 1 / 10 by norm_num)
    linarith
  · simp only [vIn, wA, wB, wC, id]; norm_num

theorem pair_cycle : Sup (pairV .X .Y) .X .Y ∧ Sup (pairV .Y .Z) .Y .Z ∧ Sup (pairV .Z .X) .Z .X := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [pairV, sent] using xy_out
  · simpa [pairV, sent] using yz_in
  · simpa [pairV, sent] using zx_in

theorem pair_all_rejected : ∀ l ∈ [L.X, L.Y, L.Z], ∃ m ∈ [L.X, L.Y, L.Z], Sup (pairV m l) m l := by
  obtain ⟨h1, h2, h3⟩ := pair_cycle
  intro l hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl
  · exact ⟨.Z, by simp, h3⟩
  · exact ⟨.X, by simp, h1⟩
  · exact ⟨.Y, by simp, h2⟩

theorem pair_not_valuation (v : (ℝ → ℝ) → L → ℝ) :
    ¬ (Sup v .X .Y ∧ Sup v .Y .Z ∧ Sup v .Z .X) := by
  rintro ⟨h1, h2, h3⟩
  exact sup_asymm (sup_trans h1 h2) h3

theorem fixed_order : Sup vIn .Y .Z ∧ Sup vIn .Z .X ∧ Sup vIn .Y .X := ⟨yz_in, zx_in, yx_in⟩

theorem menu_flip : Sup vOut .X .Y ∧ Sup vIn .X .D ∧ Sup vIn .Y .D ∧ Sup vIn .Y .X :=
  ⟨xy_out, xd_in, yd_in, yx_in⟩

noncomputable def vCell (φ : ℝ → ℝ) (l : L) : ℝ :=
  (if sent l then (φ (wA l) + φ (wC l)) / 2 else φ (wA l)) + φ (wB l)

theorem cell_order : Sup vCell .X .Y ∧ Sup vCell .Y .Z ∧ Sup vCell .X .Z := by
  have xy : Sup vCell .X .Y := by
    refine ⟨fun φ hφ => ?_, ?_⟩
    · simp only [vCell, sent, wA, wB, wC, Bool.false_eq_true, ite_false]
      have := hφ.1 (show (4 / 5 : ℝ) ≤ 1 by norm_num)
      linarith
    · simp only [vCell, sent, wA, wB, wC, Bool.false_eq_true, ite_false, id]; norm_num
  have yz : Sup vCell .Y .Z := by
    refine ⟨fun φ hφ => ?_, ?_⟩
    · simp only [vCell, sent, wA, wB, wC, Bool.false_eq_true, ite_false, ite_true]
      have h1 := chord hφ (11 / 10) (show (0 : ℝ) ≤ 8 / 11 by norm_num) (by norm_num)
      have h2 := hφ.1 (show (0 : ℝ) ≤ 11 / 10 by norm_num)
      norm_num at h1
      nlinarith
    · simp only [vCell, sent, wA, wB, wC, Bool.false_eq_true, ite_false, ite_true, id]; norm_num
  exact ⟨xy, yz, sup_trans xy yz⟩

theorem equal_share {k : ℕ} (hk : 0 < k) (s : ℝ) (w : Fin k → ℝ) (heq : ∀ i j, w i = w j)
    (hsum : ∑ i, w i = s) (i : Fin k) : w i = s / k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have : ∑ j : Fin k, w j = (k : ℝ) * w i := by
    rw [Finset.sum_congr rfl (fun j _ => heq j i)]
    simp
  rw [eq_div_iff hk'.ne', mul_comm, ← this, hsum]

theorem extra_divisor_unassigned (k : ℕ) (s : ℝ) : s - k * (s / (k + 1)) = s / (k + 1) := by
  have : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

noncomputable def a1 (x : Bool) : ℝ := if x then 1 else 0
noncomputable def b1 (x : Bool) : ℝ := if x then 0 else 4 / 5

noncomputable def branchV (φ : ℝ → ℝ) (x : Bool) : ℝ :=
  ((φ (a1 x) + φ (b1 x)) + ((φ 1 + φ 1) / 2 + φ 0)) / 2

noncomputable def fixedV (φ : ℝ → ℝ) (x : Bool) : ℝ :=
  ((φ (a1 x) / 2 + φ 0 / 2 + φ (b1 x)) + ((φ 1 + φ 1) / 2 + φ 0)) / 2

theorem branch_prefers_X : Sup branchV true false ∧ branchV id true - branchV id false = 1 / 10 := by
  refine ⟨⟨fun φ hφ => ?_, ?_⟩, ?_⟩
  · simp only [branchV, a1, b1, ite_true, Bool.false_eq_true, ite_false]
    have := hφ.1 (show (4 / 5 : ℝ) ≤ 1 by norm_num)
    linarith
  · simp only [branchV, a1, b1, ite_true, Bool.false_eq_true, ite_false, id]; norm_num
  · simp only [branchV, a1, b1, ite_true, Bool.false_eq_true, ite_false, id]; norm_num

theorem fixed_prefers_Y : Sup fixedV false true ∧ fixedV id false - fixedV id true = 3 / 20 := by
  refine ⟨⟨fun φ hφ => ?_, ?_⟩, ?_⟩
  · simp only [fixedV, a1, b1, ite_true, Bool.false_eq_true, ite_false]
    have h1 := chord hφ 1 (show (0 : ℝ) ≤ 4 / 5 by norm_num) (by norm_num)
    have h2 := hφ.1 (show (0 : ℝ) ≤ 1 by norm_num)
    norm_num at h1
    nlinarith
  · simp only [fixedV, a1, b1, ite_true, Bool.false_eq_true, ite_false, id]; norm_num
  · simp only [fixedV, a1, b1, ite_true, Bool.false_eq_true, ite_false, id]; norm_num

theorem fixed_affine {K k : ℕ} (hk : 0 < k) (hkK : k ≤ K) (T φz : ℝ) :
    (T + ((K : ℝ) - k) * φz) / K = φz + ((k : ℝ) / K) * (T / k - φz) := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le hk hkK).ne'
  field_simp
  ring

theorem local_change {N n m e : ℝ} (hN : N ≠ 0) (hNm : N + m ≠ 0) :
    (n + e) / (N + m) - n / N = (N * e - n * m) / (N * (N + m)) := by
  field_simp
  ring

theorem local_neutral_iff {N n m e : ℝ} (hN : 0 < N) (hNm : 0 < N + m) :
    (n + e) / (N + m) = n / N ↔ N * e = n * m := by
  rw [div_eq_div_iff hNm.ne' hN.ne']
  constructor <;> intro h <;> linarith

theorem replicate_neutral {N n r : ℝ} (hN : 0 < N) (hr : 0 ≤ r) :
    (n + r * n) / (N + r * N) = n / N := by
  have : 0 < N + r * N := by nlinarith
  rw [local_neutral_iff hN this]
  ring

theorem truthful_flip : (2 : ℝ) / 5 < (1 : ℝ) / 2 ∧ ((1 : ℝ) + 0) / (2 + 1) < 2 / 5 ∧
    ((1 : ℝ) + 0) / (2 + 1) - 1 / 2 = (2 * 0 - 1 * 1) / (2 * (2 + 1)) := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

open LineageCharter

theorem unan_ge_chart_of_le {φ : ℝ → ℝ} (hφ : Chooser φ) {w S d h : ℝ} (hSd : S ≤ d) (hh : 0 ≤ h) :
    vChart φ w S d ≤ vUnan φ w S d h := by
  have hmid := hφ.2.2 (Set.mem_univ (w - d)) (Set.mem_univ (w + S)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hmid
  have hm : φ (1 / 2 * (w - d) + 1 / 2 * (w + S)) ≤ φ w := hφ.1 (by linarith)
  have hc : vChart φ w S d ≤ φ w + φ w := by unfold vChart; linarith
  have e := chart_sub_unan φ w S d h
  have : h * (vChart φ w S d - (φ w + φ w)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hh (by linarith)
  linarith

theorem unan_superior_of_le {w S d h : ℝ} (hSd : S ≤ d) (hd : 0 < d) (hS : 0 ≤ S) (hh : 0 < h) :
    (∀ φ, Chooser φ → vChart φ w S d ≤ vUnan φ w S d h) ∧
      vChart (fun z => min z w) w S d < vUnan (fun z => min z w) w S d h :=
  ⟨fun _ hφ => unan_ge_chart_of_le hφ hSd hh.le, chart_cautious_lt hd hS hh⟩

theorem util_lt_iff {w S d h : ℝ} (hh : 0 < h) : vUnan id w S d h < vChart id w S d ↔ d < S := by
  have e := chart_sub_unan id w S d h
  simp only [vChart, id] at e ⊢
  constructor
  · intro hlt
    by_contra hc
    rw [not_lt] at hc
    have : h * (w - d + (w + S) - (w + w)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hh.le (by linarith)
    linarith
  · intro hlt
    have : 0 < h * (w - d + (w + S) - (w + w)) := mul_pos hh (by linarith)
    linarith

theorem split_iff {w S d h : ℝ} (hd : 0 < d) (hS : 0 ≤ S) (hh : 0 < h) :
    (vUnan id w S d h < vChart id w S d ∧
      vChart (fun z => min z w) w S d < vUnan (fun z => min z w) w S d h) ↔ d < S :=
  ⟨fun h1 => (util_lt_iff hh).1 h1.1, fun h1 => ⟨(util_lt_iff hh).2 h1, chart_cautious_lt hd hS hh⟩⟩

theorem unan_eq_chart_of_zero (φ : ℝ → ℝ) (w S d : ℝ) : vUnan φ w S d 0 = vChart φ w S d := by
  simp [vUnan]

open Elections

noncomputable def st3 : Fin 3 → ℝ := ![4, 3, 2]

theorem webster_432_iff (x y z : ℕ) (hs : x + y + z = 2) :
    IsDivisor webster st3 ![x, y, z] ↔ (x = 1 ∧ y = 1 ∧ z = 0) := by
  have hx : x ≤ 2 := by omega
  have hy : y ≤ 2 := by omega
  obtain rfl : z = 2 - x - y := by omega
  constructor
  · intro h
    have h01 := h 0 1
    have h02 := h 0 2
    have h10 := h 1 0
    have h12 := h 1 2
    have h20 := h 2 0
    have h21 := h 2 1
    interval_cases x <;> interval_cases y <;>
      simp_all [st3, webster] <;> norm_num at *
  · rintro ⟨rfl, rfl, -⟩
    intro i j hj
    fin_cases i <;> fin_cases j <;> simp_all [st3, webster] <;> norm_num

noncomputable def transmitted {P : Type*} (st : P → ℝ) (a : P → ℕ) (p : P) : ℝ := (a p : ℝ) * (st p / a p)

theorem transmitted_eq {P : Type*} (st : P → ℝ) (a : P → ℕ) (p : P) :
    transmitted st a p = if a p = 0 then 0 else st p := by
  unfold transmitted
  split_ifs with h
  · simp [h]
  · have : (a p : ℝ) ≠ 0 := by exact_mod_cast h
    field_simp

theorem seatless_reverses :
    (∑ i ∈ ({1, 2} : Finset (Fin 3)), st3 i = 5 ∧ ∑ i ∈ ({0} : Finset (Fin 3)), st3 i = 4) ∧
    (∑ i ∈ ({1, 2} : Finset (Fin 3)), transmitted st3 ![1, 1, 0] i = 3 ∧
      ∑ i ∈ ({0} : Finset (Fin 3)), transmitted st3 ![1, 1, 0] i = 4) ∧
    (∑ i ∈ ({1, 2} : Finset (Fin 3)), ((![1, 1, 0] : Fin 3 → ℕ) i : ℝ) =
      ∑ i ∈ ({0} : Finset (Fin 3)), ((![1, 1, 0] : Fin 3 → ℕ) i : ℝ)) ∧
    ¬ Majority.IsMajority st3 (Majority.majorityOn (transmitted st3 ![1, 1, 0]) univ) := by
  have hc : ({1, 2} : Finset (Fin 3))ᶜ = {0} := by decide
  have t0 : transmitted st3 ![1, 1, 0] 0 = 4 := by rw [transmitted_eq]; simp [st3]
  have t1 : transmitted st3 ![1, 1, 0] 1 = 3 := by rw [transmitted_eq]; simp [st3]
  have t2 : transmitted st3 ![1, 1, 0] 2 = 0 := by rw [transmitted_eq]; simp
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · simp [st3]; norm_num
  · simp [st3]
  · simp [t1, t2]
  · simp [t0]
  · simp
  · intro h
    have h1 := (h {1, 2}).1
    rw [hc] at h1
    have hlt : ∑ v ∈ ({0} : Finset (Fin 3)), st3 v < ∑ v ∈ ({1, 2} : Finset (Fin 3)), st3 v := by
      simp [st3]; norm_num
    have := h1 hlt
    simp only [Majority.majorityOn, hc, decide_eq_true_eq] at this
    simp [t0, t1, t2] at this
    norm_num at this

theorem exact_of_all_seated {P : Type*} [Fintype P] [DecidableEq P] (st : P → ℝ) (a : P → ℕ) (hseat : ∀ p, st p ≠ 0 → a p ≠ 0) :
    transmitted st a = st ∧ Majority.IsMajority st (Majority.majorityOn (transmitted st a) univ) := by
  have ht : transmitted st a = st := by
    funext p
    rw [transmitted_eq]
    split_ifs with h
    · by_contra hne
      exact hseat p (fun h' => hne h'.symm) h
    · rfl
  refine ⟨ht, ?_⟩
  rw [ht]
  have := Majority.majorityOn_isMajority st univ
  have honly : Majority.only st univ = st := funext fun p => by simp [Majority.only]
  rwa [honly] at this

end Lex.RosterScope
