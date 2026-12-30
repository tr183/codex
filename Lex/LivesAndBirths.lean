import Lex.UnequalPayers
import Lex.AdmittedPriors
import Lex.SmallTable

namespace Lex.LivesAndBirths

open Finset Contract FiniteLots UnequalPayers

variable {κ ι : Type*} {S : Finset κ} {K : Finset ι} {w h : κ → ℝ} {v y : ι → ℝ} {z : ℝ}

def Saves (S : Finset κ) (w h : κ → ℝ) (K : Finset ι) (v y : ι → ℝ) (z : ℝ) : Prop :=
  ∀ φ, Chooser φ → ∑ j ∈ K, v j * (φ (y j) - φ z) ≤ ∑ i ∈ S, w i * (φ (h i) - φ z)

theorem saves_iff : Saves S w h K v y z ↔ Accepted S w (fun _ => z) (fun i => h i - z) K v y fun j => y j - z := by
  unfold Saves Accepted
  simp only [sub_sub_cancel, add_sub_cancel]

theorem years_iff (hw : ∀ i ∈ S, 0 < w i) (hv : ∀ j ∈ K, 0 < v j) (hh : ∀ i ∈ S, z ≤ h i) (hy : ∀ j ∈ K, z ≤ y j) :
    Saves S w h K v y z ↔ ∀ k ∈ K, ∑ j ∈ K, v j * (min (y j) (y k) - z) ≤ ∑ i ∈ S, w i * (min (h i) (y k) - z) := by
  rw [saves_iff, payers_above_iff hw hv (fun i hi => sub_nonneg.2 (hh i hi)) (fun j hj => sub_nonneg.2 (hy j hj)) fun _ _ _ _ => by rw [sub_sub_cancel]]
  refine forall₂_congr fun k hk => ?_
  simp only [lostTo, wonTo, sub_sub_cancel, add_sub_cancel]
  rw [min_eq_left (hy k hk)]

theorem number_decides (hK : K.Nonempty) (hw : ∀ i ∈ S, 0 < w i) (hv : ∀ j ∈ K, 0 < v j) (hy : ∀ j ∈ K, z < y j) (longer : ∀ i ∈ S, ∀ j ∈ K, y j ≤ h i) :
    Saves S w h K v y z ↔ ∑ j ∈ K, v j ≤ ∑ i ∈ S, w i := by
  obtain ⟨m, hm, hmin⟩ := exists_min_image K y hK
  constructor
  · intro H
    have := H _ (chooser_min (y m))
    rw [sum_congr rfl (g := fun j => v j * (y m - z)) fun j hj => by rw [min_eq_right (hmin j hj), min_eq_left (hy m hm).le],
      sum_congr rfl (g := fun i => w i * (y m - z)) fun i hi => by rw [min_eq_right (longer i hi m hm), min_eq_left (hy m hm).le],
      ← sum_mul, ← sum_mul] at this
    exact le_of_mul_le_mul_right this (sub_pos.2 (hy m hm))
  · intro H φ hφ
    obtain ⟨M, hM, hmax⟩ := exists_max_image K y hK
    calc ∑ j ∈ K, v j * (φ (y j) - φ z) ≤ ∑ j ∈ K, v j * (φ (y M) - φ z) :=
          sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (sub_le_sub_right (hφ.1 (hmax j hj)) _) (hv j hj).le
      _ = (∑ j ∈ K, v j) * (φ (y M) - φ z) := (sum_mul _ _ _).symm
      _ ≤ (∑ i ∈ S, w i) * (φ (y M) - φ z) := mul_le_mul_of_nonneg_right H (sub_nonneg.2 (hφ.1 (hy M hM).le))
      _ = ∑ i ∈ S, w i * (φ (y M) - φ z) := sum_mul _ _ _
      _ ≤ _ := sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (sub_le_sub_right (hφ.1 (longer i hi M hM)) _) (hw i hi).le

theorem years_decide (hw : ∀ i ∈ S, 0 < w i) (hv : ∀ j ∈ K, 0 < v j) (hh : ∀ i ∈ S, z ≤ h i) (hy : ∀ j ∈ K, z ≤ y j) (shorter : ∀ i ∈ S, ∀ j ∈ K, h i ≤ y j) :
    Saves S w h K v y z ↔ ∑ j ∈ K, v j * (y j - z) ≤ ∑ i ∈ S, w i * (h i - z) := by
  rw [saves_iff]
  exact high_payers_iff hw hv (fun i hi => sub_nonneg.2 (hh i hi)) (fun j hj => sub_nonneg.2 (hy j hj)) fun i hi j hj =>
    ⟨(sub_sub_cancel _ _).ge, by rw [add_sub_cancel]; exact shorter i hi j hj⟩

theorem births_iff {o : Type*} {O : Finset o} {u d f : o → ℝ} (hK : K.Nonempty) (hw : ∀ i ∈ S, 0 < w i) (hv : ∀ j ∈ K, 0 < v j) (hu : ∀ j ∈ O, 0 ≤ u j) (hf : ∀ j ∈ O, 0 ≤ f j) (hd : ∀ j ∈ O, z < d j)
    (hy : ∀ j ∈ K, z < y j) (longer : ∀ i ∈ S, ∀ j ∈ K, y j ≤ h i) :
    (∀ φ, Chooser φ → ∑ j ∈ K, v j * (φ (y j) - φ z) ≤ ∑ i ∈ S, w i * (φ (h i) - φ z) + ∑ j ∈ O, u j * (φ (d j + f j) - φ (d j))) ↔ ∑ j ∈ K, v j ≤ ∑ i ∈ S, w i := by
  constructor
  · intro H
    obtain ⟨m, hm, hmin⟩ := exists_min_image K y hK
    obtain ⟨c, hc, hcy, hcO⟩ : ∃ c, z < c ∧ c ≤ y m ∧ ∀ j ∈ O, c ≤ d j := by
      rcases O.eq_empty_or_nonempty with h0 | h0
      · exact ⟨y m, hy m hm, le_rfl, by simp [h0]⟩
      · obtain ⟨n, hn, hnm⟩ := exists_min_image O d h0
        exact ⟨min (y m) (d n), lt_min (hy m hm) (hd n hn), min_le_left _ _, fun j hj => (min_le_right _ _).trans (hnm j hj)⟩
    have := H _ (chooser_min c)
    rw [sum_congr rfl (g := fun j => v j * (c - z)) fun j hj => by rw [min_eq_right (hcy.trans (hmin j hj)), min_eq_left hc.le],
      sum_congr rfl (g := fun i => w i * (c - z)) fun i hi => by rw [min_eq_right (hcy.trans (longer i hi m hm)), min_eq_left hc.le],
      sum_eq_zero (s := O) fun j hj => by rw [min_eq_right (hcO j hj), min_eq_right (by linarith [hcO j hj, hf j hj]), sub_self, mul_zero],
      add_zero, ← sum_mul, ← sum_mul] at this
    exact le_of_mul_le_mul_right this (sub_pos.2 hc)
  · intro H φ hφ
    have h1 := (number_decides hK hw hv hy longer).2 H φ hφ
    have h2 : 0 ≤ ∑ j ∈ O, u j * (φ (d j + f j) - φ (d j)) := sum_nonneg fun j hj => mul_nonneg (hu j hj) (sub_nonneg.2 (hφ.1 (by linarith [hf j hj])))
    linarith

theorem births_numbers_iff {n r s q k ρ g a L b : ℝ} (hn : 0 < n) (hr : 0 ≤ r) (hL : 0 ≤ L) (ha : z < a - r * L) (hb : z < b) :
    (∀ φ : ℝ → ℝ, Chooser φ →
      n * φ (a - r * L) + n * s * φ b + n * (1 - s) * φ z + n * r * k * φ z + n * (1 - r) * k * φ b + n * ρ * φ z + g * φ z
        ≤ n * φ a + n * q * φ b + n * (1 - q) * φ z + n * k * φ b + n * ρ * φ b + g * φ b) ↔ n * (s - q) ≤ g + n * ρ + n * r * k := by
  constructor
  · intro H
    obtain ⟨c, h1, h2⟩ := exists_between (lt_min ha hb)
    have h3 := H _ (chooser_min c)
    have h4 : c ≤ a - r * L := h2.le.trans (min_le_left _ _)
    rw [min_eq_right h4, min_eq_right (h2.le.trans (min_le_right _ _)), min_eq_left h1.le, min_eq_right (h4.trans (by nlinarith [mul_nonneg hr hL]))] at h3
    have h5 : 0 ≤ (g + n * ρ + n * r * k - n * (s - q)) * (c - z) := by nlinarith
    linarith [nonneg_of_mul_nonneg_left h5 (sub_pos.2 h1)]
  · intro H φ hφ
    have h1 : 0 ≤ n * (φ a - φ (a - r * L)) := mul_nonneg hn.le (sub_nonneg.2 (hφ.1 (by nlinarith [mul_nonneg hr hL])))
    have h2 : 0 ≤ (g + n * ρ + n * r * k - n * (s - q)) * (φ b - φ z) := mul_nonneg (by linarith) (sub_nonneg.2 (hφ.1 hb.le))
    nlinarith

theorem births_total_iff {n r s q k ρ g a L b : ℝ} :
    n * (a - r * L) + n * s * b + n * (1 - r) * k * b ≤ n * a + n * q * b + n * k * b + n * ρ * b + g * b ↔
      0 ≤ n * r * L + (g + n * ρ + n * r * k - n * (s - q)) * b := by
  constructor <;> intro H <;> nlinarith

section Across

variable {W : World} {C : Contract W} {Θ : Type*} {A : Finset Θ} {p : Θ → C.State → ℝ} {ban free : C.Law}

theorem ban_does_not_beat {θ : Θ} (hθ : θ ∈ A) (more : ∀ᶠ T in Filter.atTop, AdmittedPriors.valueP C (p θ) T id ban < AdmittedPriors.valueP C (p θ) T id free) :
    ¬ AdmittedPriors.Beats C A p ban free := by
  rintro ⟨hw, -⟩
  obtain ⟨T, h1, h2⟩ := (hw.and more).exists
  exact absurd (h1 θ hθ id chooser_id) (not_le.2 h2)

theorem permission_stands {θ : Θ} (hθ : θ ∈ A) (hf : free ∈ C.feasible) (menu : ∀ l ∈ C.feasible, l = ban ∨ l = free)
    (more : ∀ᶠ T in Filter.atTop, AdmittedPriors.valueP C (p θ) T id ban < AdmittedPriors.valueP C (p θ) T id free) :
    AdmittedPriors.JustifiedAcross C A p free := by
  refine ⟨hf, fun l hl hb => ?_⟩
  rcases menu l hl with rfl | rfl
  · exact ban_does_not_beat hθ more hb
  · obtain ⟨-, θ', -, φ, -, h⟩ := hb
    obtain ⟨T, hT⟩ := h.exists
    exact lt_irrefl _ hT

end Across

section Payment

variable {J : Finset ι} {x : ι → ℝ} {q a u D : ℝ}

theorem payment_beats_duty_iff (hq : 0 < q) (hD : 0 ≤ D) (hv : ∀ j ∈ J, 0 < v j) (hx : ∀ j ∈ J, 0 < x j) :
    (∀ φ, Chooser φ → ∑ j ∈ J, v j * (φ (y j) - φ (y j - x j)) ≤ q * (φ a - φ (a - D))) ↔
      (∀ j ∈ J, a - D ≤ y j - x j) ∧ ∀ k ∈ J, lostTo J v y x (y k) ≤ q * min D (y k - (a - D)) := by
  have := one_protected_iff (J := J) (v := v) (y := y) (c := x) (a := a - D) (G := D) hq hD hv hx
  rwa [sub_add_cancel] at this

theorem payment_beats_duty_high_iff {lam c e : ℝ} (hq : 0 < q) (hD : 0 ≤ c + e) (hv : ∀ j ∈ J, 0 < v j) (hx : ∀ j ∈ J, 0 ≤ x j) (high : ∀ j ∈ J, a ≤ y j ∧ a - (c + e) ≤ y j - x j)
    (paid : ∑ j ∈ J, v j * x j = q * (lam * c)) :
    (∀ φ, Chooser φ → ∑ j ∈ J, v j * (φ (y j) - φ (y j - x j)) ≤ q * (φ a - φ (a - (c + e)))) ↔ (lam - 1) * c ≤ e := by
  have h1 := high_payers_iff (I := (univ : Finset Unit)) (w := fun _ => q) (d := fun _ => a - (c + e)) (g := fun _ => c + e) (fun _ _ => hq) hv (fun _ _ => hD) hx
    fun _ _ j hj => ⟨(high j hj).2, by rw [sub_add_cancel]; exact (high j hj).1⟩
  simp only [Accepted, univ_unique, sum_singleton, sub_add_cancel, paid] at h1
  rw [h1]
  exact ⟨fun h => by linarith [le_of_mul_le_mul_left h hq], fun h => mul_le_mul_of_nonneg_left (by linarith) hq.le⟩

theorem payment_beats_liberty_iff {lam c : ℝ} (hq : 0 < q) (hu : z ≤ u) (hv : ∀ j ∈ J, 0 < v j) (hx : ∀ j ∈ J, 0 ≤ x j) (high : ∀ j ∈ J, u ≤ y j ∧ z ≤ y j - x j) (paid : ∑ j ∈ J, v j * x j = q * (lam * c)) :
    (∀ φ, Chooser φ → ∑ j ∈ J, v j * (φ (y j) - φ (y j - x j)) ≤ q * (φ u - φ z)) ↔ lam * c ≤ u - z := by
  have h1 := high_payers_iff (I := (univ : Finset Unit)) (w := fun _ => q) (d := fun _ => z) (g := fun _ => u - z) (fun _ _ => hq) hv (fun _ _ => sub_nonneg.2 hu) hx
    fun _ _ j hj => ⟨(high j hj).2, by rw [add_sub_cancel]; exact (high j hj).1⟩
  simp only [Accepted, univ_unique, sum_singleton, add_sub_cancel, paid] at h1
  rw [h1]
  exact ⟨fun h => le_of_mul_le_mul_left h hq, fun h => mul_le_mul_of_nonneg_left h hq.le⟩

end Payment

theorem one_value_averts_most [DecidableEq κ] {M : Finset κ} {c a : κ → ℝ} {b : ℝ} (hb : 0 < b) {T : Finset κ} (hT : T ⊆ M)
    (cost : ∑ i ∈ T, c i ≤ ∑ i ∈ M with c i ≤ b * a i, c i) : ∑ i ∈ T, a i ≤ ∑ i ∈ M with c i ≤ b * a i, a i := by
  have key : ∑ i ∈ T, (b * a i - c i) ≤ ∑ i ∈ M with c i ≤ b * a i, (b * a i - c i) := by
    calc ∑ i ∈ T, (b * a i - c i) ≤ ∑ i ∈ T with c i ≤ b * a i, (b * a i - c i) := by
          rw [← sum_filter_add_sum_filter_not T fun i => c i ≤ b * a i]
          have : ∑ i ∈ T with ¬ c i ≤ b * a i, (b * a i - c i) ≤ 0 := sum_nonpos fun i hi => by linarith [not_le.1 (mem_filter.1 hi).2]
          linarith
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hT) fun i hi _ => sub_nonneg.2 (mem_filter.1 hi).2
  simp only [sum_sub_distrib, ← mul_sum] at key
  exact le_of_mul_le_mul_left (by linarith) hb

section Example

example : ¬ Saves (univ : Finset (Fin 1)) (fun _ => 1) (fun _ => 80) (univ : Finset (Fin 2)) (fun _ => 1) ![30, 20] 0 ∧
    Saves (univ : Finset (Fin 2)) (fun _ => 1) ![80, 40] (univ : Finset (Fin 2)) (fun _ => 1) ![30, 20] 0 := by
  constructor
  · rw [number_decides univ_nonempty (fun _ _ => one_pos) (fun _ _ => one_pos) (fun j _ => by fin_cases j <;> norm_num) fun _ _ j _ => by fin_cases j <;> norm_num]
    norm_num
  · exact (number_decides univ_nonempty (fun _ _ => one_pos) (fun _ _ => one_pos) (fun j _ => by fin_cases j <;> norm_num)
      fun i _ j _ => by fin_cases i <;> fin_cases j <;> norm_num).2 (by norm_num)

example : Saves (univ : Finset (Fin 2)) (fun _ => 1) ![10, 15] (univ : Finset (Fin 1)) (fun _ => 1) (fun _ => 20) 0 :=
  (years_decide (fun _ _ => one_pos) (fun _ _ => one_pos) (fun i _ => by fin_cases i <;> norm_num) (fun _ _ => by norm_num) fun i _ _ _ => by fin_cases i <;> norm_num).2 (by norm_num [Fin.sum_univ_two])

example : (100 : ℝ) * (17 / 20 - 0) ≤ 30 + 100 * (2 / 5) + 100 * (1 / 10) * (3 / 2) ∧ ¬ (100 : ℝ) * (17 / 20 - 0) ≤ 20 + 100 * (2 / 5) + 100 * (1 / 10) * (3 / 2) := by norm_num

example : ∀ φ, Chooser φ → ∑ _j : Fin 2, (1 : ℝ) * (φ 80 - φ 0) ≤ ∑ _i : Fin 2, (1 : ℝ) * (φ 80 - φ 0) + ∑ _j : Fin 1, (1 : ℝ) * (φ (55 + 5) - φ 55) :=
  (births_iff (S := (univ : Finset (Fin 2))) (K := (univ : Finset (Fin 2))) (O := (univ : Finset (Fin 1))) (w := fun _ => 1) (h := fun _ => 80) (v := fun _ => 1) (y := fun _ => 80) (u := fun _ => 1) (d := fun _ => 55) (f := fun _ => 5) (z := 0) univ_nonempty
    (fun _ _ => one_pos) (fun _ _ => one_pos) (fun _ _ => zero_le_one) (fun _ _ => by norm_num) (fun _ _ => by norm_num) (fun _ _ => by norm_num) fun _ _ _ _ => le_rfl).2 le_rfl

example : (∀ φ, Chooser φ → ∑ j : Fin 2, (1 : ℝ) * (φ (![40, 50] j) - φ (![40, 50] j - ![5, 7] j)) ≤ 1 * (φ 30 - φ (30 - (10 + 2)))) :=
  (payment_beats_duty_high_iff (J := (univ : Finset (Fin 2))) (v := fun _ => 1) (y := ![40, 50]) (x := ![5, 7]) (lam := 6 / 5) one_pos (by norm_num) (fun _ _ => one_pos) (fun j _ => by fin_cases j <;> norm_num)
    (fun j _ => by fin_cases j <;> norm_num) (by norm_num [Fin.sum_univ_two])).2 (by norm_num)

example : (∀ φ, Chooser φ → ∑ j : Fin 2, (1 : ℝ) * (φ (![40, 50] j) - φ (![40, 50] j - ![5, 7] j)) ≤ 1 * (φ 35 - φ 0)) :=
  (payment_beats_liberty_iff (J := (univ : Finset (Fin 2))) (v := fun _ => 1) (y := ![40, 50]) (x := ![5, 7]) (lam := 6 / 5) (c := 10) one_pos (by norm_num) (fun _ _ => one_pos) (fun j _ => by fin_cases j <;> norm_num)
    (fun j _ => by fin_cases j <;> norm_num) (by norm_num [Fin.sum_univ_two])).2 (by norm_num)

example {T : Finset (Fin 3)} (h : ∑ i ∈ T, (![1, 2, 6] : Fin 3 → ℝ) i ≤ ∑ i ∈ (univ : Finset (Fin 3)) with ![1, 2, 6] i ≤ (3 / 2 : ℝ) * ![2, 2, 3] i, ![1, 2, 6] i) :
    ∑ i ∈ T, (![2, 2, 3] : Fin 3 → ℝ) i ≤ ∑ i ∈ (univ : Finset (Fin 3)) with ![1, 2, 6] i ≤ (3 / 2 : ℝ) * ![2, 2, 3] i, ![2, 2, 3] i :=
  one_value_averts_most (by norm_num) (subset_univ T) h

def tabB (l : Bool) (_ : Fin 3) (b : Fin 5) : ℝ := (if l then ![4, 6, 9, 9, 9] else ![9, 3, 9, 9, 9]) b

example : AdmittedPriors.JustifiedAcross (SmallTable.mk tabB) ({()} : Finset Unit) (fun _ _ => 1) false := by
  refine permission_stands (C := SmallTable.mk tabB) (ban := true) (θ := ()) (mem_singleton_self _) trivial (fun l _ => by cases l; exacts [Or.inr rfl, Or.inl rfl])
    (Filter.Eventually.of_forall fun T => ?_)
  show ∑ s : Fin 3, ∑ b ∈ Checks.TwoOffices.world.upto T, (1 : ℝ) * 1 * id (tabB true s b) < ∑ s : Fin 3, ∑ b ∈ Checks.TwoOffices.world.upto T, (1 : ℝ) * 1 * id (tabB false s b)
  rw [Checks.TwoOffices.upto_eq T]
  show ∑ s : Fin 3, ∑ b : Fin 5, (1 : ℝ) * 1 * id (tabB true s b) < ∑ s : Fin 3, ∑ b : Fin 5, (1 : ℝ) * 1 * id (tabB false s b)
  norm_num [Fin.sum_univ_five, Fin.sum_univ_three, tabB]

end Example

end Lex.LivesAndBirths
