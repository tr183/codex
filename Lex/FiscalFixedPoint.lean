import Mathlib

namespace Lex.FiscalFixedPoint

open Finset

variable {ι : Type*}

noncomputable def Dlo (A : Finset ι) (ρ L : ι → ℝ) (R0 lam : ℝ) : ℝ :=
  R0 + ∑ i ∈ A.filter (fun i => lam < ρ i), L i

noncomputable def Dhi (A : Finset ι) (ρ L : ι → ℝ) (R0 lam : ℝ) : ℝ :=
  R0 + ∑ i ∈ A.filter (fun i => lam ≤ ρ i), L i

theorem Dlo_le_Dhi (A : Finset ι) (ρ L : ι → ℝ) (R0 lam : ℝ) (hL : ∀ i ∈ A, 0 ≤ L i) :
    Dlo A ρ L R0 lam ≤ Dhi A ρ L R0 lam := by
  unfold Dlo Dhi
  have hsub : A.filter (fun i => lam < ρ i) ⊆ A.filter (fun i => lam ≤ ρ i) := by
    intro i hi
    simp only [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, hi.2.le⟩
  have := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i hi _ => hL i (Finset.mem_filter.mp hi).1)
  linarith

theorem gap_exists (A : Finset ι) (ρ : ι → ℝ) (a : ℝ) :
    ∃ ε > 0, ∀ i ∈ A, ρ i ≠ a → ε ≤ |ρ i - a| := by
  classical
  by_cases h : (A.filter (fun i => ρ i ≠ a)).Nonempty
  · obtain ⟨j, hj, hmin⟩ := (A.filter (fun i => ρ i ≠ a)).exists_min_image (fun i => |ρ i - a|) h
    have hj' := Finset.mem_filter.mp hj
    refine ⟨|ρ j - a|, abs_pos.mpr (sub_ne_zero.mpr hj'.2), fun i hi hne => ?_⟩
    exact hmin i (Finset.mem_filter.mpr ⟨hi, hne⟩)
  · refine ⟨1, one_pos, fun i hi hne => ?_⟩
    exact absurd ⟨i, Finset.mem_filter.mpr ⟨hi, hne⟩⟩ h

theorem Dhi_left (A : Finset ι) (ρ L : ι → ℝ) (R0 : ℝ) {a ε x : ℝ}
    (hε : ∀ i ∈ A, ρ i ≠ a → ε ≤ |ρ i - a|) (hx1 : a - ε < x) (hx2 : x ≤ a) :
    Dhi A ρ L R0 x = Dhi A ρ L R0 a := by
  unfold Dhi
  congr 1
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext i
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hi, hxi⟩
    refine ⟨hi, ?_⟩
    by_contra hlt
    push Not at hlt
    have hne : ρ i ≠ a := ne_of_lt hlt
    have := hε i hi hne
    rw [abs_of_neg (by linarith)] at this
    linarith
  · rintro ⟨hi, hai⟩
    exact ⟨hi, le_trans hx2 hai⟩

theorem Dhi_right (A : Finset ι) (ρ L : ι → ℝ) (R0 : ℝ) {a ε y : ℝ}
    (hε : ∀ i ∈ A, ρ i ≠ a → ε ≤ |ρ i - a|) (hy1 : a < y) (hy2 : y < a + ε) :
    Dhi A ρ L R0 y = Dlo A ρ L R0 a := by
  unfold Dhi Dlo
  congr 1
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext i
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hi, hyi⟩
    exact ⟨hi, lt_of_lt_of_le hy1 hyi⟩
  · rintro ⟨hi, hai⟩
    refine ⟨hi, ?_⟩
    by_contra hlt
    push Not at hlt
    have hne : ρ i ≠ a := ne_of_gt hai
    have := hε i hi hne
    rw [abs_of_pos (by linarith)] at this
    linarith

theorem divisible_fixed_exists (A : Finset ι) (ρ L : ι → ℝ) (R0 : ℝ) (hL : ∀ i ∈ A, 0 ≤ L i)
    {lamM : ℝ → ℝ} (hcont : Continuous lamM) {lo hi : ℝ} (hle : lo ≤ hi)
    (hlo : lo ≤ lamM (Dhi A ρ L R0 lo)) (hhi : lamM (Dlo A ρ L R0 hi) ≤ hi) :
    ∃ lam ∈ Set.Icc lo hi, ∃ R ∈ Set.Icc (Dlo A ρ L R0 lam) (Dhi A ρ L R0 lam), lamM R = lam := by
  set S : Set ℝ := {x | lo ≤ x ∧ x ≤ hi ∧ x ≤ lamM (Dhi A ρ L R0 x)} with hS
  have hne : S.Nonempty := ⟨lo, le_rfl, hle, hlo⟩
  have hbdd : BddAbove S := ⟨hi, fun x hx => hx.2.1⟩
  set a := sSup S with ha
  have hloa : lo ≤ a := le_csSup hbdd ⟨le_rfl, hle, hlo⟩
  have hahi : a ≤ hi := csSup_le hne (fun x hx => hx.2.1)
  obtain ⟨ε, hε0, hε⟩ := gap_exists A ρ a

  have h1 : a ≤ lamM (Dhi A ρ L R0 a) := by
    by_contra hc
    push Not at hc
    set δ := min ε (a - lamM (Dhi A ρ L R0 a)) with hδ
    have hδ0 : 0 < δ := lt_min hε0 (by linarith)
    obtain ⟨x, hxS, hxa⟩ := exists_lt_of_lt_csSup hne (show a - δ < a by linarith)
    have hxle : x ≤ a := le_csSup hbdd hxS
    have hx1 : a - ε < x := by have := min_le_left ε (a - lamM (Dhi A ρ L R0 a)); linarith
    have heq := Dhi_left A ρ L R0 hε hx1 hxle
    have hx3 := hxS.2.2
    rw [heq] at hx3
    have := min_le_right ε (a - lamM (Dhi A ρ L R0 a))
    linarith

  have h2 : lamM (Dlo A ρ L R0 a) ≤ a := by
    rcases eq_or_lt_of_le hahi with heq | hlt
    · rw [heq]; exact hhi
    · by_contra hc
      push Not at hc
      set δ := min ε (min (hi - a) (lamM (Dlo A ρ L R0 a) - a)) with hδ
      have hδ0 : 0 < δ := lt_min hε0 (lt_min (by linarith) (by linarith))
      set y := a + δ / 2 with hy
      have hy1 : a < y := by linarith
      have hy2 : y < a + ε := by have := min_le_left ε (min (hi - a) (lamM (Dlo A ρ L R0 a) - a)); linarith
      have hδ2 : δ ≤ min (hi - a) (lamM (Dlo A ρ L R0 a) - a) := min_le_right _ _
      have hy3 : y ≤ hi := by have := min_le_left (hi - a) (lamM (Dlo A ρ L R0 a) - a); linarith
      have hy4 : y ≤ lamM (Dlo A ρ L R0 a) := by
        have := min_le_right (hi - a) (lamM (Dlo A ρ L R0 a) - a); linarith
      have hyS : y ∈ S := ⟨by linarith, hy3, by rw [Dhi_right A ρ L R0 hε hy1 hy2]; exact hy4⟩
      have := le_csSup hbdd hyS
      linarith
  have hDD := Dlo_le_Dhi A ρ L R0 a hL
  obtain ⟨R, hR, hRa⟩ := intermediate_value_Icc hDD hcont.continuousOn ⟨h2, h1⟩
  exact ⟨a, ⟨hloa, hahi⟩, R, hR, hRa⟩

def oneA : Finset Unit := {()}

theorem Dlo_one (lam : ℝ) :
    Dlo oneA (fun _ => 2) (fun _ => 1) 0 lam = if lam < 2 then 1 else 0 := by
  unfold Dlo oneA
  split_ifs with h <;> simp [Finset.filter_singleton, h]

theorem Dhi_one (lam : ℝ) :
    Dhi oneA (fun _ => 2) (fun _ => 1) 0 lam = if lam ≤ 2 then 1 else 0 := by
  unfold Dhi oneA
  split_ifs with h <;> simp [Finset.filter_singleton, h]

theorem threshold_no_fixed (lam : ℝ) :
    3 / 2 + Dlo oneA (fun _ => 2) (fun _ => 1) 0 lam ≠ lam ∧
      3 / 2 + Dhi oneA (fun _ => 2) (fun _ => 1) 0 lam ≠ lam := by
  rw [Dlo_one, Dhi_one]
  constructor
  · split_ifs with h
    · intro e; linarith
    · intro e; push Not at h; linarith
  · split_ifs with h
    · intro e; linarith
    · intro e; push Not at h; linarith

theorem divisible_closes :
    Dlo oneA (fun _ => 2) (fun _ => 1) 0 2 ≤ 1 / 2 ∧ 1 / 2 ≤ Dhi oneA (fun _ => 2) (fun _ => 1) 0 2 ∧
      (3 / 2 : ℝ) + 1 / 2 = 2 := by
  rw [Dlo_one, Dhi_one]
  norm_num

theorem divisible_closes_general :
    ∃ lam ∈ Set.Icc (3 / 2 : ℝ) (5 / 2), ∃ R ∈ Set.Icc (Dlo oneA (fun _ => 2) (fun _ => 1) 0 lam)
      (Dhi oneA (fun _ => 2) (fun _ => 1) 0 lam), 3 / 2 + R = lam := by
  refine divisible_fixed_exists oneA (fun _ => 2) (fun _ => 1) 0 (fun _ _ => zero_le_one)
    (lamM := fun R => 3 / 2 + R) (continuous_const.add continuous_id)
    (by norm_num) ?_ ?_
  · rw [Dhi_one]; norm_num
  · rw [Dlo_one]; norm_num

noncomputable def rhoAB : Bool → ℝ
  | true => 2
  | false => 9 / 5
noncomputable def LAB : Bool → ℝ
  | true => 1
  | false => 1 / 100

noncomputable def PhiAB (R : ℝ) : ℝ := 3 / 2 * R + R ^ 2 / 2

theorem Dlo_AB (lam : ℝ) :
    Dlo Finset.univ rhoAB LAB 0 lam =
      (if lam < 2 then 1 else 0) + (if lam < 9 / 5 then 1 / 100 else 0) := by
  unfold Dlo
  rw [Finset.sum_filter, Fintype.sum_bool]
  simp only [rhoAB, LAB, zero_add]
  by_cases h1 : lam < 2 <;> by_cases h2 : lam < 9 / 5 <;> simp [h1, h2]

theorem crossing_at_two :
    (∀ lam < 2, lam < 3 / 2 + Dlo Finset.univ rhoAB LAB 0 lam) ∧
      (∀ lam ≥ 2, 3 / 2 + Dlo Finset.univ rhoAB LAB 0 lam < lam) ∧
      (Finset.univ.filter (fun i => (2 : ℝ) < rhoAB i)) = ∅ := by
  refine ⟨fun lam h => ?_, fun lam h => ?_, ?_⟩
  · rw [Dlo_AB]; split_ifs <;> linarith
  · rw [Dlo_AB]
    have h1 : ¬ lam < 2 := not_lt.mpr h
    have h2 : ¬ lam < 9 / 5 := by intro h'; linarith
    simp only [h1, h2, ite_false]; linarith
  · ext b; cases b <;> simp [rhoAB] <;> norm_num

theorem outsider_can_pass :
    rhoAB false * LAB false - (PhiAB (LAB false) - PhiAB 0) = 59 / 20000 ∧
      rhoAB true * LAB true - (PhiAB (LAB true) - PhiAB 0) = 0 ∧
      rhoAB true * LAB true + rhoAB false * LAB false - (PhiAB (LAB true + LAB false) - PhiAB 0) = -141 / 20000 := by
  simp only [rhoAB, LAB, PhiAB]
  norm_num

end Lex.FiscalFixedPoint
