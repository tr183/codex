import Lex.Basic

open Finset Filter Topology

namespace Application

open Lex

def val (φ : ℝ → ℝ) (w : Fin 2 → ℝ) : ℝ := φ (w 0) + φ (w 1)

def Justified (w w' : Fin 2 → ℝ) : Prop :=
  (∀ φ : ℝ → ℝ, Chooser φ → val φ w ≤ val φ w') ∧ ∃ φ : ℝ → ℝ, Chooser φ ∧ val φ w < val φ w'

def Pareto (w w' : Fin 2 → ℝ) : Prop := (∀ i, w i ≤ w' i) ∧ ∃ i, w i < w' i

def base : Fin 2 → ℝ := ![0, 4]

def X : Fin 2 → ℝ := ![2, 2]

def Y : Fin 2 → ℝ := ![100, 4]

def XY : Fin 2 → ℝ := ![102, 2]

theorem combined_dominated :
    Justified base X ∧ Pareto base Y ∧ Justified base Y ∧ (∀ i, XY i = base i + (X i - base i) + (Y i - base i)) ∧
      Justified XY Y := by
  refine ⟨⟨fun φ hφ => ?_, fun x => min x 2, chooser_min 2, ?_⟩, ⟨fun i => ?_, 0, ?_⟩,
    ⟨fun φ hφ => ?_, id, chooser_id, ?_⟩, fun i => ?_, ⟨fun φ hφ => ?_, fun x => min x 4, chooser_min 4, ?_⟩⟩
  · have h := hφ.2.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (4 : ℝ)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at h
    have e : (1 / 2 : ℝ) * 0 + 1 / 2 * 4 = 2 := by norm_num
    rw [e] at h
    simp only [val, base, X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linarith
  · simp only [val, base, X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  · fin_cases i <;> simp [base, Y]
  · simp [base, Y]
  · have h := hφ.1 (by norm_num : (0 : ℝ) ≤ 100)
    simp only [val, base, Y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linarith
  · simp only [val, base, Y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, id]
    norm_num
  · fin_cases i <;> norm_num [XY, base, X, Y]
  · have h1 := hφ.2.2 (Set.mem_univ (2 : ℝ)) (Set.mem_univ (102 : ℝ)) (by norm_num : (0 : ℝ) ≤ 49 / 50)
      (by norm_num : (0 : ℝ) ≤ 1 / 50) (by norm_num)
    have h2 := hφ.2.2 (Set.mem_univ (2 : ℝ)) (Set.mem_univ (102 : ℝ)) (by norm_num : (0 : ℝ) ≤ 1 / 50)
      (by norm_num : (0 : ℝ) ≤ 49 / 50) (by norm_num)
    simp only [smul_eq_mul] at h1 h2
    have e1 : (49 / 50 : ℝ) * 2 + 1 / 50 * 102 = 4 := by norm_num
    have e2 : (1 / 50 : ℝ) * 2 + 49 / 50 * 102 = 100 := by norm_num
    rw [e1] at h1
    rw [e2] at h2
    simp only [val, XY, Y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linarith
  · simp only [val, XY, Y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num

theorem shift_counterchooser {ι : Type*} [Fintype ι] (p : ι → ℝ) (hp : ∀ i, 0 < p i) (w w' : ι → ℝ) (j : ι)
    (hj : w' j < w j) :
    ∑ i, p i * min (w' i + -w i) 0 < ∑ i, p i * min (w i + -w i) 0 := by
  have h0 : ∑ i, p i * min (w i + -w i) 0 = 0 := by simp
  rw [h0]
  have hle : ∀ i ∈ (univ : Finset ι), p i * min (w' i + -w i) 0 ≤ (fun _ => (0 : ℝ)) i := fun i _ =>
    mul_nonpos_iff.2 (Or.inl ⟨(hp i).le, min_le_right _ _⟩)
  have hlt : ∃ i ∈ (univ : Finset ι), p i * min (w' i + -w i) 0 < (fun _ => (0 : ℝ)) i := by
    refine ⟨j, mem_univ j, ?_⟩
    have : min (w' j + -w j) 0 = w' j + -w j := min_eq_left (by linarith)
    rw [this]
    exact mul_neg_of_pos_of_neg (hp j) (by linarith)
  have := Finset.sum_lt_sum hle hlt
  simpa using this

theorem survives_all_shifts_iff_pareto {ι : Type*} [Fintype ι] (p : ι → ℝ) (hp : ∀ i, 0 < p i) (w w' : ι → ℝ) :
    (∀ φ : ℝ → ℝ, Chooser φ → ∀ s : ι → ℝ, ∑ i, p i * φ (w i + s i) ≤ ∑ i, p i * φ (w' i + s i)) ↔
      ∀ i, w i ≤ w' i := by
  constructor
  · intro h j
    by_contra hj
    rw [not_le] at hj
    have h1 := h (fun x => min x 0) (chooser_min 0) (fun i => -w i)
    have h2 := shift_counterchooser p hp w w' j hj
    linarith
  · intro h φ hφ s
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hφ.1 (by linarith [h i])) (hp i).le

def W (k lam t : ℝ) : Fin 2 → ℝ := ![10 - k - (1 + lam) * t, 2 + t]

theorem compensation_iff (k lam T : ℝ) (hl : 0 ≤ lam) :
    (∃ t, 0 ≤ t ∧ t ≤ T ∧ ∀ i, (4 : ℝ) ≤ W k lam t i) ↔ 2 ≤ T ∧ k + 2 * lam ≤ 4 := by
  constructor
  · rintro ⟨t, _, htT, hW⟩
    have h0 := hW 0
    have h1 := hW 1
    simp only [W, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
    have ht2 : 2 ≤ t := by linarith
    have hm : (1 + lam) * 2 ≤ (1 + lam) * t := mul_le_mul_of_nonneg_left ht2 (by linarith)
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hT, hk⟩
    refine ⟨2, by norm_num, hT, fun i => ?_⟩
    fin_cases i <;> simp [W] <;> linarith

theorem compensation_strict_iff (k lam T : ℝ) (hl : 0 ≤ lam) :
    (∃ t, 0 ≤ t ∧ t ≤ T ∧ (∀ i, (4 : ℝ) ≤ W k lam t i) ∧
        ∃ φ : ℝ → ℝ, Chooser φ ∧ φ 4 + φ 4 < φ (W k lam t 0) + φ (W k lam t 1)) ↔
      2 ≤ T ∧ k + 2 * lam < 4 := by
  constructor
  · rintro ⟨t, _, htT, hW, φ, _, hlt⟩
    have h0 := hW 0
    have h1 := hW 1
    simp only [W, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1 hlt
    have ht2 : 2 ≤ t := by linarith
    refine ⟨by linarith, ?_⟩
    by_contra hk
    rw [not_lt] at hk
    have hm : (1 + lam) * 2 ≤ (1 + lam) * t := mul_le_mul_of_nonneg_left ht2 (by linarith)
    have e0 : 10 - k - (1 + lam) * t = 4 := by linarith
    have ht : t = 2 := by
      by_contra hne
      have hlt2 : 2 < t := lt_of_le_of_ne ht2 (Ne.symm hne)
      have : (1 + lam) * 2 < (1 + lam) * t := mul_lt_mul_of_pos_left hlt2 (by linarith)
      linarith
    have e1 : 2 + t = 4 := by rw [ht]; norm_num
    rw [e0, e1] at hlt
    exact lt_irrefl _ hlt
  · rintro ⟨hT, hk⟩
    refine ⟨2, by norm_num, hT, fun i => ?_, id, chooser_id, ?_⟩
    · fin_cases i <;> simp [W] <;> linarith
    · simp only [W, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, id]
      linarith

inductive Policy
  | A
  | B
  | C
  deriving DecidableEq

def payoff : Policy → Fin 2 → ℝ
  | .A => ![0, 0]
  | .B => ![1, -1]
  | .C => ![-1, 1]

def Improves (P : Policy) (m : Fin 2) : Prop :=
  (∀ φ : ℝ → ℝ, Chooser φ → φ (payoff .A m) ≤ φ (payoff P m)) ∧
    ∃ φ : ℝ → ℝ, Chooser φ ∧ φ (payoff .A m) < φ (payoff P m)

theorem improves_iff (P : Policy) (m : Fin 2) : Improves P m ↔ payoff .A m < payoff P m := by
  constructor
  · rintro ⟨_, φ, hφ, hlt⟩
    by_contra h
    rw [not_lt] at h
    exact absurd (hφ.1 h) (not_le.2 hlt)
  · intro h
    exact ⟨fun φ hφ => hφ.1 h.le, id, chooser_id, h⟩

theorem exists_per_model_not_common :
    (∀ m : Fin 2, ∃ P : Policy, Improves P m) ∧ ¬ ∃ P : Policy, ∀ m : Fin 2, Improves P m := by
  simp only [improves_iff]
  refine ⟨fun m => ?_, ?_⟩
  · fin_cases m
    · exact ⟨.B, by simp [payoff]⟩
    · exact ⟨.C, by simp [payoff]⟩
  · rintro ⟨P, hP⟩
    have h0 := hP 0
    have h1 := hP 1
    cases P <;> simp [payoff] at h0 h1 <;> linarith

def EV {ι : Type*} [Fintype ι] (φ : ℝ → ℝ) (p x : ι → ℝ) : ℝ := ∑ i, p i * φ (x i)

def shortfall {ι : Type*} [Fintype ι] (t : ℝ) (p x : ι → ℝ) : ℝ := ∑ i, p i * max (t - x i) 0

def hinge (L : List (ℝ × ℝ)) (x : ℝ) : ℝ := (L.map fun q => q.2 * max (q.1 - x) 0).sum

theorem hinge_cons (q : ℝ × ℝ) (L : List (ℝ × ℝ)) (x : ℝ) :
    hinge (q :: L) x = q.2 * max (q.1 - x) 0 + hinge L x := by
  simp [hinge]

theorem hinge_left (L : List (ℝ × ℝ)) (y : ℝ) (h : ∀ q ∈ L, y ≤ q.1) :
    hinge L y = (L.map fun q => q.2 * q.1).sum - y * (L.map Prod.snd).sum := by
  induction L with
  | nil => simp [hinge]
  | cons q L ih =>
    rw [hinge_cons, ih fun r hr => h r (List.mem_cons_of_mem q hr),
      max_eq_left (by linarith [h q List.mem_cons_self])]
    simp only [List.map_cons, List.sum_cons]
    ring

theorem chooser_hinge {φ : ℝ → ℝ} (hφ : Chooser φ) (s : Finset ℝ) :
    ∀ m ∈ s, (∀ x ∈ s, m ≤ x) → ∃ c : ℝ, ∃ L : List (ℝ × ℝ), (∀ q ∈ L, 0 ≤ q.2 ∧ m ≤ q.1) ∧
      (∀ x ∈ s, φ x = c - hinge L x) ∧ ∀ y ≤ m, φ y ≤ c - hinge L y := by
  induction s using Finset.induction_on_min with
  | empty => intro m hm; simp at hm
  | insert a s has ih =>
    intro a' ha' hmin
    have haa : a' = a := by
      rcases Finset.mem_insert.1 ha' with h | h
      · exact h
      · exact absurd (hmin a (mem_insert_self a s)) (not_le.2 (has a' h))
    subst haa
    rcases s.eq_empty_or_nonempty with rfl | hne
    · refine ⟨φ a', [], by simp, ?_, ?_⟩
      · intro x hx
        rw [Finset.mem_insert] at hx
        rcases hx with rfl | hx
        · simp [hinge]
        · simp at hx
      · intro y hy
        simpa [hinge] using hφ.1 hy
    · set m := s.min' hne with hm_def
      have hmem : m ∈ s := s.min'_mem hne
      obtain ⟨c, L, hL, hrep, hinv⟩ := ih m hmem (fun x hx => s.min'_le x hx)
      have ham : a' < m := has m hmem
      have hgap : 0 < m - a' := sub_pos.2 ham
      set dn := (c - hinge L a' - φ a') / (m - a') with hdn_def
      have hdn : 0 ≤ dn := div_nonneg (by linarith [hinv a' ham.le]) hgap.le
      have key : dn * (m - a') = c - hinge L a' - φ a' := by
        rw [hdn_def]; field_simp
      refine ⟨c, (m, dn) :: L, ?_, ?_, ?_⟩
      · intro q hq
        rcases List.mem_cons.1 hq with rfl | hq
        · exact ⟨hdn, ham.le⟩
        · exact ⟨(hL q hq).1, ham.le.trans (hL q hq).2⟩
      · intro x hx
        rw [hinge_cons]
        rcases Finset.mem_insert.1 hx with rfl | hx
        · rw [max_eq_left hgap.le]
          linarith
        · rw [max_eq_right (by linarith [s.min'_le x hx]), hrep x hx]
          ring
      · intro y hy
        rw [hinge_cons, max_eq_left (by linarith : (0 : ℝ) ≤ m - y)]
        have hLy := hinge_left L y (fun q hq => by linarith [(hL q hq).2])
        have hLa := hinge_left L a' (fun q hq => by linarith [(hL q hq).2])
        have hLm := hinge_left L m (fun q hq => (hL q hq).2)
        set S := (L.map Prod.snd).sum
        set P := (L.map fun q => q.2 * q.1).sum
        have e1 : φ m = c - (P - m * S) := by rw [hrep m hmem, hLm]
        rw [hLa] at key
        rcases eq_or_lt_of_le hy with rfl | hylt
        · rw [hLy]
          nlinarith
        · have hs := hφ.2.slope_anti_adjacent (Set.mem_univ y) (Set.mem_univ m) hylt ham
          have hslope : (φ m - φ a') / (m - a') = S + dn := by
            rw [div_eq_iff hgap.ne']
            nlinarith
          rw [hslope, le_div_iff₀ (sub_pos.2 hylt)] at hs
          rw [hLy]
          nlinarith

theorem min_eq_sub_max (x t : ℝ) : min x t = t - max (t - x) 0 := by
  rcases le_total x t with h | h
  · rw [min_eq_left h, max_eq_left (by linarith)]; ring
  · rw [min_eq_right h, max_eq_right (by linarith)]; ring

theorem EV_min {ι : Type*} [Fintype ι] (t : ℝ) (p x : ι → ℝ) :
    EV (fun y => min y t) p x = t * ∑ i, p i - shortfall t p x := by
  simp only [EV, shortfall, min_eq_sub_max, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem sum_hinge {ι : Type*} [Fintype ι] (L : List (ℝ × ℝ)) (p x : ι → ℝ) :
    ∑ i, p i * hinge L (x i) = (L.map fun q => q.2 * shortfall q.1 p x).sum := by
  induction L with
  | nil => simp [hinge]
  | cons q L ih =>
    simp only [hinge_cons, mul_add, Finset.sum_add_distrib, ih, List.map_cons, List.sum_cons, shortfall,
      Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring

theorem EV_of_hinge {φ : ℝ → ℝ} {s : Finset ℝ} {c : ℝ} {L : List (ℝ × ℝ)} (hrep : ∀ x ∈ s, φ x = c - hinge L x)
    {ι : Type*} [Fintype ι] (p x : ι → ℝ) (hx : ∀ i, x i ∈ s) :
    EV φ p x = c * ∑ i, p i - (L.map fun q => q.2 * shortfall q.1 p x).sum := by
  rw [EV, ← sum_hinge, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [hrep (x i) (hx i)]; ring

theorem list_weighted_le (L : List (ℝ × ℝ)) (hL : ∀ q ∈ L, 0 ≤ q.2) (f g : ℝ → ℝ) (h : ∀ t, f t ≤ g t) :
    (L.map fun q => q.2 * f q.1).sum ≤ (L.map fun q => q.2 * g q.1).sum := by
  induction L with
  | nil => simp
  | cons q L ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 : q.2 * f q.1 ≤ q.2 * g q.1 := mul_le_mul_of_nonneg_left (h q.1) (hL q List.mem_cons_self)
    have h2 := ih fun r hr => hL r (List.mem_cons_of_mem q hr)
    linarith

theorem threshold_counterchooser {ι κ : Type*} [Fintype ι] [Fintype κ] (pa a : ι → ℝ) (pb b : κ → ℝ)
    (hW : ∑ i, pa i = ∑ j, pb j) (t : ℝ) (h : shortfall t pb b < shortfall t pa a) :
    EV (fun y => min y t) pa a < EV (fun y => min y t) pb b := by
  rw [EV_min, EV_min, hW]
  linarith

theorem threshold_criterion {ι κ : Type*} [Fintype ι] [Fintype κ] (pa a : ι → ℝ) (pb b : κ → ℝ)
    (hW : ∑ i, pa i = ∑ j, pb j) :
    (∀ φ : ℝ → ℝ, Chooser φ → EV φ pb b ≤ EV φ pa a) ↔ ∀ t, shortfall t pa a ≤ shortfall t pb b := by
  constructor
  · intro h t
    by_contra hlt
    rw [not_le] at hlt
    have h1 := h _ (chooser_min t)
    have h2 := threshold_counterchooser pa a pb b hW t hlt
    linarith
  · intro h φ hφ
    classical
    let s : Finset ℝ := univ.image a ∪ univ.image b
    have has : ∀ i, a i ∈ s := fun i => Finset.mem_union_left _ (Finset.mem_image_of_mem a (mem_univ i))
    have hbs : ∀ j, b j ∈ s := fun j => Finset.mem_union_right _ (Finset.mem_image_of_mem b (mem_univ j))
    rcases s.eq_empty_or_nonempty with he | hne
    · have hi : ∀ i, False := fun i => by have := has i; rw [he] at this; simp at this
      have hj : ∀ j, False := fun j => by have := hbs j; rw [he] at this; simp at this
      have ea : EV φ pa a = 0 := Finset.sum_eq_zero fun i _ => (hi i).elim
      have eb : EV φ pb b = 0 := Finset.sum_eq_zero fun j _ => (hj j).elim
      rw [ea, eb]
    · obtain ⟨c, L, hL, hrep, _⟩ :=
        chooser_hinge hφ s (s.min' hne) (s.min'_mem hne) (fun x hx => s.min'_le x hx)
      rw [EV_of_hinge hrep pa a has, EV_of_hinge hrep pb b hbs, hW]
      have := list_weighted_le L (fun q hq => (hL q hq).1) (fun t => shortfall t pa a) (fun t => shortfall t pb b) h
      linarith

theorem common_cause_floor (ρ q₁ q₂ : ℝ) (hρ : ρ ≤ 1) (h₁ : 0 ≤ q₁) (h₂ : 0 ≤ q₂) :
    ρ ≤ ρ + (1 - ρ) * q₁ * q₂ ∧ ∀ q : ℝ, 0 ≤ q → ∀ n : ℕ, ρ ≤ ρ + (1 - ρ) * q ^ n := by
  refine ⟨?_, fun q hq n => ?_⟩
  · have : 0 ≤ (1 - ρ) * q₁ * q₂ := mul_nonneg (mul_nonneg (by linarith) h₁) h₂
    linarith
  · have : 0 ≤ (1 - ρ) * q ^ n := mul_nonneg (by linarith) (pow_nonneg hq n)
    linarith

theorem common_cause_antitone (ρ q : ℝ) (hρ : ρ ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    Antitone fun n : ℕ => ρ + (1 - ρ) * q ^ n := by
  intro m n hmn
  have := pow_le_pow_of_le_one hq0 hq1 hmn
  have h1 : (1 - ρ) * q ^ n ≤ (1 - ρ) * q ^ m := mul_le_mul_of_nonneg_left this (by linarith)
  simp only
  linarith

theorem common_cause_limit (ρ q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Tendsto (fun n : ℕ => ρ + (1 - ρ) * q ^ n) atTop (𝓝 ρ) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul (1 - ρ)
  have h2 := h.const_add ρ
  simpa using h2

end Application
