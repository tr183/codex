import Mathlib

noncomputable section

open Classical Finset

namespace Lex

namespace Disclosure

variable {ι β : Type*} [Fintype ι] [Fintype β]

def IsDist {γ : Type*} [Fintype γ] (q : γ → ℝ) : Prop := (∀ j, 0 ≤ q j) ∧ ∑ j, q j = 1

def mass (S : ι → Finset β) (q : β → ℝ) (i : ι) : ℝ := ∑ j ∈ S i, q j

def Admissible (κ : ℝ) (P : ι → β → ℝ) : Prop := (∀ i, IsDist (P i)) ∧ ∀ i k j, P i j ≤ κ * P k j

def colMass (S : ι → Finset β) (d : ι → ℝ) (j : β) : ℝ := ∑ i, if j ∈ S i then d i else 0

def v (κ f : ℝ) : ℝ := κ * f / (1 + (κ - 1) * f)

omit [Fintype ι] in
theorem mass_eq (S : ι → Finset β) (q : β → ℝ) (i : ι) :
    mass S q i = ∑ j, if j ∈ S i then q j else 0 := by
  rw [Finset.sum_ite_mem, Finset.univ_inter]
  rfl

omit [Fintype ι] in
theorem mass_nonneg {S : ι → Finset β} {q : β → ℝ} (hq : IsDist q) (i : ι) : 0 ≤ mass S q i :=
  Finset.sum_nonneg fun j _ => hq.1 j

omit [Fintype ι] in
theorem mass_le_one {S : ι → Finset β} {q : β → ℝ} (hq : IsDist q) (i : ι) : mass S q i ≤ 1 := by
  rw [← hq.2]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => hq.1 j

theorem one_le_denom {κ f : ℝ} (hκ : 1 ≤ κ) (hf : 0 ≤ f) : 1 ≤ 1 + (κ - 1) * f := by
  nlinarith

theorem v_nonneg {κ f : ℝ} (hκ : 1 ≤ κ) (hf : 0 ≤ f) : 0 ≤ v κ f := by
  unfold v
  have := one_le_denom hκ hf
  apply div_nonneg <;> nlinarith

theorem v_le_one {κ f : ℝ} (hκ : 1 ≤ κ) (hf : 0 ≤ f) (hf1 : f ≤ 1) : v κ f ≤ 1 := by
  unfold v
  have h := one_le_denom hκ hf
  rw [div_le_one (by linarith)]
  nlinarith

theorem v_lt_one {κ f : ℝ} (hκ : 1 ≤ κ) (hf : 0 ≤ f) (hf1 : f < 1) : v κ f < 1 := by
  unfold v
  have h := one_le_denom hκ hf
  rw [div_lt_one (by linarith)]
  nlinarith

theorem v_one {κ : ℝ} (hκ : 1 ≤ κ) : v κ 1 = 1 := by
  unfold v
  have : (1 + (κ - 1) * 1) = κ := by ring
  rw [this, mul_one, div_self (by linarith)]

theorem v_ratio_one (f : ℝ) : v 1 f = f := by
  unfold v
  simp

theorem v_mono {κ κ' f : ℝ} (hκ : 1 ≤ κ) (hκκ' : κ ≤ κ') (hf : 0 ≤ f) (hf1 : f ≤ 1) : v κ f ≤ v κ' f := by
  unfold v
  have h1 := one_le_denom hκ hf
  have h2 := one_le_denom (le_trans hκ hκκ') hf
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_nonneg (mul_nonneg hf (sub_nonneg.2 hf1)) (sub_nonneg.2 hκκ')]

theorem avg_bound [Nonempty ι] {κ f : ℝ} (hκ : 1 ≤ κ) (hf0 : 0 ≤ f) (hf1 : f ≤ 1) {S : ι → Finset β}
    {d : ι → ℝ} (hd : IsDist d) (hcol : ∀ j, colMass S d j ≤ f) {P : ι → β → ℝ} (hP : Admissible κ P) :
    (∑ i, d i * mass S (P i) i) * (1 + (κ - 1) * f) ≤ κ * f := by
  have hmin : ∀ j, ∃ k, ∀ i, P k j ≤ P i j := fun j => by
    obtain ⟨k, -, hk⟩ := Finset.exists_min_image Finset.univ (fun i => P i j) Finset.univ_nonempty
    exact ⟨k, fun i => hk i (Finset.mem_univ _)⟩
  choose k hk using hmin
  set s : β → ℝ := fun j => P (k j) j with hs
  have hs_le : ∀ i j, P i j ≤ κ * s j := fun i j => hP.2 i (k j) j
  have hs_ge : ∀ i j, s j ≤ P i j := fun i j => hk j i
  have hs_nn : ∀ j, 0 ≤ s j := fun j => (hP.1 (k j)).1 j
  set A := ∑ i, d i * mass S (P i) i with hA
  set T := ∑ j, s j with hT
  have hT_nn : 0 ≤ T := Finset.sum_nonneg fun j _ => hs_nn j

  have hcomp : ∀ j, ∑ i, (if j ∈ S i then 0 else d i) = 1 - colMass S d j := by
    intro j
    have : ∀ i, (if j ∈ S i then 0 else d i) = d i - (if j ∈ S i then d i else 0) := by
      intro i; split_ifs <;> ring
    simp_rw [this, Finset.sum_sub_distrib, hd.2, colMass]

  have h1 : A ≤ κ * f * T := by
    have e1 : A = ∑ i, ∑ j, d i * (if j ∈ S i then P i j else 0) := by
      simp_rw [hA, mass_eq, Finset.mul_sum]
    have e2 : ∑ i, ∑ j, d i * (if j ∈ S i then κ * s j else 0) = ∑ j, κ * s j * colMass S d j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [colMass, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> ring
    calc A = ∑ i, ∑ j, d i * (if j ∈ S i then P i j else 0) := e1
      _ ≤ ∑ i, ∑ j, d i * (if j ∈ S i then κ * s j else 0) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          apply mul_le_mul_of_nonneg_left _ (hd.1 i)
          split_ifs
          · exact hs_le i j
          · exact le_rfl
      _ = ∑ j, κ * s j * colMass S d j := e2
      _ ≤ ∑ j, κ * s j * f := by
          refine Finset.sum_le_sum fun j _ => ?_
          apply mul_le_mul_of_nonneg_left (hcol j)
          exact mul_nonneg (by linarith) (hs_nn j)
      _ = κ * f * T := by rw [hT, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; ring

  have h2 : (1 - f) * T ≤ 1 - A := by
    have e1 : 1 - A = ∑ i, ∑ j, d i * (if j ∈ S i then 0 else P i j) := by
      have one : (1 : ℝ) = ∑ i, ∑ j, d i * P i j := by
        simp_rw [← Finset.mul_sum, (hP.1 _).2, mul_one, hd.2]
      rw [one, hA]
      simp_rw [mass_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    have e2 : ∑ i, ∑ j, d i * (if j ∈ S i then 0 else s j) = ∑ j, s j * (1 - colMass S d j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hcomp j, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> ring
    calc (1 - f) * T = ∑ j, s j * (1 - f) := by
          rw [hT, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; ring
      _ ≤ ∑ j, s j * (1 - colMass S d j) := by
          refine Finset.sum_le_sum fun j _ => ?_
          apply mul_le_mul_of_nonneg_left _ (hs_nn j)
          linarith [hcol j]
      _ = ∑ i, ∑ j, d i * (if j ∈ S i then 0 else s j) := e2.symm
      _ ≤ ∑ i, ∑ j, d i * (if j ∈ S i then 0 else P i j) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          apply mul_le_mul_of_nonneg_left _ (hd.1 i)
          split_ifs
          · exact le_rfl
          · exact hs_ge i j
      _ = 1 - A := e1.symm
  have hκf : 0 ≤ κ * f := mul_nonneg (by linarith) hf0
  have h1f : 0 ≤ 1 - f := by linarith
  nlinarith [mul_le_mul_of_nonneg_right h1 h1f, mul_le_mul_of_nonneg_left h2 hκf]

theorem upper_bound [Nonempty ι] {κ f : ℝ} (hκ : 1 ≤ κ) (hf0 : 0 ≤ f) (hf1 : f ≤ 1) {S : ι → Finset β}
    {d : ι → ℝ} (hd : IsDist d) (hcol : ∀ j, colMass S d j ≤ f) {P : ι → β → ℝ} (hP : Admissible κ P) :
    ∃ i, mass S (P i) i ≤ v κ f := by
  obtain ⟨i₀, -, hi₀⟩ :=
    Finset.exists_min_image Finset.univ (fun i => mass S (P i) i) Finset.univ_nonempty
  refine ⟨i₀, ?_⟩
  have hav := avg_bound hκ hf0 hf1 hd hcol hP
  have hZ := one_le_denom hκ hf0
  have hle : mass S (P i₀) i₀ ≤ ∑ i, d i * mass S (P i) i := by
    calc mass S (P i₀) i₀ = ∑ i, d i * mass S (P i₀) i₀ := by rw [← Finset.sum_mul, hd.2, one_mul]
      _ ≤ ∑ i, d i * mass S (P i) i :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hi₀ i (Finset.mem_univ _)) (hd.1 i)
  unfold v
  rw [le_div_iff₀ (by linarith)]
  nlinarith

omit [Fintype ι] in

theorem attain {κ f : ℝ} (hκ : 1 ≤ κ) (hf0 : 0 ≤ f) {S : ι → Finset β} {q : β → ℝ} (hq : IsDist q)
    (hqf : ∀ i, f ≤ mass S q i) :
    ∃ P : ι → β → ℝ, Admissible κ P ∧ ∀ i, v κ f ≤ mass S (P i) i := by
  set Z := 1 + (κ - 1) * f with hZdef
  have hZ : 1 ≤ Z := one_le_denom hκ hf0
  have hZpos : 0 < Z := by linarith
  set u := fun i => mass S q i with hu
  set m : ι → ℝ := fun i => if f = 0 then 1 else 1 + (κ - 1) * f / u i with hm
  have hm_lo : ∀ i, 1 ≤ m i := by
    intro i
    simp only [hm]
    split_ifs with h
    · exact le_rfl
    · have hupos : 0 < u i := lt_of_lt_of_le (lt_of_le_of_ne hf0 (Ne.symm h)) (hqf i)
      have : 0 ≤ (κ - 1) * f / u i := div_nonneg (mul_nonneg (by linarith) hf0) hupos.le
      linarith
  have hm_hi : ∀ i, m i ≤ κ := by
    intro i
    simp only [hm]
    split_ifs with h
    · exact hκ
    · have hupos : 0 < u i := lt_of_lt_of_le (lt_of_le_of_ne hf0 (Ne.symm h)) (hqf i)
      have : (κ - 1) * f / u i ≤ κ - 1 := by
        rw [div_le_iff₀ hupos]
        exact mul_le_mul_of_nonneg_left (hqf i) (by linarith)
      linarith
  have hmu : ∀ i, (m i - 1) * u i = (κ - 1) * f := by
    intro i
    simp only [hm]
    split_ifs with h
    · simp [h]
    · have hupos : 0 < u i := lt_of_lt_of_le (lt_of_le_of_ne hf0 (Ne.symm h)) (hqf i)
      field_simp
      ring
  set P : ι → β → ℝ := fun i j => q j / Z * (if j ∈ S i then m i else 1) with hP
  have hfac_lo : ∀ i j, 1 ≤ (if j ∈ S i then m i else 1) := by
    intro i j; split_ifs
    · exact hm_lo i
    · exact le_rfl
  have hfac_hi : ∀ i j, (if j ∈ S i then m i else 1) ≤ κ := by
    intro i j; split_ifs
    · exact hm_hi i
    · exact hκ
  have hqZ : ∀ j, 0 ≤ q j / Z := fun j => div_nonneg (hq.1 j) hZpos.le
  refine ⟨P, ⟨fun i => ⟨fun j => ?_, ?_⟩, fun i k j => ?_⟩, fun i => ?_⟩
  · exact mul_nonneg (hqZ j) (by linarith [hfac_lo i j])
  ·
    have : ∀ j, P i j = (q j + (m i - 1) * (if j ∈ S i then q j else 0)) / Z := by
      intro j; simp only [hP]; split_ifs <;> ring
    simp_rw [this, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← mass_eq, hq.2]
    rw [hmu i, div_self hZpos.ne']
  ·
    calc P i j ≤ q j / Z * κ := mul_le_mul_of_nonneg_left (hfac_hi i j) (hqZ j)
      _ = κ * (q j / Z * 1) := by ring
      _ ≤ κ * P k j := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hfac_lo k j) (hqZ j)) (by linarith)
  ·
    have e : mass S (P i) i = (u i + (κ - 1) * f) / Z := by
      have : mass S (P i) i = ∑ j ∈ S i, q j / Z * m i := by
        refine Finset.sum_congr rfl fun j hj => ?_
        simp only [hP, hj, ↓reduceIte]
      rw [this, ← Finset.sum_mul, ← Finset.sum_div]
      have h2 := hmu i
      simp only [hu, mass] at h2 ⊢
      field_simp
      linarith
    rw [e]
    unfold v
    apply div_le_div_of_nonneg_right _ hZpos.le
    have := hqf i
    simp only [hu]
    linarith

theorem exists_dual [Nonempty β] {S : ι → Finset β} {f : ℝ}
    (hf : ∀ q : β → ℝ, IsDist q → ∃ i, mass S q i ≤ f) :
    ∃ d : ι → ℝ, IsDist d ∧ ∀ j, colMass S d j ≤ f := by
  set U : Set (ι → ℝ) := {x | ∀ i, f < x i} with hUdef
  set C : Set (ι → ℝ) := {x | ∃ q : β → ℝ, IsDist q ∧ x = fun i => mass S q i} with hCdef
  have hUopen : IsOpen U := by
    have : U = ⋂ i, {x : ι → ℝ | f < x i} := by ext x; simp [hUdef]
    rw [this]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
  have hUconv : Convex ℝ U := by
    intro x hx y hy a b ha hb hab i
    simp only [hUdef, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
    show f < a * x i + b * y i
    rcases ha.eq_or_lt with h | h
    · subst h
      have : b = 1 := by linarith
      subst this
      simpa using hy i
    · have e : f = a * f + b * f := by rw [← add_mul, hab, one_mul]
      have h1 := mul_pos h (sub_pos.2 (hx i))
      have h2 := mul_nonneg hb (sub_pos.2 (hy i)).le
      rw [mul_sub] at h1 h2
      linarith
  have hCconv : Convex ℝ C := by
    rintro x ⟨q, hq, rfl⟩ y ⟨q', hq', rfl⟩ a b ha hb hab
    refine ⟨fun j => a * q j + b * q' j, ⟨fun j => ?_, ?_⟩, ?_⟩
    · exact add_nonneg (mul_nonneg ha (hq.1 j)) (mul_nonneg hb (hq'.1 j))
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hq.2, hq'.2]; linarith
    · ext i
      simp [mass, Finset.sum_add_distrib, Finset.mul_sum]
  have hdisj : Disjoint U C := by
    rw [Set.disjoint_left]
    rintro x hxU ⟨q, hq, rfl⟩
    obtain ⟨i, hi⟩ := hf q hq
    exact absurd (hxU i) (not_lt.2 hi)
  obtain ⟨φ, u, hφU, hφC⟩ := geometric_hahn_banach_open hUconv hUopen hCconv hdisj
  set e : ι → ℝ := fun i => φ (fun j => if i = j then 1 else 0) with he
  have hrep : ∀ x : ι → ℝ, φ x = ∑ i, x i * e i := by
    intro x
    have := LinearMap.pi_apply_eq_sum_univ (φ : (ι → ℝ) →ₗ[ℝ] ℝ) x
    simpa [smul_eq_mul] using this

  have hconst : ∀ c : ℝ, f < c → c * ∑ i, e i < u := by
    intro c hc
    have := hφU (fun _ => c) (fun i => hc)
    rwa [hrep, ← Finset.mul_sum] at this

  have he_nonpos : ∀ i₀, e i₀ ≤ 0 := by
    intro i₀
    by_contra hpos
    push Not at hpos
    set c0 := (f + 1) * ∑ i, e i
    set t := max 0 ((u - c0) / e i₀)
    have ht : 0 ≤ t := le_max_left _ _
    have hxU : (fun i => f + 1 + if i = i₀ then t else 0) ∈ U := by
      intro i
      show f < f + 1 + if i = i₀ then t else 0
      split_ifs <;> linarith
    have h1 := hφU _ hxU
    rw [hrep] at h1
    have hsum : ∑ i, (f + 1 + if i = i₀ then t else 0) * e i = c0 + t * e i₀ := by
      have : ∀ i, (f + 1 + if i = i₀ then t else 0) * e i = (f + 1) * e i + (if i = i₀ then t * e i else 0) := by
        intro i; split_ifs <;> ring
      simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rfl
    rw [hsum] at h1
    have : u - c0 ≤ t * e i₀ := by
      have h2 : (u - c0) / e i₀ ≤ t := le_max_right _ _
      calc u - c0 = (u - c0) / e i₀ * e i₀ := by field_simp
        _ ≤ t * e i₀ := mul_le_mul_of_nonneg_right h2 hpos.le
    linarith

  have hβ : (0 : ℝ) < Fintype.card β := by exact_mod_cast Fintype.card_pos
  set q0 : β → ℝ := fun _ => 1 / Fintype.card β
  have hq0 : IsDist q0 := by
    refine ⟨fun j => by positivity, ?_⟩
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  have hC0 := hφC _ ⟨q0, hq0, rfl⟩

  have hsum_neg : ∑ i, e i < 0 := by
    have hle : ∑ i, e i ≤ 0 := Finset.sum_nonpos fun i _ => he_nonpos i
    rcases hle.lt_or_eq with h | h
    · exact h
    · exfalso
      have hz : ∀ i, e i = 0 := by
        intro i
        exact (Finset.sum_eq_zero_iff_of_nonpos fun i _ => he_nonpos i).1 h i (Finset.mem_univ _)
      have a1 := hconst (f + 1) (by linarith)
      rw [h, mul_zero] at a1
      rw [hrep] at hC0
      simp [hz] at hC0
      linarith

  have hfu : f * ∑ i, e i ≤ u := by
    by_contra hlt
    push Not at hlt
    have hs : -∑ i, e i ≠ 0 := by linarith
    set ε := (f * ∑ i, e i - u) / (-∑ i, e i)
    have hε : 0 < ε := div_pos (by linarith) (by linarith)
    have h1 := hconst (f + ε) (by linarith)
    have h2 : ε * (-∑ i, e i) = f * ∑ i, e i - u := div_mul_cancel₀ _ hs
    have h3 : (f + ε) * ∑ i, e i = f * ∑ i, e i - ε * (-∑ i, e i) := by ring
    rw [h3, h2] at h1
    linarith

  have hcolumn : ∀ j, u ≤ ∑ i, (if j ∈ S i then e i else 0) := by
    intro j
    set qj : β → ℝ := fun j' => if j' = j then 1 else 0
    have hqj : IsDist qj := by
      refine ⟨fun j' => by simp only [qj]; split_ifs <;> norm_num, ?_⟩
      simp [qj]
    have h := hφC _ ⟨qj, hqj, rfl⟩
    rw [hrep] at h
    have : ∀ i, mass S qj i * e i = if j ∈ S i then e i else 0 := by
      intro i
      simp only [mass, qj, Finset.sum_ite_eq']
      split_ifs <;> ring
    simpa [this] using h
  set se := ∑ i, e i
  refine ⟨fun i => e i / se, ⟨fun i => div_nonneg_of_nonpos (he_nonpos i) hsum_neg.le, ?_⟩, fun j => ?_⟩
  · rw [← Finset.sum_div, div_self hsum_neg.ne]
  · have : colMass S (fun i => e i / se) j = (∑ i, (if j ∈ S i then e i else 0)) / se := by
      rw [colMass, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
    rw [this, div_le_iff_of_neg hsum_neg]
    linarith [hcolumn j]

theorem isCompact_dists : IsCompact {q : β → ℝ | IsDist q} := by
  have hsub : {q : β → ℝ | IsDist q} ⊆ Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1) := by
    intro q hq j _
    refine ⟨hq.1 j, ?_⟩
    rw [← hq.2]
    exact Finset.single_le_sum (fun j _ => hq.1 j) (Finset.mem_univ j)
  have hclosed : IsClosed {q : β → ℝ | IsDist q} := by
    have : {q : β → ℝ | IsDist q} = (⋂ j, {q : β → ℝ | 0 ≤ q j}) ∩ {q | ∑ j, q j = 1} := by
      ext q; simp [IsDist]
    rw [this]
    refine IsClosed.inter (isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)) ?_
    exact isClosed_eq (continuous_finsetSum _ fun j _ => continuous_apply j) continuous_const
  exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub

theorem exists_value [Nonempty ι] [Nonempty β] (S : ι → Finset β) :
    ∃ f : ℝ, ∃ q : β → ℝ, IsDist q ∧ (∀ i, f ≤ mass S q i) ∧ ∀ q', IsDist q' → ∃ i, mass S q' i ≤ f := by
  set g : (β → ℝ) → ℝ := fun q => Finset.univ.inf' Finset.univ_nonempty (fun i => mass S q i)
  have hcont : ContinuousOn g {q | IsDist q} := by
    apply ContinuousOn.finset_inf'_apply
    intro i _
    exact (continuous_finsetSum _ fun j _ => continuous_apply j).continuousOn
  have hne : ({q : β → ℝ | IsDist q}).Nonempty := by
    have hβ : (0 : ℝ) < Fintype.card β := by exact_mod_cast Fintype.card_pos
    refine ⟨fun _ => 1 / Fintype.card β, fun j => by positivity, ?_⟩
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  obtain ⟨q, hq, hmax⟩ := isCompact_dists.exists_isMaxOn hne hcont
  refine ⟨g q, q, hq, fun i => Finset.inf'_le _ (Finset.mem_univ i), fun q' hq' => ?_⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i => mass S q' i)
  exact ⟨i, by rw [← hi]; exact hmax hq'⟩

theorem disclosure_value [Nonempty ι] [Nonempty β] (S : ι → Finset β) {κ : ℝ} (hκ : 1 ≤ κ) :
    ∃ f : ℝ, 0 ≤ f ∧ f ≤ 1 ∧
      (∃ q : β → ℝ, IsDist q ∧ ∀ i, f ≤ mass S q i) ∧
      (∀ q : β → ℝ, IsDist q → ∃ i, mass S q i ≤ f) ∧
      (∃ d : ι → ℝ, IsDist d ∧ ∀ j, colMass S d j ≤ f) ∧
      (∃ P, Admissible κ P ∧ ∀ i, v κ f ≤ mass S (P i) i) ∧
      (∀ P, Admissible κ P → ∃ i, mass S (P i) i ≤ v κ f) := by
  obtain ⟨f, q, hq, hqf, hbest⟩ := exists_value S
  have i₀ : ι := Classical.arbitrary ι
  have hf0 : 0 ≤ f := by
    obtain ⟨i, hi⟩ := hbest q hq
    exact le_trans (mass_nonneg hq i) hi
  have hf1 : f ≤ 1 := le_trans (hqf i₀) (mass_le_one hq i₀)
  obtain ⟨d, hd, hcol⟩ := exists_dual hbest
  exact ⟨f, hf0, hf1, ⟨q, hq, hqf⟩, hbest, ⟨d, hd, hcol⟩, attain hκ hf0 hq hqf,
    fun P hP => upper_bound hκ hf0 hf1 hd hcol hP⟩

omit [Fintype ι] in

theorem value_unique {S : ι → Finset β} {κ f w : ℝ}
    (hmet : ∃ P, Admissible κ P ∧ ∀ i, w ≤ mass S (P i) i)
    (hcap : ∀ P, Admissible κ P → ∃ i, mass S (P i) i ≤ w)
    (hmet' : ∃ P, Admissible κ P ∧ ∀ i, v κ f ≤ mass S (P i) i)
    (hcap' : ∀ P, Admissible κ P → ∃ i, mass S (P i) i ≤ v κ f) : w = v κ f := by
  obtain ⟨P, hP, hPw⟩ := hmet
  obtain ⟨P', hP', hP'v⟩ := hmet'
  obtain ⟨i, hi⟩ := hcap' P hP
  obtain ⟨i', hi'⟩ := hcap P' hP'
  linarith [hPw i, hP'v i']

omit [Fintype ι] in

theorem certain_iff [Nonempty ι] {κ : ℝ} (hκ : 1 ≤ κ) (S : ι → Finset β) :
    (∃ P, Admissible κ P ∧ ∀ i, mass S (P i) i = 1) ↔ ∃ j, ∀ i, j ∈ S i := by
  constructor
  · rintro ⟨P, hP, hone⟩
    have i₀ : ι := Classical.arbitrary ι
    obtain ⟨j, hj⟩ : ∃ j, 0 < P i₀ j := by
      by_contra h
      push Not at h
      have : ∑ j, P i₀ j ≤ 0 := Finset.sum_nonpos fun j _ => h j
      linarith [(hP.1 i₀).2]
    refine ⟨j, fun i => ?_⟩
    by_contra hji

    have hzero : ∑ j' ∈ Finset.univ.filter (fun j' => j' ∉ S i), P i j' = 0 := by
      have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun j' => j' ∈ S i) (P i)
      have hfil : Finset.univ.filter (fun j' => j' ∈ S i) = S i := by ext; simp
      rw [hfil, (hP.1 i).2] at hsplit
      have := hone i
      simp only [mass] at this
      linarith
    have hPij : P i j = 0 := by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun j' _ => (hP.1 i).1 j').1 hzero j
      exact this (by simp [hji])
    have := hP.2 i₀ i j
    rw [hPij, mul_zero] at this
    linarith
  · rintro ⟨j, hj⟩
    refine ⟨fun _ j' => if j' = j then 1 else 0, ⟨fun i => ⟨fun j' => ?_, ?_⟩, fun i k j' => ?_⟩, fun i => ?_⟩
    · show (0 : ℝ) ≤ if j' = j then 1 else 0
      split_ifs <;> norm_num
    · simp
    · show (if j' = j then (1 : ℝ) else 0) ≤ κ * if j' = j then 1 else 0
      split_ifs <;> linarith
    · simp [mass, Finset.sum_ite_eq', hj i]

def S3 : Fin 3 → Finset (Fin 3) := fun i => Finset.univ.erase i

theorem three_pairwise (i k : Fin 3) : ∃ j, j ∈ S3 i ∧ j ∈ S3 k := by
  fin_cases i <;> fin_cases k <;> decide

theorem three_no_safe : ¬ ∃ j, ∀ i, j ∈ S3 i := by
  rintro ⟨j, hj⟩
  exact (Finset.mem_erase.1 (hj j)).1 rfl

theorem three_no_certainty {κ : ℝ} (hκ : 1 ≤ κ) :
    ¬ ∃ P : Fin 3 → Fin 3 → ℝ, Admissible κ P ∧ ∀ i, mass S3 (P i) i = 1 :=
  fun h => three_no_safe ((certain_iff hκ S3).1 h)

theorem three_mass (q : Fin 3 → ℝ) (i : Fin 3) : mass S3 q i = q 0 + q 1 + q 2 - q i := by
  fin_cases i <;> simp [mass, S3, Fin.sum_univ_three, Finset.sum_erase_eq_sub]

theorem three_uniform : IsDist (fun _ : Fin 3 => (1 / 3 : ℝ)) ∧ ∀ i, mass S3 (fun _ => 1 / 3) i = 2 / 3 := by
  refine ⟨⟨fun _ => by norm_num, by simp⟩, fun i => ?_⟩
  rw [three_mass]; norm_num

theorem three_dual : IsDist (fun _ : Fin 3 => (1 / 3 : ℝ)) ∧ ∀ j, colMass S3 (fun _ => 1 / 3) j = 2 / 3 := by
  refine ⟨⟨fun _ => by norm_num, by simp⟩, fun j => ?_⟩
  fin_cases j <;> simp [colMass, S3, Fin.sum_univ_three] <;> norm_num

theorem three_f (q : Fin 3 → ℝ) (hq : IsDist q) : ∃ i, mass S3 q i ≤ 2 / 3 := by
  by_contra h
  push Not at h
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  rw [three_mass] at h0 h1 h2
  have hs := hq.2
  simp [Fin.sum_univ_three] at hs
  simp at h0 h1 h2
  linarith

theorem three_v {κ : ℝ} (hκ : 1 ≤ κ) : v κ (2 / 3) = 2 * κ / (1 + 2 * κ) := by
  unfold v
  have : (0 : ℝ) < 1 + 2 * κ := by linarith
  field_simp
  ring

def sym (κ : ℝ) : Fin 3 → Fin 3 → ℝ := fun i j => if i = j then 1 / (1 + 2 * κ) else κ / (1 + 2 * κ)

theorem sym_admissible {κ : ℝ} (hκ : 1 ≤ κ) : Admissible κ (sym κ) := by
  have hpos : (0 : ℝ) < 1 + 2 * κ := by linarith
  refine ⟨fun i => ⟨fun j => ?_, ?_⟩, fun i k j => ?_⟩
  · simp only [sym]; split_ifs <;> positivity
  · fin_cases i <;> simp [sym, Fin.sum_univ_three] <;> field_simp <;> ring
  · simp only [sym]
    split_ifs
    · rw [div_le_iff₀ hpos]; field_simp; nlinarith
    · rw [div_le_iff₀ hpos]; field_simp; nlinarith
    · rw [div_le_iff₀ hpos]; field_simp; nlinarith
    · rw [div_le_iff₀ hpos]; field_simp; nlinarith

theorem sym_success {κ : ℝ} (hκ : 1 ≤ κ) (i : Fin 3) : mass S3 (sym κ i) i = 2 * κ / (1 + 2 * κ) := by
  have hpos : (0 : ℝ) < 1 + 2 * κ := by linarith
  rw [three_mass]
  fin_cases i <;> simp [sym] <;> field_simp <;> ring

theorem three_value {κ : ℝ} (hκ : 1 ≤ κ) :
    Admissible κ (sym κ) ∧ (∀ i, mass S3 (sym κ i) i = 2 * κ / (1 + 2 * κ)) ∧
      (∀ P, Admissible κ P → ∃ i, mass S3 (P i) i ≤ 2 * κ / (1 + 2 * κ)) ∧ 2 * κ / (1 + 2 * κ) < 1 := by
  refine ⟨sym_admissible hκ, sym_success hκ, fun P hP => ?_, ?_⟩
  · rw [← three_v hκ]
    exact upper_bound hκ (by norm_num) (by norm_num) three_dual.1 (fun j => (three_dual.2 j).le) hP
  · rw [← three_v hκ]
    exact v_lt_one hκ (by norm_num) (by norm_num)

def tR (κ : ℝ) : ℝ := 2 * κ / (1 + 2 * κ)

def mR (κ : ℝ) : ℝ := 3 * κ / (1 + 2 * κ)

theorem mR_eq {κ : ℝ} (hκ : 1 ≤ κ) : mR κ = 3 / 2 * tR κ := by
  unfold mR tR; have : (0 : ℝ) < 1 + 2 * κ := by linarith
  field_simp

theorem reversal_threshold {κ : ℝ} (hκ : 1 ≤ κ) : 5 / 2 < 2 * mR κ ↔ 5 / 2 < κ := by
  unfold mR
  have hpos : (0 : ℝ) < 1 + 2 * κ := by linarith
  rw [show 2 * (3 * κ / (1 + 2 * κ)) = 6 * κ / (1 + 2 * κ) by ring, lt_div_iff₀ hpos]
  constructor <;> intro h <;> linarith

theorem reversal_lottery {κ : ℝ} (hκ : 5 / 2 < κ) :
    0 < 1 / mR κ ∧ 1 / mR κ < 1 ∧ (1 / mR κ) * mR κ = 1 ∧ 5 / 2 * (1 / mR κ) < 2 := by
  have hpos : (0 : ℝ) < 1 + 2 * κ := by linarith
  have hm : 5 / 4 < mR κ := by
    have := (reversal_threshold (by linarith)).2 hκ; linarith
  have hm0 : 0 < mR κ := by linarith
  refine ⟨by positivity, ?_, by field_simp, ?_⟩
  · rw [div_lt_one hm0]; linarith
  · rw [show 5 / 2 * (1 / mR κ) = (5 / 2) / mR κ by ring, div_lt_iff₀ hm0]; linarith

theorem reversal_below {κ : ℝ} (hκ1 : 1 ≤ κ) (hκ : κ ≤ 5 / 2) : 2 * mR κ ≤ 5 / 2 := by
  by_contra h
  push Not at h
  have := (reversal_threshold hκ1).1 h
  linarith

theorem reversal_three :
    tR 3 = 6 / 7 ∧ mR 3 = 9 / 7 ∧ (7 / 9 : ℝ) * mR 3 = 1 ∧ 2 - 5 / 2 * (7 / 9 : ℝ) = 1 / 18 ∧
      (2 / 9 : ℝ) + 7 / 9 * (1 - tR 3) = 1 / 3 := by
  unfold tR mR; norm_num

theorem contingent_threshold {κ b : ℝ} (hκ : 1 ≤ κ) :
    (5 / 2 + (1 - tR κ) * b) / 2 < mR κ + (1 - tR κ) * b ↔ 5 / 2 - b < κ := by
  unfold tR mR
  have hpos : (0 : ℝ) < 1 + 2 * κ := by linarith
  have e1 : 1 - 2 * κ / (1 + 2 * κ) = 1 / (1 + 2 * κ) := by field_simp; ring
  rw [e1]
  rw [show (5 / 2 + 1 / (1 + 2 * κ) * b) / 2 = (5 * (1 + 2 * κ) + 2 * b) / (4 * (1 + 2 * κ)) by
        field_simp; ring,
      show 3 * κ / (1 + 2 * κ) + 1 / (1 + 2 * κ) * b = (3 * κ + b) / (1 + 2 * κ) by field_simp]
  rw [div_lt_div_iff₀ (by positivity) hpos]
  constructor <;> intro h <;> nlinarith

theorem prepaid_vs_contingent :
    ¬ ((5 / 2 + 1 / 2) / 2 < mR (9 / 4) + (1 - tR (9 / 4)) * (1 / 2)) ∧
      (5 / 2 + (1 - tR (9 / 4)) * (1 / 2)) / 2 < mR (9 / 4) + (1 - tR (9 / 4)) * (1 / 2) := by
  unfold tR mR; norm_num

end Disclosure

end Lex
