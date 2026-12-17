import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Exposed
import Mathlib.Topology.Algebra.Module.FiniteDimension

noncomputable section

open Finset Filter Topology

open scoped Classical

set_option linter.unusedSectionVars false

namespace Lex

namespace VertexSearch

def Simplex (ι : Type*) [Fintype ι] : Set (ι → ℝ) := {f | (∀ j, 0 ≤ f j) ∧ ∑ j, f j = 1}

structure Data (ι M ρ : Type*) (N : M → Type*) where
  a : ∀ m, N m → ℝ
  X : ∀ m, N m → ι → ℝ
  R : ρ → ι → ℝ

variable {ι M ρ : Type*} [Fintype ι] [Fintype M] [Fintype ρ] {N : M → Type*} [∀ m, Fintype (N m)]

namespace Data

variable (D : Data ι M ρ N)

def x (m : M) (i : N m) (p : ι → ℝ) : ℝ := ∑ j, p j * D.X m i j

def row (r : ρ) (p : ι → ℝ) : ℝ := ∑ j, p j * D.R r j

def cap (m : M) (p : ι → ℝ) (t : ℝ) : ℝ := ∑ i, D.a m i * min (D.x m i p) t

def Weak (m : M) (q p : ι → ℝ) : Prop := ∀ t, D.cap m p t ≤ D.cap m q t

def Strict (m : M) (q p : ι → ℝ) : Prop := ∃ t, D.cap m p t < D.cap m q t

def Beats (B : Finset M) (q p : ι → ℝ) : Prop := (∀ m ∈ B, D.Weak m q p) ∧ ∃ m ∈ B, D.Strict m q p

def Justified (B : Finset M) (p : ι → ℝ) : Prop := p ∈ Simplex ι ∧ ∀ q ∈ Simplex ι, ¬ D.Beats B q p

def CommonJ {κ : Type*} (blk : κ → Finset M) (p : ι → ℝ) : Prop := ∀ k, D.Justified (blk k) p

def IsPrefix (m : M) (p : ι → ℝ) (U : Finset (N m)) : Prop :=
  ∀ i k, k ∈ U → D.x m i p < D.x m k p → i ∈ U

def InCell (p v : ι → ℝ) : Prop :=
  v ∈ Simplex ι ∧ (∀ j, p j = 0 → v j = 0) ∧
    (∀ m i k, D.x m i p ≤ D.x m k p → D.x m i v ≤ D.x m k v) ∧
    (∀ r s, D.row r p ≤ D.row s p → D.row r v ≤ D.row s v)

def step (p q v : ι → ℝ) (ε : ℝ) : ι → ℝ := fun j => p j + ε * (q j - v j)

theorem x_step (m : M) (i : N m) (p q v : ι → ℝ) (ε : ℝ) :
    D.x m i (step p q v ε) = D.x m i p + ε * (D.x m i q - D.x m i v) := by
  unfold x step
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem row_step (r : ρ) (p q v : ι → ℝ) (ε : ℝ) :
    D.row r (step p q v ε) = D.row r p + ε * (D.row r q - D.row r v) := by
  unfold row step
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem x_comb (m : M) (i : N m) (p q : ι → ℝ) (s u : ℝ) :
    D.x m i (s • p + u • q) = s * D.x m i p + u * D.x m i q := by
  unfold x
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem row_comb (r : ρ) (p q : ι → ℝ) (s u : ℝ) :
    D.row r (s • p + u • q) = s * D.row r p + u * D.row r q := by
  unfold row
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem step_mem (p q v : ι → ℝ) (hp : p ∈ Simplex ι) (hq : q ∈ Simplex ι) (hv : v ∈ Simplex ι) (ε : ℝ)
    (h0 : ∀ j, 0 ≤ step p q v ε j) : step p q v ε ∈ Simplex ι := by
  refine ⟨h0, ?_⟩
  unfold step
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hp.2, hq.2, hv.2]
  ring

theorem cap_le {m : M} (ha : ∀ i, 0 ≤ D.a m i) (U : Finset (N m)) (p : ι → ℝ) (t : ℝ) :
    D.cap m p t ≤ ∑ i ∈ U, D.a m i * D.x m i p + t * ∑ i ∈ Uᶜ, D.a m i := by
  unfold cap
  rw [← Finset.sum_add_sum_compl U (fun i => D.a m i * min (D.x m i p) t), Finset.mul_sum]
  apply add_le_add
  · exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (min_le_left _ _) (ha i)
  · refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_comm t]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) (ha i)

theorem cap_split {m : M} (U : Finset (N m)) (p : ι → ℝ) (t : ℝ) (h1 : ∀ i ∈ U, D.x m i p ≤ t)
    (h2 : ∀ i ∉ U, t ≤ D.x m i p) :
    D.cap m p t = ∑ i ∈ U, D.a m i * D.x m i p + t * ∑ i ∈ Uᶜ, D.a m i := by
  unfold cap
  rw [← Finset.sum_add_sum_compl U (fun i => D.a m i * min (D.x m i p) t), Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun i hi => by rw [min_eq_left (h1 i hi)]
  · exact Finset.sum_congr rfl fun i hi => by
      rw [min_eq_right (h2 i (Finset.mem_compl.1 hi)), mul_comm]

theorem cap_sublevel (m : M) (p : ι → ℝ) (t : ℝ) :
    D.cap m p t = ∑ i ∈ univ.filter (fun i => D.x m i p ≤ t), D.a m i * D.x m i p +
      t * ∑ i ∈ (univ.filter (fun i => D.x m i p ≤ t))ᶜ, D.a m i := by
  apply D.cap_split
  · intro i hi
    exact (Finset.mem_filter.1 hi).2
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi
    exact hi.le

theorem prefix_level {m : M} {p : ι → ℝ} {U : Finset (N m)} (hU : D.IsPrefix m p U) :
    ∃ t, D.cap m p t = ∑ i ∈ U, D.a m i * D.x m i p + t * ∑ i ∈ Uᶜ, D.a m i := by
  rcases U.eq_empty_or_nonempty with hE | hne
  · refine ⟨-∑ i, |D.x m i p|, D.cap_split U p _ (by simp [hE]) fun i _ => ?_⟩
    have h1 : |D.x m i p| ≤ ∑ k, |D.x m k p| :=
      Finset.single_le_sum (f := fun k => |D.x m k p|) (fun k _ => abs_nonneg _) (Finset.mem_univ i)
    have h2 := neg_abs_le (D.x m i p)
    linarith
  · refine ⟨U.sup' hne (fun i => D.x m i p), D.cap_split U p _
      (fun i hi => Finset.le_sup' (fun i => D.x m i p) hi) fun i hi => ?_⟩
    obtain ⟨k, hk, hkt⟩ := Finset.exists_mem_eq_sup' hne (fun i => D.x m i p)
    rw [hkt]
    by_contra h
    exact hi (hU i k hk (not_le.1 h))

theorem weak_prefix {m : M} (ha : ∀ i, 0 ≤ D.a m i) {q v : ι → ℝ} (hw : D.Weak m q v) {U : Finset (N m)}
    (hU : D.IsPrefix m v U) : ∑ i ∈ U, D.a m i * D.x m i v ≤ ∑ i ∈ U, D.a m i * D.x m i q := by
  obtain ⟨t, ht⟩ := D.prefix_level hU
  have h1 := hw t
  have h2 := D.cap_le ha U q t
  linarith

theorem prefix_transport {m : M} {p v : ι → ℝ}
    (hO : ∀ i k, D.x m i p ≤ D.x m k p → D.x m i v ≤ D.x m k v) {U : Finset (N m)}
    (hU : D.IsPrefix m p U) : D.IsPrefix m v U := by
  intro i k hk hlt
  apply hU i k hk
  by_contra h
  exact absurd (hO k i (not_lt.1 h)) (not_le.2 hlt)

theorem sum_sub_eq {m : M} (U : Finset (N m)) (q v : ι → ℝ) :
    ∑ i ∈ U, D.a m i * (D.x m i q - D.x m i v) =
      ∑ i ∈ U, D.a m i * D.x m i q - ∑ i ∈ U, D.a m i * D.x m i v := by
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem weak_step {m : M} (ha : ∀ i, 0 ≤ D.a m i) {p q v : ι → ℝ}
    (hpre : ∀ U, D.IsPrefix m p U → 0 ≤ ∑ i ∈ U, D.a m i * (D.x m i q - D.x m i v))
    {ε : ℝ} (hε : 0 ≤ ε)
    (hop : ∀ i k, D.x m i p < D.x m k p → D.x m i (step p q v ε) < D.x m k (step p q v ε)) :
    D.Weak m (step p q v ε) p := by
  intro t
  set U := univ.filter (fun i => D.x m i (step p q v ε) ≤ t) with hUdef
  have hpU : D.IsPrefix m p U := by
    intro i k hk hlt
    simp only [hUdef, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact le_trans (hop i k hlt).le hk
  rw [D.cap_sublevel m (step p q v ε) t, ← hUdef]
  have h1 := D.cap_le ha U p t
  have h2 := hpre U hpU
  have h3 : ∑ i ∈ U, D.a m i * D.x m i (step p q v ε) =
      ∑ i ∈ U, D.a m i * D.x m i p + ε * ∑ i ∈ U, D.a m i * (D.x m i q - D.x m i v) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [D.x_step]; ring
  rw [h3]
  nlinarith [mul_nonneg hε h2]

theorem strict_step {m : M} (ha : ∀ i, 0 < D.a m i) {p q v : ι → ℝ}
    (hpre : ∀ U, D.IsPrefix m p U → 0 ≤ ∑ i ∈ U, D.a m i * (D.x m i q - D.x m i v))
    {ε : ℝ} (hε : 0 < ε)
    (hop : ∀ i k, D.x m i p < D.x m k p → D.x m i (step p q v ε) < D.x m k (step p q v ε))
    (hne : ∃ i, D.x m i q - D.x m i v ≠ 0) : D.Strict m (step p q v ε) p := by
  set δ : N m → ℝ := fun i => D.x m i q - D.x m i v with hδ
  obtain ⟨i1, hi1⟩ := hne
  obtain ⟨i0, hi0, hmin⟩ := Finset.exists_min_image (univ.filter (fun i => δ i ≠ 0)) (fun i => D.x m i p)
    ⟨i1, by simp [hδ, hi1]⟩
  have hi0' : δ i0 ≠ 0 := (Finset.mem_filter.1 hi0).2
  have below : ∀ i, D.x m i p < D.x m i0 p → δ i = 0 := by
    intro i h
    by_contra hne
    exact absurd (hmin i (by simp [hne])) (not_le.2 h)
  have pos_at : ∀ k, D.x m k p = D.x m i0 p → 0 ≤ δ k := by
    intro k hk
    set U := univ.filter (fun i => D.x m i p < D.x m k p ∨ i = k) with hUdef
    have hU : D.IsPrefix m p U := by
      intro i j hj hlt
      simp only [hUdef, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      rcases hj with h | rfl
      · exact Or.inl (lt_trans hlt h)
      · exact Or.inl hlt
    have hs := hpre U hU
    have hsum : ∑ i ∈ U, D.a m i * (D.x m i q - D.x m i v) = D.a m k * δ k := by
      rw [Finset.sum_eq_single k]
      · intro b hb hbk
        simp only [hUdef, Finset.mem_filter, Finset.mem_univ, true_and, hbk, or_false] at hb
        have := below b (hk ▸ hb)
        simp only [hδ] at this
        rw [this, mul_zero]
      · intro h
        exact absurd (by simp [hUdef]) h
    rw [hsum] at hs
    by_contra hneg
    push Not at hneg
    have := mul_neg_of_pos_of_neg (ha k) hneg
    linarith
  have hδ0 : 0 < δ i0 := lt_of_le_of_ne (pos_at i0 rfl) (Ne.symm hi0')
  refine ⟨D.x m i0 (step p q v ε), ?_⟩
  unfold cap
  apply Finset.sum_lt_sum
  · intro i _
    apply mul_le_mul_of_nonneg_left _ (ha i).le
    rw [D.x_step m i0, D.x_step m i]
    rcases lt_trichotomy (D.x m i p) (D.x m i0 p) with h | h | h
    · have := below i h
      simp only [hδ] at this
      rw [this, mul_zero, add_zero]
    · have hk := pos_at i h
      simp only [hδ] at hk hδ0
      rw [h, min_eq_left (by nlinarith)]
      exact le_min (by nlinarith) (by nlinarith)
    · have := hop i0 i h
      rw [D.x_step m i0, D.x_step m i] at this
      rw [min_eq_right this.le]
      exact min_le_right _ _
  · refine ⟨i0, Finset.mem_univ _, ?_⟩
    apply mul_lt_mul_of_pos_left _ (ha i0)
    rw [D.x_step m i0, min_self]
    simp only [hδ] at hδ0
    rw [min_eq_left (by nlinarith)]
    nlinarith

theorem ev_pos {c : ℝ} (hc : 0 < c) (b : ℝ) : ∀ᶠ ε in 𝓝 (0 : ℝ), 0 < c + ε * b := by
  have hcont : Continuous (fun ε : ℝ => c + ε * b) := by fun_prop
  have := hcont.tendsto 0
  simp only [zero_mul, add_zero] at this
  exact this.eventually (lt_mem_nhds hc)

theorem ev_order {p q v : ι → ℝ} :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ m i k, D.x m i p < D.x m k p →
      D.x m i (step p q v ε) < D.x m k (step p q v ε) := by
  refine Filter.eventually_all.2 fun m => Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun k => ?_
  by_cases h : D.x m i p < D.x m k p
  · filter_upwards [ev_pos (sub_pos.2 h) ((D.x m k q - D.x m k v) - (D.x m i q - D.x m i v))] with ε hε
    intro _
    rw [D.x_step, D.x_step]
    nlinarith
  · exact Filter.Eventually.of_forall fun ε h' => absurd h' h

theorem beats_step (ha : ∀ m i, 0 < D.a m i) (B : Finset M) {p q v : ι → ℝ}
    (hp : p ∈ Simplex ι) (hq : q ∈ Simplex ι) (hv : v ∈ Simplex ι) (hZ : ∀ j, p j = 0 → v j = 0)
    (hpre : ∀ m ∈ B, ∀ U, D.IsPrefix m p U → 0 ≤ ∑ i ∈ U, D.a m i * (D.x m i q - D.x m i v))
    (hne : ∃ m ∈ B, ∃ i, D.x m i q - D.x m i v ≠ 0) :
    ∃ p' ∈ Simplex ι, D.Beats B p' p := by
  have E1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ m i k, D.x m i p < D.x m k p →
      D.x m i (step p q v ε) < D.x m k (step p q v ε) := (D.ev_order).filter_mono nhdsWithin_le_nhds
  have E3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := eventually_mem_nhdsWithin
  have E2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ j, 0 ≤ step p q v ε j := by
    refine Filter.eventually_all.2 fun j => ?_
    by_cases h : p j = 0
    · filter_upwards [E3] with ε hε
      simp only [step, h, hZ j h, zero_add, sub_zero]
      exact mul_nonneg hε.le (hq.1 j)
    · have hpos : 0 < p j := lt_of_le_of_ne (hp.1 j) (Ne.symm h)
      exact ((ev_pos hpos (q j - v j)).filter_mono nhdsWithin_le_nhds).mono fun ε hε => hε.le
  obtain ⟨ε, h1, h2, h3⟩ := (E1.and (E2.and E3)).exists
  refine ⟨step p q v ε, step_mem p q v hp hq hv ε h2, ?_, ?_⟩
  · intro m hm
    exact D.weak_step (fun i => (ha m i).le) (hpre m hm) h3.le (h1 m)
  · obtain ⟨m, hm, hnz⟩ := hne
    exact ⟨m, hm, D.strict_step (ha m) (hpre m hm) h3 (h1 m) hnz⟩

theorem nonzero_of_strict {m : M} {q v : ι → ℝ} (h : D.Strict m q v) : ∃ i, D.x m i q - D.x m i v ≠ 0 := by
  by_contra hz
  push Not at hz
  obtain ⟨t, ht⟩ := h
  have : D.cap m q t = D.cap m v t := by
    unfold cap
    exact Finset.sum_congr rfl fun i _ => by rw [sub_eq_zero.1 (hz i)]
  linarith

theorem justified_of_inCell (ha : ∀ m i, 0 < D.a m i) {B : Finset M} {p v : ι → ℝ}
    (hp : D.Justified B p) (hv : D.InCell p v) : D.Justified B v := by
  refine ⟨hv.1, fun q hq hb => ?_⟩
  obtain ⟨p', hp', hb'⟩ := D.beats_step ha B hp.1 hq hv.1 hv.2.1
    (fun m hm U hU => by
      rw [D.sum_sub_eq]
      exact sub_nonneg.2 (D.weak_prefix (fun i => (ha m i).le) (hb.1 m hm)
        (D.prefix_transport (hv.2.2.1 m) hU)))
    (by obtain ⟨m, hm, hs⟩ := hb.2; exact ⟨m, hm, D.nonzero_of_strict hs⟩)
  exact hp.2 p' hp' hb'

theorem commonJ_of_inCell (ha : ∀ m i, 0 < D.a m i) {κ : Type*} {blk : κ → Finset M} {p v : ι → ℝ}
    (hp : D.CommonJ blk p) (hv : D.InCell p v) : D.CommonJ blk v :=
  fun k => D.justified_of_inCell ha (hp k) hv

theorem tie_of_weak_justified {B : Finset M} {p q : ι → ℝ} (hp : D.Justified B p) (hq : q ∈ Simplex ι)
    (hw : ∀ m ∈ B, D.Weak m q p) : ∀ m ∈ B, ∀ t, D.cap m q t = D.cap m p t := by
  intro m hm t
  refine le_antisymm ?_ (hw m hm t)
  by_contra h
  exact hp.2 q hq ⟨hw, m, hm, t, not_le.1 h⟩

def colA (m : M) (p : ι → ℝ) (U : Finset (N m)) (j : ι) : ℝ := ∑ i ∈ U, D.a m i * (D.X m i j - D.x m i p)

def Az (m : M) (p : ι → ℝ) (U : Finset (N m)) (z : ι → ℝ) : ℝ := ∑ j, D.colA m p U j * z j

def Improving (B : Finset M) (p z : ι → ℝ) : Prop :=
  (∀ j, 0 ≤ z j) ∧ (∀ m ∈ B, ∀ U, D.IsPrefix m p U → 0 ≤ D.Az m p U z) ∧
    ∃ m ∈ B, ∃ U, D.IsPrefix m p U ∧ 0 < D.Az m p U z

def FarkasCert (B : Finset M) (p : ι → ℝ) (y : ∀ m, Finset (N m) → ℝ) : Prop :=
  (∀ m ∈ B, ∀ U, D.IsPrefix m p U → 0 < y m U) ∧
    ∀ j, ∑ m ∈ B, ∑ U ∈ univ.filter (D.IsPrefix m p), y m U * D.colA m p U j ≤ 0

theorem Az_eq (m : M) (p : ι → ℝ) (U : Finset (N m)) (z : ι → ℝ) :
    D.Az m p U z = ∑ i ∈ U, D.a m i * (D.x m i z - (∑ j, z j) * D.x m i p) := by
  unfold Az colA
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e1 : ∀ c : ℝ, D.a m i * (∑ j, z j * D.X m i j - ∑ j, z j * c) =
      ∑ j, D.a m i * (z j * D.X m i j - z j * c) := by
    intro c
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  rw [show D.x m i z = ∑ j, z j * D.X m i j from rfl, e1]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem improving_iff_sum (B : Finset M) (p z : ι → ℝ) :
    D.Improving B p z ↔ (∀ j, 0 ≤ z j) ∧ (∀ m ∈ B, ∀ U, D.IsPrefix m p U → 0 ≤ D.Az m p U z) ∧
      0 < ∑ m ∈ B, ∑ U ∈ univ.filter (D.IsPrefix m p), D.Az m p U z := by
  constructor
  · rintro ⟨hz, hA, m, hm, U, hU, hpos⟩
    refine ⟨hz, hA, Finset.sum_pos' (fun m' hm' => Finset.sum_nonneg fun U' hU' =>
      hA m' hm' U' (Finset.mem_filter.1 hU').2) ⟨m, hm, Finset.sum_pos' (fun U' hU' =>
      hA m hm U' (Finset.mem_filter.1 hU').2) ⟨U, Finset.mem_filter.2 ⟨Finset.mem_univ _, hU⟩, hpos⟩⟩⟩
  · rintro ⟨hz, hA, hpos⟩
    refine ⟨hz, hA, ?_⟩
    by_contra hno
    push Not at hno
    have : ∑ m ∈ B, ∑ U ∈ univ.filter (D.IsPrefix m p), D.Az m p U z ≤ 0 :=
      Finset.sum_nonpos fun m hm => Finset.sum_nonpos fun U hU => hno m hm U (Finset.mem_filter.1 hU).2
    linarith

theorem exists_rival_iff (ha : ∀ m i, 0 < D.a m i) (B : Finset M) {p : ι → ℝ} (hp : p ∈ Simplex ι) :
    (∃ q ∈ Simplex ι, D.Beats B q p) ↔ ∃ z, D.Improving B p z := by
  constructor
  · rintro ⟨q, hq, hw, m, hm, t, ht⟩
    refine ⟨q, hq.1, fun m' hm' U hU => ?_, m, hm, univ.filter (fun i => D.x m i p ≤ t), ?_, ?_⟩
    · rw [D.Az_eq]
      simp only [hq.2, one_mul]
      rw [D.sum_sub_eq]
      exact sub_nonneg.2 (D.weak_prefix (fun i => (ha m' i).le) (hw m' hm') hU)
    · intro i k hk hlt
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact le_trans hlt.le hk
    · rw [D.Az_eq]
      simp only [hq.2, one_mul]
      rw [D.sum_sub_eq]
      have h1 := D.cap_sublevel m p t
      have h2 := D.cap_le (fun i => (ha m i).le) (univ.filter (fun i => D.x m i p ≤ t)) q t
      linarith
  · rintro ⟨z, hz, hA, m0, hm0, U0, hU0, hpos⟩
    set s := ∑ j, z j with hs
    have hs0 : 0 < s := by
      rcases (Finset.sum_nonneg fun j _ => hz j : 0 ≤ s).lt_or_eq with h | h
      · exact h
      · exfalso
        have hz0 : ∀ j, z j = 0 := fun j =>
          (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hz j)).1 h.symm j (Finset.mem_univ j)
        have : D.Az m0 p U0 z = 0 := by unfold Az; simp [hz0]
        linarith
    set q : ι → ℝ := fun j => z j * s⁻¹ with hqdef
    have hq : q ∈ Simplex ι := by
      refine ⟨fun j => mul_nonneg (hz j) (inv_nonneg.2 hs0.le), ?_⟩
      simp only [hqdef, ← Finset.sum_mul, ← hs]
      exact mul_inv_cancel₀ hs0.ne'
    have hxq : ∀ m i, D.x m i q = D.x m i z * s⁻¹ := by
      intro m i
      unfold x
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by simp only [hqdef]; ring
    have hrow : ∀ m U, ∑ i ∈ U, D.a m i * (D.x m i q - D.x m i p) = D.Az m p U z * s⁻¹ := by
      intro m U
      rw [D.Az_eq, Finset.sum_mul, ← hs]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hxq]
      field_simp
    refine D.beats_step ha B hp hq hp (fun j h => h) (fun m hm U hU => ?_) ⟨m0, hm0, ?_⟩
    · rw [hrow]
      exact mul_nonneg (hA m hm U hU) (inv_nonneg.2 hs0.le)
    · by_contra hz'
      push Not at hz'
      have : ∑ i ∈ U0, D.a m0 i * (D.x m0 i q - D.x m0 i p) = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [hz' i, mul_zero]
      rw [hrow] at this
      have := mul_pos hpos (inv_pos.2 hs0)
      linarith

theorem not_improving_of_farkas {B : Finset M} {p : ι → ℝ} {y : ∀ m, Finset (N m) → ℝ}
    (hy : D.FarkasCert B p y) : ¬ ∃ z, D.Improving B p z := by
  rintro ⟨z, hz, hA, m0, hm0, U0, hU0, hpos⟩
  have hS : 0 < ∑ m ∈ B, ∑ U ∈ univ.filter (D.IsPrefix m p), y m U * D.Az m p U z := by
    refine Finset.sum_pos' (fun m hm => Finset.sum_nonneg fun U hU => ?_) ⟨m0, hm0, Finset.sum_pos'
      (fun U hU => ?_) ⟨U0, Finset.mem_filter.2 ⟨Finset.mem_univ _, hU0⟩,
        mul_pos (hy.1 m0 hm0 U0 hU0) hpos⟩⟩
    · have hU' := (Finset.mem_filter.1 hU).2
      exact mul_nonneg (hy.1 m hm U hU').le (hA m hm U hU')
    · have hU' := (Finset.mem_filter.1 hU).2
      exact mul_nonneg (hy.1 m0 hm0 U hU').le (hA m0 hm0 U hU')
  have hS' : ∑ m ∈ B, ∑ U ∈ univ.filter (D.IsPrefix m p), y m U * D.Az m p U z =
      ∑ j, (∑ m ∈ B, ∑ U ∈ univ.filter (D.IsPrefix m p), y m U * D.colA m p U j) * z j := by
    unfold Az
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun U _ => Finset.sum_congr rfl fun j _ => by ring
  have hle : ∑ j, (∑ m ∈ B, ∑ U ∈ univ.filter (D.IsPrefix m p), y m U * D.colA m p U j) * z j ≤ 0 :=
    Finset.sum_nonpos fun j _ => mul_nonpos_of_nonpos_of_nonneg (hy.2 j) (hz j)
  linarith

theorem justified_of_farkas (ha : ∀ m i, 0 < D.a m i) {B : Finset M} {p : ι → ℝ} {y : ∀ m, Finset (N m) → ℝ}
    (hp : p ∈ Simplex ι) (hy : D.FarkasCert B p y) : D.Justified B p :=
  ⟨hp, fun q hq hb => D.not_improving_of_farkas hy ((D.exists_rival_iff ha B hp).1 ⟨q, hq, hb⟩)⟩

theorem beaten_of_improving (ha : ∀ m i, 0 < D.a m i) {B : Finset M} {p z : ι → ℝ}
    (hp : p ∈ Simplex ι) (hz : D.Improving B p z) : ¬ D.Justified B p :=
  fun hJ => by
    obtain ⟨q, hq, hb⟩ := (D.exists_rival_iff ha B hp).2 ⟨z, hz⟩
    exact hJ.2 q hq hb

def cellSet (p : ι → ℝ) : Set (ι → ℝ) := {v | D.InCell p v}

def IsVertex (v : ι → ℝ) : Prop :=
  v ∈ Simplex ι ∧ ∀ y : ι → ℝ, ∑ j, y j = 1 → (∀ j, v j = 0 → y j = 0) →
    (∀ m i k, D.x m i v = D.x m k v → D.x m i y = D.x m k y) →
    (∀ r s, D.row r v = D.row s v → D.row r y = D.row s y) → y = v

theorem simplex_closed : IsClosed (Simplex ι) := by
  have : Simplex ι = (⋂ j, {f : ι → ℝ | 0 ≤ f j}) ∩ {f | ∑ j, f j = 1} := by
    ext f; simp [Simplex]
  rw [this]
  exact (isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)).inter
    (isClosed_eq (by fun_prop) continuous_const)

theorem simplex_compact : IsCompact (Simplex ι) := by
  refine IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : ι → ℝ)) (b := 1)) simplex_closed ?_
  intro f hf
  refine ⟨fun j => hf.1 j, fun j => ?_⟩
  have := Finset.single_le_sum (f := f) (fun k _ => hf.1 k) (Finset.mem_univ j)
  rw [hf.2] at this
  exact this

theorem continuous_x (m : M) (i : N m) : Continuous (D.x m i) := by
  unfold x; fun_prop

theorem continuous_row (r : ρ) : Continuous (D.row r) := by
  unfold row; fun_prop

theorem cell_closed (p : ι → ℝ) : IsClosed (D.cellSet p) := by
  have : D.cellSet p = Simplex ι ∩ (⋂ j, {v : ι → ℝ | p j = 0 → v j = 0}) ∩
      (⋂ m, ⋂ i, ⋂ k, {v | D.x m i p ≤ D.x m k p → D.x m i v ≤ D.x m k v}) ∩
      (⋂ r, ⋂ s, {v | D.row r p ≤ D.row s p → D.row r v ≤ D.row s v}) := by
    ext v
    simp only [cellSet, InCell, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    tauto
  rw [this]
  refine ((simplex_closed.inter (isClosed_iInter fun j => ?_)).inter (isClosed_iInter fun m =>
    isClosed_iInter fun i => isClosed_iInter fun k => ?_)).inter
    (isClosed_iInter fun r => isClosed_iInter fun s => ?_)
  · by_cases h : p j = 0
    · simpa [h] using isClosed_eq (continuous_apply j) continuous_const
    · simp [h]
  · by_cases h : D.x m i p ≤ D.x m k p
    · simpa [h] using isClosed_le (D.continuous_x m i) (D.continuous_x m k)
    · simp [h]
  · by_cases h : D.row r p ≤ D.row s p
    · simpa [h] using isClosed_le (D.continuous_row r) (D.continuous_row s)
    · simp [h]

theorem cell_compact (p : ι → ℝ) : IsCompact (D.cellSet p) :=
  simplex_compact.of_isClosed_subset (D.cell_closed p) fun _ hv => hv.1

theorem cell_convex (p : ι → ℝ) : Convex ℝ (D.cellSet p) := by
  intro y hy z hz s u hs hu hsu
  refine ⟨⟨fun j => ?_, ?_⟩, fun j hj => ?_, fun m i k h => ?_, fun r t h => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg hs (hy.1.1 j)) (mul_nonneg hu (hz.1.1 j))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hy.1.2, hz.1.2]
    linarith
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hy.2.1 j hj, hz.2.1 j hj, mul_zero, add_zero]
  · rw [D.x_comb, D.x_comb]
    exact add_le_add (mul_le_mul_of_nonneg_left (hy.2.2.1 m i k h) hs)
      (mul_le_mul_of_nonneg_left (hz.2.2.1 m i k h) hu)
  · rw [D.row_comb, D.row_comb]
    exact add_le_add (mul_le_mul_of_nonneg_left (hy.2.2.2 r t h) hs)
      (mul_le_mul_of_nonneg_left (hz.2.2.2 r t h) hu)

theorem self_inCell {p : ι → ℝ} (hp : p ∈ Simplex ι) : D.InCell p p :=
  ⟨hp, fun _ h => h, fun _ _ _ h => h, fun _ _ h => h⟩

theorem isVertex_of_extreme {p v : ι → ℝ} (hv : v ∈ (D.cellSet p).extremePoints ℝ) : D.IsVertex v := by
  rw [mem_extremePoints] at hv
  obtain ⟨hvc, hext⟩ := hv
  refine ⟨hvc.1, fun y hy1 hy0 hyx hyr => ?_⟩
  have key : ∀ᶠ ε in 𝓝 (0 : ℝ), step v y v ε ∈ D.cellSet p := by
    have E1 : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ j, 0 ≤ step v y v ε j := by
      refine Filter.eventually_all.2 fun j => ?_
      by_cases h : v j = 0
      · exact Filter.Eventually.of_forall fun ε => by simp [step, h, hy0 j h]
      · have hpos : 0 < v j := lt_of_le_of_ne (hvc.1.1 j) (Ne.symm h)
        exact (ev_pos hpos (y j - v j)).mono fun ε hε => hε.le
    have E2 : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ m i k, D.x m i p ≤ D.x m k p →
        D.x m i (step v y v ε) ≤ D.x m k (step v y v ε) := by
      refine Filter.eventually_all.2 fun m => Filter.eventually_all.2 fun i =>
        Filter.eventually_all.2 fun k => ?_
      by_cases h : D.x m i p ≤ D.x m k p
      · have hv' := hvc.2.2.1 m i k h
        rcases hv'.lt_or_eq with hlt | heq
        · filter_upwards [ev_pos (sub_pos.2 hlt) ((D.x m k y - D.x m k v) - (D.x m i y - D.x m i v))]
            with ε hε
          intro _
          rw [D.x_step, D.x_step]
          nlinarith
        · exact Filter.Eventually.of_forall fun ε _ => by
            rw [D.x_step, D.x_step, heq, hyx m i k heq]
      · exact Filter.Eventually.of_forall fun ε h' => absurd h' h
    have E3 : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ r s, D.row r p ≤ D.row s p →
        D.row r (step v y v ε) ≤ D.row s (step v y v ε) := by
      refine Filter.eventually_all.2 fun r => Filter.eventually_all.2 fun s => ?_
      by_cases h : D.row r p ≤ D.row s p
      · have hv' := hvc.2.2.2 r s h
        rcases hv'.lt_or_eq with hlt | heq
        · filter_upwards [ev_pos (sub_pos.2 hlt) ((D.row s y - D.row s v) - (D.row r y - D.row r v))]
            with ε hε
          intro _
          rw [D.row_step, D.row_step]
          nlinarith
        · exact Filter.Eventually.of_forall fun ε _ => by
            rw [D.row_step, D.row_step, heq, hyr r s heq]
      · exact Filter.Eventually.of_forall fun ε h' => absurd h' h
    filter_upwards [E1, E2, E3] with ε h1 h2 h3
    refine ⟨⟨h1, ?_⟩, fun j hj => ?_, h2, h3⟩
    · unfold step
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hy1, hvc.1.2]
      ring
    · have h0 := hvc.2.1 j hj
      simp [step, h0, hy0 j h0]
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 key
  have hm1 := hball (y := δ / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; linarith)
  have hm2 := hball (y := -(δ / 2)) (by
    rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hδ)]; linarith)
  have hseg : v ∈ openSegment ℝ (step v y v (δ / 2)) (step v y v (-(δ / 2))) := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    funext j
    simp only [step, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have heq := (hext _ hm1 _ hm2 hseg).1
  funext j
  have := congrFun heq j
  simp only [step] at this
  have hd : δ / 2 * (y j - v j) = 0 := by linarith
  rcases mul_eq_zero.1 hd with h | h
  · linarith
  · linarith

def pattern (v : ι → ℝ) : Set ι × Set (Σ m, N m × N m) × Set (ρ × ρ) :=
  ({j | v j = 0}, {s | D.x s.1 s.2.1 v = D.x s.1 s.2.2 v}, {rs | D.row rs.1 v = D.row rs.2 v})

theorem finite_vertices : {v : ι → ℝ | D.IsVertex v}.Finite := by
  refine Set.Finite.of_finite_image (f := D.pattern) (Set.toFinite _) ?_
  intro v hv w hw hpat
  simp only [pattern, Prod.mk.injEq] at hpat
  obtain ⟨h0, hx, hr⟩ := hpat
  refine (hw.2 v hv.1.2 (fun j hj => ?_) (fun m i k hik => ?_) (fun r s hrs => ?_))
  · have : j ∈ {j | w j = 0} := hj
    rw [← h0] at this
    exact this
  · have : (⟨m, i, k⟩ : Σ m, N m × N m) ∈ {s : Σ m, N m × N m | D.x s.1 s.2.1 w = D.x s.1 s.2.2 w} := hik
    rw [← hx] at this
    exact this
  · have : (r, s) ∈ {rs : ρ × ρ | D.row rs.1 w = D.row rs.2 w} := hrs
    rw [← hr] at this
    exact this

def gDraw (r : ι → ℝ) (y : ι → ℝ) : ℝ :=
  if h : (univ.filter fun j => y j ≠ 0).Nonempty then (univ.filter fun j => y j ≠ 0).inf' h r else 0

def gRows [Nonempty ρ] (y : ι → ℝ) : ℝ := univ.inf' univ_nonempty (fun r => D.row r y)

theorem support_nonempty {y : ι → ℝ} (hy : y ∈ Simplex ι) : (univ.filter fun j => y j ≠ 0).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
  have : ∑ j, y j = 0 := Finset.sum_eq_zero fun j _ => by simpa using h (Finset.mem_univ j)
  rw [hy.2] at this
  exact one_ne_zero this

theorem gDraw_spec (r : ι → ℝ) {y : ι → ℝ} (hy : y ∈ Simplex ι) :
    (∀ j, y j ≠ 0 → gDraw r y ≤ r j) ∧ ∃ j, y j ≠ 0 ∧ gDraw r y = r j := by
  have hne := support_nonempty hy
  unfold gDraw
  simp only [hne, ↓reduceDIte]
  refine ⟨fun j hj => Finset.inf'_le _ (by simpa using hj), ?_⟩
  obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_inf' hne r
  exact ⟨j, (Finset.mem_filter.1 hj).2, hjeq⟩

theorem gDraw_mono (r : ι → ℝ) {p v : ι → ℝ} (hv : D.InCell p v) (hp : p ∈ Simplex ι) :
    gDraw r p ≤ gDraw r v := by
  have hpne := support_nonempty hp
  have hvne := support_nonempty hv.1
  unfold gDraw
  simp only [hpne, hvne, ↓reduceDIte]
  apply Finset.inf'_mono
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact fun h => hj (hv.2.1 j h)

theorem exists_vertex_draw (ha : ∀ m i, 0 < D.a m i) {κ : Type*} (blk : κ → Finset M) (r : ι → ℝ)
    {p : ι → ℝ} (hp : D.CommonJ blk p) (hpS : p ∈ Simplex ι) :
    ∃ v, D.IsVertex v ∧ D.CommonJ blk v ∧ gDraw r p ≤ gDraw r v := by
  obtain ⟨v, hv⟩ := (D.cell_compact p).extremePoints_nonempty ⟨p, D.self_inCell hpS⟩
  have hvc : D.InCell p v := hv.1
  exact ⟨v, D.isVertex_of_extreme hv, D.commonJ_of_inCell ha hp hvc, D.gDraw_mono r hvc hpS⟩

theorem exists_vertex_rows [Nonempty ρ] (ha : ∀ m i, 0 < D.a m i) {κ : Type*} (blk : κ → Finset M)
    {p : ι → ℝ} (hp : D.CommonJ blk p) (hpS : p ∈ Simplex ι) :
    ∃ v, D.IsVertex v ∧ D.CommonJ blk v ∧ D.gRows p ≤ D.gRows v := by
  obtain ⟨r0, -, hr0⟩ := Finset.exists_min_image univ (fun r => D.row r p) univ_nonempty
  have hlow : ∀ y, D.InCell p y → D.gRows y = D.row r0 y := by
    intro y hy
    apply le_antisymm (Finset.inf'_le _ (Finset.mem_univ r0))
    exact Finset.le_inf' _ _ fun s _ => hy.2.2.2 r0 s (hr0 s (Finset.mem_univ s))
  let l : StrongDual ℝ (ι → ℝ) := ∑ j, D.R r0 j • ContinuousLinearMap.proj j
  have hl : ∀ y, l y = D.row r0 y := by
    intro y
    simp only [l, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul, row]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hexp : IsExposed ℝ (D.cellSet p) (l.toExposed (D.cellSet p)) :=
    ContinuousLinearMap.toExposed.isExposed
  obtain ⟨z, hz, hzmax⟩ := (D.cell_compact p).exists_isMaxOn ⟨p, D.self_inCell hpS⟩ l.continuous.continuousOn
  have hFne : (l.toExposed (D.cellSet p)).Nonempty := ⟨z, hz, fun y hy => hzmax hy⟩
  obtain ⟨v, hv⟩ := (hexp.isCompact (D.cell_compact p)).extremePoints_nonempty hFne
  have hvA : v ∈ (D.cellSet p).extremePoints ℝ := hexp.isExtreme.extremePoints_subset_extremePoints hv
  have hvc : D.InCell p v := hvA.1
  refine ⟨v, D.isVertex_of_extreme hvA, D.commonJ_of_inCell ha hp hvc, ?_⟩
  rw [hlow p (D.self_inCell hpS), hlow v hvc, ← hl, ← hl]
  exact hv.1.2 p (D.self_inCell hpS)

theorem exists_justified_iff_vertex (ha : ∀ m i, 0 < D.a m i) {κ : Type*} (blk : κ → Finset M) :
    (∃ p ∈ Simplex ι, D.CommonJ blk p) ↔ ∃ v, D.IsVertex v ∧ D.CommonJ blk v := by
  constructor
  · rintro ⟨p, hpS, hp⟩
    obtain ⟨v, hv, hvJ, -⟩ := D.exists_vertex_draw ha blk 0 hp hpS
    exact ⟨v, hv, hvJ⟩
  · rintro ⟨v, hv, hvJ⟩
    exact ⟨v, hv.1, hvJ⟩

theorem finite_search_draw (ha : ∀ m i, 0 < D.a m i) {κ : Type*} (blk : κ → Finset M) (r : ι → ℝ)
    (hne : ∃ p ∈ Simplex ι, D.CommonJ blk p) :
    ∃ v, D.IsVertex v ∧ D.CommonJ blk v ∧ ∀ p ∈ Simplex ι, D.CommonJ blk p → gDraw r p ≤ gDraw r v := by
  have hfin : {v | D.IsVertex v ∧ D.CommonJ blk v}.Finite :=
    D.finite_vertices.subset fun v hv => hv.1
  obtain ⟨p0, hp0S, hp0⟩ := hne
  obtain ⟨v0, hv0, hv0J, -⟩ := D.exists_vertex_draw ha blk r hp0 hp0S
  obtain ⟨v, hv, hvmax⟩ := hfin.toFinset.exists_max_image (gDraw r) ⟨v0, hfin.mem_toFinset.2 ⟨hv0, hv0J⟩⟩
  rw [hfin.mem_toFinset] at hv
  refine ⟨v, hv.1, hv.2, fun p hpS hp => ?_⟩
  obtain ⟨w, hw, hwJ, hpw⟩ := D.exists_vertex_draw ha blk r hp hpS
  exact hpw.trans (hvmax w (hfin.mem_toFinset.2 ⟨hw, hwJ⟩))

theorem finite_search_rows [Nonempty ρ] (ha : ∀ m i, 0 < D.a m i) {κ : Type*} (blk : κ → Finset M)
    (hne : ∃ p ∈ Simplex ι, D.CommonJ blk p) :
    ∃ v, D.IsVertex v ∧ D.CommonJ blk v ∧ ∀ p ∈ Simplex ι, D.CommonJ blk p → D.gRows p ≤ D.gRows v := by
  have hfin : {v | D.IsVertex v ∧ D.CommonJ blk v}.Finite :=
    D.finite_vertices.subset fun v hv => hv.1
  obtain ⟨p0, hp0S, hp0⟩ := hne
  obtain ⟨v0, hv0, hv0J, -⟩ := D.exists_vertex_rows ha blk hp0 hp0S
  obtain ⟨v, hv, hvmax⟩ := hfin.toFinset.exists_max_image D.gRows ⟨v0, hfin.mem_toFinset.2 ⟨hv0, hv0J⟩⟩
  rw [hfin.mem_toFinset] at hv
  refine ⟨v, hv.1, hv.2, fun p hpS hp => ?_⟩
  obtain ⟨w, hw, hwJ, hpw⟩ := D.exists_vertex_rows ha blk hp hpS
  exact hpw.trans (hvmax w (hfin.mem_toFinset.2 ⟨hw, hwJ⟩))

end Data

end VertexSearch

end Lex
