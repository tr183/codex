import Lex.DrawRanges
import Lex.VeilCheck

open Set

namespace Lex.PatternLots

open DrawRanges Finset

section Crossing

variable {ι : Type*} [Fintype ι] {m v δ : ι → ℝ}

noncomputable def moved (m v δ : ι → ℝ) (φ : ℝ → ℝ) (s : ℝ) : ℝ := ∑ i, m i * φ (v i + s * δ i)

open Classical in

noncomputable def gain (m v δ : ι → ℝ) (z : ℝ) : ℝ := ∑ i with 0 < δ i ∧ v i < z, m i * δ i

open Classical in

noncomputable def loss (m v δ : ι → ℝ) (z : ℝ) : ℝ := ∑ i with δ i < 0 ∧ v i ≤ z, m i * -δ i

def Better (m v δ : ι → ℝ) : Prop :=
  (∀ z, loss m v δ z ≤ gain m v δ z) ∧ ∃ z, loss m v δ z < gain m v δ z

open Classical in
theorem gain_sub_loss (z : ℝ) : gain m v δ z - loss m v δ z =
    ∑ i, m i * ((if 0 < δ i ∧ v i < z then δ i else 0) + if δ i < 0 ∧ v i ≤ z then δ i else 0) := by
  unfold gain loss
  rw [sum_filter, sum_filter, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

theorem cutoff_le (hm : ∀ i, 0 < m i) {s : ℝ} (hs : 0 ≤ s) (z : ℝ) :
    moved m v δ (fun x => min x z) s - moved m v δ (fun x => min x z) 0 ≤
      s * (gain m v δ z - loss m v δ z) := by
  classical
  rw [gain_sub_loss, mul_sum]
  unfold moved
  rw [← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  simp only [zero_mul, add_zero]
  rw [← mul_sub, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (hm i).le
  rcases lt_trichotomy (δ i) 0 with h | h | h
  · have h1 : s * δ i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs h.le
    by_cases hv : v i ≤ z
    · rw [ite_eq_right (fun k => absurd k.1 (not_lt.2 h.le)), ite_eq_left ⟨h, hv⟩, min_eq_left hv, zero_add]
      linarith [min_le_left (v i + s * δ i) z]
    · rw [ite_eq_right (fun k => absurd k.1 (not_lt.2 h.le)), ite_eq_right (fun k => hv k.2), add_zero, mul_zero,
        min_eq_right (not_le.1 hv).le]
      linarith [min_le_right (v i + s * δ i) z]
  · rw [h]; simp
  · have h1 : 0 ≤ s * δ i := mul_nonneg hs h.le
    by_cases hv : v i < z
    · rw [ite_eq_left ⟨h, hv⟩, ite_eq_right (fun k => absurd k.1 (not_lt.2 h.le)), add_zero, min_eq_left hv.le]
      linarith [min_le_left (v i + s * δ i) z]
    · rw [ite_eq_right (fun k => hv k.2), ite_eq_right (fun k => absurd k.1 (not_lt.2 h.le)), add_zero, mul_zero,
        min_eq_right (not_lt.1 hv)]
      linarith [min_le_right (v i + s * δ i) z]

def Small (v δ : ι → ℝ) (s z : ℝ) : Prop := ∀ i, v i ≠ z → s * |δ i| ≤ |v i - z|

theorem cutoff_eq {s z : ℝ} (hs : 0 ≤ s) (h : Small v δ s z) :
    moved m v δ (fun x => min x z) s - moved m v δ (fun x => min x z) 0 =
      s * (gain m v δ z - loss m v δ z) := by
  classical
  rw [gain_sub_loss, mul_sum]
  unfold moved
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [zero_mul, add_zero]
  rw [← mul_sub, mul_left_comm]
  congr 1
  have a1 := mul_le_mul_of_nonneg_left (le_abs_self (δ i)) hs
  have a2 := mul_le_mul_of_nonneg_left (neg_abs_le (δ i)) hs
  rcases lt_trichotomy (v i) z with hv | hv | hv
  · have hh := h i hv.ne
    rw [abs_of_neg (sub_neg.2 hv)] at hh
    rw [min_eq_left hv.le, min_eq_left (by linarith)]
    rcases lt_trichotomy (δ i) 0 with k | k | k
    · rw [ite_eq_right (fun q => absurd q.1 (not_lt.2 k.le)), ite_eq_left ⟨k, hv.le⟩]; ring
    · rw [k]; simp
    · rw [ite_eq_left ⟨k, hv⟩, ite_eq_right (fun q => absurd q.1 (not_lt.2 k.le))]; ring
  · rw [ite_eq_right (fun q => absurd q.2 (not_lt.2 hv.ge)), hv, min_self]
    rcases lt_or_ge (δ i) 0 with k | k
    · rw [ite_eq_left ⟨k, le_rfl⟩, min_eq_left (by nlinarith)]; ring
    · rw [ite_eq_right (fun q => absurd q.1 (not_lt.2 k)), min_eq_right (by nlinarith)]; ring
  · have hh := h i hv.ne'
    rw [abs_of_pos (sub_pos.2 hv)] at hh
    rw [ite_eq_right (fun q => absurd q.2 (not_lt.2 hv.le)), ite_eq_right (fun q => absurd q.2 (not_le.2 hv)),
      min_eq_right hv.le, min_eq_right (by linarith)]
    ring

theorem exists_small (v δ : ι → ℝ) (Z : Finset ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ s, 0 < s ∧ s ≤ r ∧ ∀ z ∈ Z, Small v δ s z := by
  have h1 : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ z ∈ Z, ∀ i, v i ≠ z → s * |δ i| ≤ |v i - z| := by
    refine (Filter.eventually_all_finset _).2 fun z _ => Filter.eventually_all.2 fun i => ?_
    by_cases hv : v i = z
    · exact Filter.Eventually.of_forall fun s h => absurd hv h
    · have hpos : 0 < |v i - z| := abs_pos.2 (sub_ne_zero.2 hv)
      have hc : Filter.Tendsto (fun s : ℝ => s * |δ i|) (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 * |δ i|)) :=
        ((continuous_id.mul continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds
      rw [zero_mul] at hc
      exact (hc.eventually (gt_mem_nhds hpos)).mono fun s hs _ => hs.le
  have h2 : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0), s ∈ Set.Ioc 0 r := Ioc_mem_nhdsGT hr
  obtain ⟨s, a, b⟩ := (h1.and h2).exists
  exact ⟨s, b.1, b.2, a⟩

theorem weakly_of_levels (hm : ∀ i, 0 < m i) {s : ℝ} (hs : 0 ≤ s) (hsm : ∀ j, Small v δ s (v j))
    (h : ∀ z, loss m v δ z ≤ gain m v δ z) {φ : ℝ → ℝ} (hφ : Chooser φ) : moved m v δ φ 0 ≤ moved m v δ φ s := by
  have key := (VeilCheck.weak_iff_levels (pa := m) (a := fun i => v i + s * δ i) (pb := m)
    (b := fun i => v i + 0 * δ i) (fun i => (hm i).le) (fun i => (hm i).le) rfl).2 fun j => ?_
  · exact key φ hφ
  · have e := cutoff_eq (m := m) hs (hsm j)
    have h1 : 0 ≤ s * (gain m v δ (v j) - loss m v δ (v j)) := mul_nonneg hs (sub_nonneg.2 (h _))
    have cv : ∀ (x : ι → ℝ), Application.shortfall (v j) m x = v j * ∑ i, m i - ∑ i, m i * min (x i) (v j) := by
      intro x
      unfold Application.shortfall
      rw [mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      rcases le_total (x i) (v j) with q | q
      · rw [min_eq_left q, max_eq_left (by linarith)]; ring
      · rw [min_eq_right q, max_eq_right (by linarith)]; ring
    show Application.shortfall (v j + 0 * δ j) m _ ≤ Application.shortfall (v j + 0 * δ j) m _
    rw [zero_mul, add_zero, cv, cv]
    unfold moved at e
    linarith

def MoveBeats (m v δ : ι → ℝ) (s : ℝ) : Prop :=
  (∀ φ, Chooser φ → moved m v δ φ 0 ≤ moved m v δ φ s) ∧ ∃ φ, Chooser φ ∧ moved m v δ φ 0 < moved m v δ φ s

theorem exists_move_iff (hm : ∀ i, 0 < m i) {r : ℝ} (hr : 0 < r) :
    (∃ s, 0 < s ∧ s ≤ r ∧ MoveBeats m v δ s) ↔ Better m v δ := by
  classical
  constructor
  · rintro ⟨s, hs, -, hw, φ, hφ, hlt⟩
    have h1 : ∀ z, loss m v δ z ≤ gain m v δ z := fun z => by
      have a := cutoff_le (v := v) (δ := δ) hm hs.le z
      have b := hw _ (chooser_min z)
      by_contra hn
      push Not at hn
      nlinarith
    refine ⟨h1, ?_⟩
    by_contra hn
    push Not at hn
    refine absurd hlt (not_lt.2 (Chooser.chooser_le_of_breakpoints univ m (fun i => v i + 0 * δ i)
      (fun i => v i + s * δ i) (fun z _ => ?_) φ hφ))
    have a := cutoff_le (v := v) (δ := δ) hm hs.le z
    have : s * (gain m v δ z - loss m v δ z) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs.le (sub_nonpos.2 (hn z))
    unfold moved at a
    linarith
  · rintro ⟨h, z, hz⟩
    obtain ⟨s, hs, hsr, hsm⟩ := exists_small v δ (insert z (univ.image v)) hr
    refine ⟨s, hs, hsr, fun φ hφ => weakly_of_levels hm hs.le
      (fun j => hsm _ (mem_insert_of_mem (mem_image_of_mem v (mem_univ j)))) h hφ, _, chooser_min z, ?_⟩
    have e := cutoff_eq (m := m) hs.le (hsm z (mem_insert_self _ _))
    have : 0 < s * (gain m v δ z - loss m v δ z) := mul_pos hs (sub_pos.2 hz)
    linarith

noncomputable def lotV (m b δ : ι → ℝ) (φ : ℝ → ℝ) (t : ℝ) : ℝ := ∑ i, m i * φ (b i + t * δ i)

variable {b : ι → ℝ}

theorem crossing_iff (hm : ∀ i, 0 < m i) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Permitted (lotV m b δ) t ↔
      (t < 1 → ¬ Better m (fun i => b i + t * δ i) δ) ∧ (0 < t → ¬ Better m (fun i => b i + t * δ i) (fun i => -δ i)) := by
  have up : ∀ (φ : ℝ → ℝ) (u : ℝ), lotV m b δ φ u = moved m (fun i => b i + t * δ i) δ φ (u - t) := fun φ u =>
    sum_congr rfl fun i _ => by simp only; congr 2; ring
  have dn : ∀ (φ : ℝ → ℝ) (u : ℝ), lotV m b δ φ u = moved m (fun i => b i + t * δ i) (fun i => -δ i) φ (t - u) :=
    fun φ u => sum_congr rfl fun i _ => by simp only; congr 2; ring
  constructor
  · rintro ⟨-, hno⟩
    refine ⟨fun h1 hB => ?_, fun h0 hB => ?_⟩
    · obtain ⟨s, hs, hsr, hw, φ, hφ, hlt⟩ := (exists_move_iff hm (sub_pos.2 h1)).2 hB
      refine hno (t + s) ⟨by linarith [ht.1], by linarith⟩ ⟨fun ψ hψ => ?_, φ, hφ, ?_⟩
      · rw [up ψ t, up ψ (t + s), sub_self, add_sub_cancel_left]; exact hw ψ hψ
      · rw [up φ t, up φ (t + s), sub_self, add_sub_cancel_left]; exact hlt
    · obtain ⟨s, hs, hsr, hw, φ, hφ, hlt⟩ := (exists_move_iff hm h0).2 hB
      refine hno (t - s) ⟨by linarith, by linarith [ht.2]⟩ ⟨fun ψ hψ => ?_, φ, hφ, ?_⟩
      · rw [dn ψ t, dn ψ (t - s), sub_self, sub_sub_cancel]; exact hw ψ hψ
      · rw [dn φ t, dn φ (t - s), sub_self, sub_sub_cancel]; exact hlt
  · rintro ⟨h1, h0⟩
    refine ⟨ht, fun u hu ⟨hw, φ, hφ, hlt⟩ => ?_⟩
    rcases lt_trichotomy u t with q | q | q
    · refine h0 (lt_of_le_of_lt hu.1 q) ((exists_move_iff hm (sub_pos.2 q)).1 ⟨t - u, sub_pos.2 q, le_rfl,
        fun ψ hψ => ?_, φ, hφ, ?_⟩)
      · have := hw ψ hψ; rwa [dn ψ t, dn ψ u, sub_self] at this
      · rwa [dn φ t, dn φ u, sub_self] at hlt
    · rw [q] at hlt; exact lt_irrefl _ hlt
    · refine h1 (lt_of_lt_of_le q hu.2) ((exists_move_iff hm (sub_pos.2 q)).1 ⟨u - t, sub_pos.2 q, le_rfl,
        fun ψ hψ => ?_, φ, hφ, ?_⟩)
      · have := hw ψ hψ; rwa [up ψ t, up ψ u, sub_self] at this
      · rwa [up φ t, up φ u, sub_self] at hlt

theorem crossing_iff_of_total (hm : ∀ i, 0 < m i) (htot : 0 < ∑ i, m i * δ i) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Permitted (lotV m b δ) t ↔ (t < 1 → ¬ Better m (fun i => b i + t * δ i) δ) := by
  rw [crossing_iff hm ht]
  refine and_iff_left fun h0 hB => ?_
  obtain ⟨s, hs, -, hw, -⟩ := (exists_move_iff hm h0).2 hB
  have := hw id chooser_id
  unfold moved at this
  simp only [id] at this
  rw [← sub_nonneg, ← sum_sub_distrib] at this
  have e : ∑ i, (m i * (b i + t * δ i + s * -δ i) - m i * (b i + t * δ i + 0 * -δ i)) = -(s * ∑ i, m i * δ i) := by
    rw [mul_sum, ← sum_neg_distrib]; exact sum_congr rfl fun i _ => by ring
  rw [e] at this
  linarith [mul_pos hs htot]

theorem crossing_iff_level (hm : ∀ i, 0 < m i) (htot : 0 < ∑ i, m i * δ i) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (h1 : t < 1) : Permitted (lotV m b δ) t ↔
      ∃ z, gain m (fun i => b i + t * δ i) δ z < loss m (fun i => b i + t * δ i) δ z := by
  classical
  rw [crossing_iff_of_total hm htot ht]
  constructor
  · intro h
    by_contra hn
    push Not at hn
    refine h h1 ⟨hn, ?_⟩

    obtain ⟨z, hz⟩ := (Finset.univ.image fun i => b i + t * δ i).exists_le
    refine ⟨z + 1, sub_pos.1 ?_⟩
    rw [gain_sub_loss]
    refine lt_of_lt_of_eq htot (sum_congr rfl fun i _ => ?_)
    have hi : b i + t * δ i ≤ z := hz _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    rcases lt_trichotomy (δ i) 0 with k | k | k
    · rw [ite_eq_right (fun q => absurd q.1 (not_lt.2 k.le)), ite_eq_left ⟨k, by linarith⟩, zero_add]
    · rw [k]; simp
    · rw [ite_eq_left ⟨k, by linarith⟩, ite_eq_right (fun q => absurd q.1 (not_lt.2 k.le)), add_zero]
  · rintro ⟨z, hz⟩ _ hB
    exact absurd (hB.1 z) (not_le.2 hz)

theorem lotV_concave (hm : ∀ i, 0 < m i) {φ : ℝ → ℝ} (hφ : Chooser φ) {x y z : ℝ} (h1 : x < y) (h2 : y < z)
    (h : lotV m b δ φ y ≤ lotV m b δ φ z) : lotV m b δ φ x ≤ lotV m b δ φ y := by
  have hc : ∀ i, (z - y) * φ (b i + x * δ i) + (y - x) * φ (b i + z * δ i) ≤ (z - x) * φ (b i + y * δ i) := by
    intro i
    have hpos : 0 < z - x := by linarith
    have k := hφ.2.2 (Set.mem_univ (b i + x * δ i)) (Set.mem_univ (b i + z * δ i))
      (div_nonneg (by linarith : 0 ≤ z - y) hpos.le) (div_nonneg (by linarith : 0 ≤ y - x) hpos.le)
      (by field_simp; ring)
    simp only [smul_eq_mul] at k
    have e : (z - y) / (z - x) * (b i + x * δ i) + (y - x) / (z - x) * (b i + z * δ i) = b i + y * δ i := by
      field_simp; ring
    rw [e] at k
    have := mul_le_mul_of_nonneg_left k hpos.le
    have e2 : (z - x) * ((z - y) / (z - x) * φ (b i + x * δ i) + (y - x) / (z - x) * φ (b i + z * δ i)) =
      (z - y) * φ (b i + x * δ i) + (y - x) * φ (b i + z * δ i) := by field_simp
    linarith
  have hs : (z - y) * lotV m b δ φ x + (y - x) * lotV m b δ φ z ≤ (z - x) * lotV m b δ φ y := by
    unfold lotV
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun i _ => by nlinarith [mul_le_mul_of_nonneg_left (hc i) (hm i).le]
  have h3 := mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ y - x)
  have : (z - y) * lotV m b δ φ x ≤ (z - y) * lotV m b δ φ y := by linarith
  exact le_of_mul_le_mul_left this (by linarith)

theorem left_between (hm : ∀ i, 0 < m i) {x y z : ℝ} (h1 : x ≤ y) (h2 : y ≤ z) (hx : Permitted (lotV m b δ) x)
    (hz : Permitted (lotV m b δ) z) : Permitted (lotV m b δ) y := by
  have rev : ∀ (φ : ℝ → ℝ) (t : ℝ), lotV m b δ φ t = lotV m (fun i => b i + δ i) (fun i => -δ i) φ (1 - t) :=
    fun φ t => sum_congr rfl fun i _ => by simp only; congr 2; ring
  refine ⟨⟨hx.1.1.trans h1, h2.trans hz.1.2⟩, fun u hu ⟨hw, φ, hφ, hlt⟩ => ?_⟩
  rcases lt_trichotomy u y with q | q | q
  · rcases h2.eq_or_lt with e | h2
    · exact hz.2 u hu (e ▸ ⟨hw, φ, hφ, hlt⟩)
    have k : ∀ ψ, Chooser ψ → lotV m b δ ψ z ≤ lotV m b δ ψ y := fun ψ hψ => by
      have := hw ψ hψ
      rw [rev ψ y, rev ψ u] at this
      rw [rev ψ z, rev ψ y]
      exact lotV_concave hm hψ (by linarith) (by linarith) this
    exact hz.2 u hu ⟨fun ψ hψ => (k ψ hψ).trans (hw ψ hψ), φ, hφ, lt_of_le_of_lt (k φ hφ) hlt⟩
  · rw [q] at hlt; exact lt_irrefl _ hlt
  · rcases h1.eq_or_lt with e | h1
    · exact hx.2 u hu (e ▸ ⟨hw, φ, hφ, hlt⟩)
    have k : ∀ ψ, Chooser ψ → lotV m b δ ψ x ≤ lotV m b δ ψ y := fun ψ hψ =>
      lotV_concave hm hψ h1 q (hw ψ hψ)
    exact hx.2 u hu ⟨fun ψ hψ => (k ψ hψ).trans (hw ψ hψ), φ, hφ, lt_of_le_of_lt (k φ hφ) hlt⟩

theorem left_mono (hm : ∀ i, 0 < m i) (htot : 0 < ∑ i, m i * δ i) {x y : ℝ} (h1 : x ≤ y) (h2 : y ≤ 1)
    (hx : Permitted (lotV m b δ) x) : Permitted (lotV m b δ) y :=
  left_between hm h1 h2 hx ((crossing_iff_of_total hm htot ⟨zero_le_one, le_rfl⟩).2 fun h => absurd h (lt_irrefl 1))

end Crossing

section OneMany

variable {κ : Type*} {S : Finset κ} {K : (ℝ → ℝ) → ℝ} {w A x : ℝ} {B y e : κ → ℝ}

noncomputable def patternV (S : Finset κ) (K : (ℝ → ℝ) → ℝ) (w A x : ℝ) (B y e : κ → ℝ) (φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  K φ + A * φ (w - t * x) + ∑ k ∈ S, B k * φ (w - (y k - t * e k))

noncomputable def crossAt (x : ℝ) (y e : κ → ℝ) (k : κ) : ℝ := y k / (x + e k)

theorem le_crossAt_iff (hx : 0 < x) (he : ∀ k ∈ S, 0 ≤ e k) {k : κ} (hk : k ∈ S) {t : ℝ} :
    t ≤ crossAt x y e k ↔ w - (y k - t * e k) ≤ w - t * x := by
  unfold crossAt
  rw [le_div_iff₀ (by linarith [he k hk])]
  constructor <;> intro h <;> linarith

theorem crossAt_le_iff (hx : 0 < x) (he : ∀ k ∈ S, 0 ≤ e k) {k : κ} (hk : k ∈ S) {t : ℝ} :
    crossAt x y e k ≤ t ↔ w - t * x ≤ w - (y k - t * e k) := by
  unfold crossAt
  rw [div_le_iff₀ (by linarith [he k hk])]
  constructor <;> intro h <;> linarith

theorem patternV_total (u t : ℝ) : patternV S K w A x B y e id u - patternV S K w A x B y e id t =
    (u - t) * (∑ k ∈ S, B k * e k - A * x) := by
  unfold patternV
  simp only [id]
  have : ∑ k ∈ S, B k * (w - (y k - u * e k)) - ∑ k ∈ S, B k * (w - (y k - t * e k)) =
      (u - t) * ∑ k ∈ S, B k * e k := by
    rw [← sum_sub_distrib, mul_sum]; exact sum_congr rfl fun k _ => by ring
  linarith

theorem weak_less (hx : 0 < x) (hB : ∀ k ∈ S, 0 < B k) (he : ∀ k ∈ S, 0 ≤ e k)
    (htot : ∑ k ∈ S, B k * e k ≤ A * x) {u t : ℝ} (hut : u ≤ t)
    (hu : ∀ k ∈ S, 0 < e k → w - u * x ≤ w - (y k - u * e k)) {φ : ℝ → ℝ} (hφ : Chooser φ) :
    patternV S K w A x B y e φ t ≤ patternV S K w A x B y e φ u := by
  have hd : 0 ≤ φ (w - u * x) - φ (w - t * x) := sub_nonneg.2 (hφ.1 (by nlinarith))
  have hk : ∀ k ∈ S, B k * φ (w - (y k - t * e k)) - B k * φ (w - (y k - u * e k)) ≤
      B k * e k / x * (φ (w - u * x) - φ (w - t * x)) := by
    intro k hk
    rcases (he k hk).eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · have := Chooser.gain_loss_weighted hφ (α := B k) (β := B k * e k / x) (x₁ := w - (y k - u * e k))
        (y₁ := w - (y k - t * e k)) (x₂ := w - u * x) (y₂ := w - t * x) (hB k hk).le
        (div_nonneg (mul_nonneg (hB k hk).le h0.le) hx.le) (by nlinarith) (by nlinarith) (hu k hk h0)
        (le_of_eq (by field_simp; ring))
      linarith
  have hs := sum_le_sum hk
  rw [sum_sub_distrib, ← sum_mul, ← sum_div] at hs
  have h2 : (∑ k ∈ S, B k * e k) / x * (φ (w - u * x) - φ (w - t * x)) ≤ A * (φ (w - u * x) - φ (w - t * x)) :=
    mul_le_mul_of_nonneg_right ((div_le_iff₀ hx).2 htot) hd
  unfold patternV
  linarith

theorem weak_more (hx : 0 < x) (hB : ∀ k ∈ S, 0 < B k) (he : ∀ k ∈ S, 0 ≤ e k)
    (htot : A * x ≤ ∑ k ∈ S, B k * e k) {u t : ℝ} (htu : t ≤ u)
    (hu : ∀ k ∈ S, 0 < e k → w - (y k - u * e k) ≤ w - u * x) {φ : ℝ → ℝ} (hφ : Chooser φ) :
    patternV S K w A x B y e φ t ≤ patternV S K w A x B y e φ u := by
  have hd : 0 ≤ φ (w - t * x) - φ (w - u * x) := sub_nonneg.2 (hφ.1 (by nlinarith))
  have hk : ∀ k ∈ S, B k * e k / x * (φ (w - t * x) - φ (w - u * x)) ≤
      B k * φ (w - (y k - u * e k)) - B k * φ (w - (y k - t * e k)) := by
    intro k hk
    rcases (he k hk).eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · have := Chooser.gain_loss_weighted hφ (β := B k) (α := B k * e k / x) (x₂ := w - (y k - u * e k))
        (y₂ := w - (y k - t * e k)) (x₁ := w - u * x) (y₁ := w - t * x)
        (div_nonneg (mul_nonneg (hB k hk).le h0.le) hx.le) (hB k hk).le (by nlinarith) (by nlinarith) (hu k hk h0)
        (le_of_eq (by field_simp; ring))
      linarith
  have hs := sum_le_sum hk
  rw [sum_sub_distrib, ← sum_mul, ← sum_div] at hs
  have h2 : A * (φ (w - t * x) - φ (w - u * x)) ≤ (∑ k ∈ S, B k * e k) / x * (φ (w - t * x) - φ (w - u * x)) :=
    mul_le_mul_of_nonneg_right ((le_div_iff₀ hx).2 htot) hd
  unfold patternV
  linarith

theorem cutoff_bearers (hA : 0 < A) (hx : 0 < x) (hB : ∀ k ∈ S, 0 < B k) (he : ∀ k ∈ S, 0 ≤ e k) {u t : ℝ}
    (hut : u < t) (hu : ∀ k ∈ S, 0 < e k → w - u * x ≤ w - (y k - u * e k)) :
    patternV S K w A x B y e (fun z => min z (w - u * x)) t - K (fun z => min z (w - u * x)) <
      patternV S K w A x B y e (fun z => min z (w - u * x)) u - K (fun z => min z (w - u * x)) := by
  unfold patternV
  have h1 : A * min (w - t * x) (w - u * x) < A * min (w - u * x) (w - u * x) := by
    rw [min_self, min_eq_left (by nlinarith)]
    exact mul_lt_mul_of_pos_left (by nlinarith) hA
  have h2 : ∑ k ∈ S, B k * min (w - (y k - t * e k)) (w - u * x) ≤
      ∑ k ∈ S, B k * min (w - (y k - u * e k)) (w - u * x) := by
    refine sum_le_sum fun k hk => mul_le_mul_of_nonneg_left ?_ (hB k hk).le
    rcases (he k hk).eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · rw [min_eq_right (hu k hk h0)]; exact min_le_right _ _
  linarith

theorem cutoff_pattern (hA : 0 ≤ A) (hB : ∀ k ∈ S, 0 < B k) (he : ∀ k ∈ S, 0 ≤ e k) {k₀ : κ}
    (hk₀ : k₀ ∈ S) (he₀ : 0 < e k₀) {u t : ℝ} (hut : u < t) (ht : w - (y k₀ - t * e k₀) ≤ w - t * x) :
    patternV S K w A x B y e (fun z => min z (w - (y k₀ - t * e k₀))) u <
      patternV S K w A x B y e (fun z => min z (w - (y k₀ - t * e k₀))) t := by
  set c := w - (y k₀ - t * e k₀) with hc
  unfold patternV
  have h1 : A * min (w - u * x) c ≤ A * min (w - t * x) c := by
    rw [min_eq_right ht]; exact mul_le_mul_of_nonneg_left (min_le_right _ _) hA
  have h2 : ∑ k ∈ S, B k * min (w - (y k - u * e k)) c < ∑ k ∈ S, B k * min (w - (y k - t * e k)) c := by
    refine sum_lt_sum (fun k hk => mul_le_mul_of_nonneg_left (min_le_min_right _ ?_) (hB k hk).le) ⟨k₀, hk₀, ?_⟩
    · nlinarith [mul_le_mul_of_nonneg_right hut.le (he k hk)]
    · refine mul_lt_mul_of_pos_left ?_ (hB k₀ hk₀)
      rw [← hc, min_self, min_eq_left (by rw [hc]; nlinarith)]
      rw [hc]; nlinarith
  linarith

theorem patternLots_iff (hA : 0 < A) (hx : 0 < x) (hB : ∀ k ∈ S, 0 < B k) (hy : ∀ k ∈ S, 0 ≤ y k)
    (he : ∀ k ∈ S, 0 ≤ e k) (htot : ∑ k ∈ S, B k * e k < A * x) {k₀ : κ} (hk₀ : k₀ ∈ S) (he₀ : 0 < e k₀)
    (hmax : ∀ k ∈ S, 0 < e k → crossAt x y e k ≤ crossAt x y e k₀) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Permitted (patternV S K w A x B y e) t ↔ t ≤ crossAt x y e k₀ := by
  constructor
  · rintro ⟨-, hno⟩
    by_contra hlt
    push Not at hlt
    have h0 : 0 ≤ crossAt x y e k₀ := div_nonneg (hy k₀ hk₀) (by linarith)
    refine hno _ ⟨h0, hlt.le.trans ht.2⟩ ⟨fun φ hφ => weak_less hx hB he htot.le hlt.le
      (fun k hk hek => (crossAt_le_iff hx he hk).1 (hmax k hk hek)) hφ, id, chooser_id, ?_⟩
    have := patternV_total (S := S) (K := K) (w := w) (A := A) (x := x) (B := B) (y := y) (e := e)
      (crossAt x y e k₀) t
    nlinarith
  · intro hle
    refine ⟨ht, fun u hu ⟨hw, φ, hφ, hlt⟩ => ?_⟩
    rcases lt_trichotomy u t with q | q | q
    · exact absurd (hw _ (chooser_min _)) (not_le.2 (cutoff_pattern hA.le hB he hk₀ he₀ q
        ((le_crossAt_iff hx he hk₀).1 hle)))
    · rw [q] at hlt; exact lt_irrefl _ hlt
    · have h1 := hw id chooser_id
      have := patternV_total (S := S) (K := K) (w := w) (A := A) (x := x) (B := B) (y := y) (e := e) u t
      nlinarith

theorem patternLots_eq_iff (hA : 0 < A) (hx : 0 < x) (hB : ∀ k ∈ S, 0 < B k) (hy : ∀ k ∈ S, 0 ≤ y k)
    (he : ∀ k ∈ S, 0 ≤ e k) (htot : ∑ k ∈ S, B k * e k = A * x) {k₀ k₁ : κ} (hk₀ : k₀ ∈ S) (he₀ : 0 < e k₀)
    (hmax : ∀ k ∈ S, 0 < e k → crossAt x y e k ≤ crossAt x y e k₀) (hk₁ : k₁ ∈ S) (he₁ : 0 < e k₁)
    (hmin : ∀ k ∈ S, 0 < e k → crossAt x y e k₁ ≤ crossAt x y e k) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Permitted (patternV S K w A x B y e) t ↔ (crossAt x y e k₁ ≤ t ∨ t = 1) ∧ t ≤ crossAt x y e k₀ := by
  have h0 : 0 ≤ crossAt x y e k₀ := div_nonneg (hy k₀ hk₀) (by linarith)
  constructor
  · rintro ⟨-, hno⟩
    constructor
    · by_contra hn
      push Not at hn
      obtain ⟨hlt, ht1⟩ := hn
      have ht1' : t < 1 := lt_of_le_of_ne ht.2 ht1

      set u := min (crossAt x y e k₁) 1 with hu
      have htu : t < u := lt_min hlt ht1'
      have hall : ∀ k ∈ S, 0 < e k → w - (y k - u * e k) ≤ w - u * x := fun k hk hek =>
        (le_crossAt_iff hx he hk).1 ((min_le_left _ _).trans (hmin k hk hek))
      refine hno u ⟨ht.1.trans htu.le, min_le_right _ _⟩ ⟨fun φ hφ => weak_more hx hB he htot.ge htu.le hall hφ,
        _, chooser_min _, cutoff_pattern hA.le hB he hk₁ he₁ htu (hall k₁ hk₁ he₁)⟩
    · by_contra hlt
      push Not at hlt
      have hall : ∀ k ∈ S, 0 < e k → w - crossAt x y e k₀ * x ≤ w - (y k - crossAt x y e k₀ * e k) :=
        fun k hk hek => (crossAt_le_iff hx he hk).1 (hmax k hk hek)
      refine hno _ ⟨h0, hlt.le.trans ht.2⟩ ⟨fun φ hφ => weak_less hx hB he htot.le hlt.le hall hφ,
        fun z => min z (w - crossAt x y e k₀ * x), chooser_min _, ?_⟩
      have := cutoff_bearers (K := K) hA hx hB he hlt hall
      linarith
  · rintro ⟨hlo, hle⟩
    refine ⟨ht, fun u hu ⟨hw, φ, hφ, hlt⟩ => ?_⟩
    rcases lt_trichotomy u t with q | q | q
    · exact absurd (hw _ (chooser_min _)) (not_le.2 (cutoff_pattern hA.le hB he hk₀ he₀ q
        ((le_crossAt_iff hx he hk₀).1 hle)))
    · rw [q] at hlt; exact lt_irrefl _ hlt
    · rcases hlo with hlo | h1
      ·
        have hw' := hw _ (chooser_min (w - t * x))
        have b1 := (crossAt_le_iff (w := w) hx he hk₁).1 hlo
        have k1 : ∀ k ∈ S, B k * min (w - (y k - u * e k)) (w - t * x) - B k * min (w - (y k - t * e k)) (w - t * x)
            ≤ (u - t) * (B k * e k) := by
          intro k hk
          have hs : 0 ≤ (u - t) * e k := mul_nonneg (by linarith) (he k hk)
          have : min (w - (y k - u * e k)) (w - t * x) ≤ min (w - (y k - t * e k)) (w - t * x) + (u - t) * e k := by
            rw [← min_add_add_right]
            exact min_le_min (by linarith) (by linarith)
          nlinarith [mul_le_mul_of_nonneg_left this (hB k hk).le]
        have k2 : B k₁ * min (w - (y k₁ - u * e k₁)) (w - t * x) - B k₁ * min (w - (y k₁ - t * e k₁)) (w - t * x)
            < (u - t) * (B k₁ * e k₁) := by
          rw [min_eq_right b1]
          have := mul_le_mul_of_nonneg_left (min_le_right (w - (y k₁ - u * e k₁)) (w - t * x)) (hB k₁ hk₁).le
          have := mul_pos (sub_pos.2 q) (mul_pos (hB k₁ hk₁) he₁)
          linarith
        have k3 := sum_lt_sum k1 ⟨k₁, hk₁, k2⟩
        rw [sum_sub_distrib, ← mul_sum, htot] at k3
        unfold patternV at hw'
        simp only at hw'
        rw [min_self, min_eq_left (by nlinarith : w - u * x ≤ w - t * x)] at hw'
        linarith
      · rw [h1] at q; exact absurd hu.2 (not_le.2 q)

end OneMany

section Search

variable {κ : Type*} {S : Finset κ} {K : (ℝ → ℝ) → ℝ} {w p c H : ℝ} {q d : κ → ℝ}

noncomputable abbrev searchV (S : Finset κ) (K : (ℝ → ℝ) → ℝ) (w p c H : ℝ) (q d : κ → ℝ) : (ℝ → ℝ) → ℝ → ℝ :=
  patternV S K w (1 - p) c (fun k => p * q k) (fun _ => H) (fun k => d k * H)

def meanStop (S : Finset κ) (q d : κ → ℝ) : ℝ := ∑ k ∈ S, q k * d k

theorem search_total : ∑ k ∈ S, p * q k * (d k * H) = p * meanStop S q d * H := by
  unfold meanStop
  rw [mul_sum, sum_mul]; exact sum_congr rfl fun k _ => by ring

theorem searchLots_iff (hp0 : 0 < p) (hp1 : p < 1) (hc : 0 < c) (hH : 0 < H) (hq : ∀ k ∈ S, 0 < q k)
    (hd : ∀ k ∈ S, 0 ≤ d k) (htot : p * meanStop S q d * H < (1 - p) * c) {k₀ : κ} (hk₀ : k₀ ∈ S) (hd₀ : 0 < d k₀)
    (hmin : ∀ k ∈ S, 0 < d k → d k₀ ≤ d k) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Permitted (searchV S K w p c H q d) t ↔ t ≤ H / (c + d k₀ * H) := by
  refine patternLots_iff (by linarith) hc (fun k hk => mul_pos hp0 (hq k hk)) (fun _ _ => hH.le)
    (fun k hk => mul_nonneg (hd k hk) hH.le) (by rw [search_total]; exact htot) hk₀ (mul_pos hd₀ hH)
    (fun k hk hek => ?_) ht
  have hdk : 0 < d k := by
    rcases (hd k hk).eq_or_lt with h | h
    · rw [← h, zero_mul] at hek; exact absurd hek (lt_irrefl 0)
    · exact h
  exact div_le_div_of_nonneg_left hH.le (by linarith [mul_pos hd₀ hH])
    (by linarith [mul_le_mul_of_nonneg_right (hmin k hk hdk) hH.le])

theorem certain_rejected_iff (hp0 : 0 < p) (hp1 : p < 1) (hc : 0 < c) (hH : 0 < H) (hq : ∀ k ∈ S, 0 < q k)
    (hd : ∀ k ∈ S, 0 ≤ d k) (htot : p * meanStop S q d * H < (1 - p) * c) {k₀ : κ} (hk₀ : k₀ ∈ S) (hd₀ : 0 < d k₀)
    (hmin : ∀ k ∈ S, 0 < d k → d k₀ ≤ d k) :
    ¬ Permitted (searchV S K w p c H q d) 1 ↔ (1 - d k₀) * H < c := by
  rw [searchLots_iff hp0 hp1 hc hH hq hd htot hk₀ hd₀ hmin ⟨zero_le_one, le_rfl⟩,
    one_le_div (by linarith [mul_pos hd₀ hH]), not_le]
  constructor <;> intro h <;> linarith

theorem second_region (hp0 : 0 < p) (hc : 0 < c) (hH : 0 < H) (hq : ∀ k ∈ S, 0 < q k)
    (hd : ∀ k ∈ S, 0 ≤ d k) (htot : (1 - p) * c ≤ p * meanStop S q d * H) {d₁ : ℝ} (hd₁ : 0 ≤ d₁)
    (hmax : ∀ k ∈ S, d k ≤ d₁) {φ : ℝ → ℝ} (hφ : Chooser φ) :
    searchV S K w p c H q d φ 0 ≤ searchV S K w p c H q d φ (H / (c + d₁ * H)) := by
  have hpos : 0 < c + d₁ * H := by linarith [mul_nonneg hd₁ hH.le]
  have h0 : 0 ≤ H / (c + d₁ * H) := div_nonneg hH.le hpos.le
  refine weak_more hc (fun k hk => mul_pos hp0 (hq k hk)) (fun k hk => mul_nonneg (hd k hk) hH.le)
    (by rw [search_total]; exact htot) h0 (fun k hk _ => ?_) hφ
  have e : H / (c + d₁ * H) * (c + d₁ * H) = H := div_mul_cancel₀ _ hpos.ne'
  have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hmax k hk) hH.le) h0
  linarith

theorem mean_too_high {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (Permitted (searchV univ (fun _ => 0) w (1 / 4) 6 10 (fun _ : Bool => 1 / 2) fun k => if k then 1 else 0) t ↔
      t ≤ 5 / 8) ∧ (5 : ℝ) / 8 < 10 / (6 + 1 / 2 * 10) := by
  refine ⟨?_, by norm_num⟩
  rw [searchLots_iff (k₀ := true) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun _ _ => by norm_num)
    (fun k _ => by cases k <;> simp) (by simp [meanStop]; norm_num) (Finset.mem_univ _) (by simp)
    (fun k _ h => by cases k <;> simp_all) ht]
  norm_num

theorem mean_too_low {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Permitted (searchV univ (fun _ => 0) w (1 / 4) 6 10 (fun _ : Bool => 1 / 2) fun k => if k then 1 / 5 else 4 / 5)
      t := by
  rw [searchLots_iff (k₀ := true) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun _ _ => by norm_num)
    (fun k _ => by cases k <;> norm_num) (by simp [meanStop]; norm_num) (Finset.mem_univ _) (by norm_num)
    (fun k _ h => by cases k <;> norm_num) ht]
  norm_num
  linarith [ht.2]

end Search

section Two

variable {κ : Type*} {S : Finset κ} {w c H Ag Ao Bg Bo : ℝ} {q d : κ → ℝ}

noncomputable def twoV (S : Finset κ) (w c H Ag Ao Bg Bo : ℝ) (q d : κ → ℝ) (φ : ℝ → ℝ) (s t : ℝ) : ℝ :=
  (Ag * φ (w - s * c) + ∑ k ∈ S, Bg * q k * φ (w - (H - s * (d k * H)))) +
    (Ao * φ (w - t * c) + ∑ k ∈ S, Bo * q k * φ (w - (H - t * (d k * H))))

def Left₂ (V : (ℝ → ℝ) → ℝ → ℝ → ℝ) (s t : ℝ) : Prop :=
  ∀ s' ∈ Set.Icc (0 : ℝ) 1, ∀ t' ∈ Set.Icc (0 : ℝ) 1,
    ¬ ((∀ φ, Chooser φ → V φ s t ≤ V φ s' t') ∧ ∃ φ, Chooser φ ∧ V φ s t < V φ s' t')

theorem twoV_total (s t s' t' : ℝ) : twoV S w c H Ag Ao Bg Bo q d id s' t' - twoV S w c H Ag Ao Bg Bo q d id s t =
    (s' - s) * (Bg * meanStop S q d * H - Ag * c) + (t' - t) * (Bo * meanStop S q d * H - Ao * c) := by
  have key : ∀ (B u v : ℝ), ∑ k ∈ S, B * q k * (w - (H - u * (d k * H))) - ∑ k ∈ S, B * q k * (w - (H - v * (d k * H))) =
      (u - v) * (B * meanStop S q d * H) := by
    intro B u v
    unfold meanStop
    rw [← sum_sub_distrib, mul_sum, sum_mul, mul_sum]; exact sum_congr rfl fun k _ => by ring
  unfold twoV
  simp only [id]
  linarith [key Bg s' s, key Bo t' t]

theorem others_more_rejected (hc : 0 < c) (hH : 0 < H) (hAg : 0 ≤ Ag) (hAo : 0 ≤ Ao) (hBg : 0 < Bg) (hBo : 0 < Bo)
    (hq : ∀ k ∈ S, 0 < q k) (hd : ∀ k ∈ S, 0 ≤ d k) (hlik : Ag * Bo < Ao * Bg) {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ 1)
    (hst : s < t) : ¬ Left₂ (twoV S w c H Ag Ao Bg Bo q d) s t := by
  intro hL
  have hN : 0 < Bg + Bo := by linarith
  set r := (Bg * s + Bo * t) / (Bg + Bo) with hr
  have e1 : r - s = Bo * (t - s) / (Bg + Bo) := by rw [hr]; field_simp; ring
  have e2 : t - r = Bg * (t - s) / (Bg + Bo) := by rw [hr]; field_simp; ring
  have h1 : 0 < r - s := by rw [e1]; exact div_pos (mul_pos hBo (by linarith)) hN
  have h2 : 0 < t - r := by rw [e2]; exact div_pos (mul_pos hBg (by linarith)) hN
  have hm : Bg * (r - s) = Bo * (t - r) := by rw [e1, e2]; ring
  have hi : Ag * (r - s) < Ao * (t - r) := by
    rw [e1, e2, mul_div_assoc', mul_div_assoc', div_lt_div_iff_of_pos_right hN]
    nlinarith [mul_pos (sub_pos.2 hlik) (sub_pos.2 hst)]
  refine hL r ⟨by linarith, by linarith⟩ r ⟨by linarith, by linarith⟩ ⟨fun φ hφ => ?_, id, chooser_id, ?_⟩
  · have a := Chooser.gain_loss_weighted hφ (α := Ag) (β := Ao) (x₁ := w - r * c) (y₁ := w - s * c)
      (x₂ := w - r * c) (y₂ := w - t * c) hAg hAo (by nlinarith) (by nlinarith) le_rfl
      (by nlinarith [mul_lt_mul_of_pos_right hi hc])
    have b : ∀ k ∈ S, Bo * q k * φ (w - (H - t * (d k * H))) - Bo * q k * φ (w - (H - r * (d k * H))) ≤
        Bg * q k * φ (w - (H - r * (d k * H))) - Bg * q k * φ (w - (H - s * (d k * H))) := by
      intro k hk
      have hdH : 0 ≤ d k * H := mul_nonneg (hd k hk) hH.le
      have := Chooser.gain_loss_weighted hφ (α := Bo * q k) (β := Bg * q k) (x₁ := w - (H - r * (d k * H)))
        (y₁ := w - (H - t * (d k * H))) (x₂ := w - (H - r * (d k * H))) (y₂ := w - (H - s * (d k * H)))
        (mul_nonneg hBo.le (hq k hk).le) (mul_nonneg hBg.le (hq k hk).le) (by nlinarith) (by nlinarith) le_rfl
        (le_of_eq (by linear_combination (-(q k * (d k * H))) * hm))
      linarith
    have b' := sum_le_sum b
    rw [sum_sub_distrib, sum_sub_distrib] at b'
    unfold twoV
    linarith
  · have := twoV_total (S := S) (w := w) (c := c) (H := H) (Ag := Ag) (Ao := Ao) (Bg := Bg) (Bo := Bo) (q := q)
      (d := d) s t r r
    have k : (r - s) * (Bg * meanStop S q d * H - Ag * c) + (r - t) * (Bo * meanStop S q d * H - Ao * c) =
        c * (Ao * (t - r) - Ag * (r - s)) := by
      linear_combination (meanStop S q d * H) * hm
    rw [k] at this
    have := mul_pos hc (sub_pos.2 hi)
    linarith

theorem others_fewer_left (hc : 0 < c) (hH : 0 < H) (hAg : 0 ≤ Ag) (hAo : 0 ≤ Ao) (hBg : 0 < Bg) (hBo : 0 < Bo)
    (hq : ∀ k ∈ S, 0 < q k) (hd : ∀ k ∈ S, 0 ≤ d k) (hlik : Ag * Bo < Ao * Bg)
    (hg : Bg * meanStop S q d * H < Ag * c) {k₀ : κ} (hk₀ : k₀ ∈ S) (hd₀ : 0 < d k₀)
    (hmin : ∀ k ∈ S, 0 < d k → d k₀ ≤ d k) {d₁ : ℝ} (hmax : ∀ k ∈ S, d k ≤ d₁)
    {s t : ℝ} (ht : 0 ≤ t) (hts : t ≤ s) (hs : s ≤ H / (c + d₁ * H)) :
    Left₂ (twoV S w c H Ag Ao Bg Bo q d) s t := by
  have hd1 : 0 < d₁ := lt_of_lt_of_le hd₀ (hmax k₀ hk₀)
  have hM : 0 < meanStop S q d := lt_of_lt_of_le (mul_pos (hq k₀ hk₀) hd₀)
    (single_le_sum (f := fun k => q k * d k) (fun k hk => mul_nonneg (hq k hk).le (hd k hk)) hk₀)
  have hsd : s * c + s * (d₁ * H) ≤ H := by
    have := (le_div_iff₀ (by linarith [mul_pos hd1 hH])).1 hs; linarith
  have hlow : ∀ k ∈ S, w - (H - s * (d k * H)) ≤ w - s * c := fun k hk => by
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hmax k hk) hH.le) (ht.trans hts)
    linarith
  rintro s' hs' t' ht' ⟨hw, φ, hφ, hlt⟩
  have T := hw id chooser_id
  have e := twoV_total (S := S) (w := w) (c := c) (H := H) (Ag := Ag) (Ao := Ao) (Bg := Bg) (Bo := Bo) (q := q)
    (d := d) s t s' t'

  have h1 := hw _ (chooser_min (w - s * c))
  have cl : ∀ (B u v : ℝ), 0 < B → v ≤ s → ∑ k ∈ S, B * q k * min (w - (H - u * (d k * H))) (w - s * c) -
      ∑ k ∈ S, B * q k * min (w - (H - v * (d k * H))) (w - s * c) ≤ (u - v) * (B * meanStop S q d * H) := by
    intro B u v hB hv
    unfold meanStop
    rw [← sum_sub_distrib, mul_sum, sum_mul, mul_sum]
    refine sum_le_sum fun k hk => ?_
    have a1 : w - (H - v * (d k * H)) ≤ w - s * c := by
      have := mul_le_mul_of_nonneg_right hv (mul_nonneg (hd k hk) hH.le)
      linarith [hlow k hk]
    rw [min_eq_left a1]
    have := mul_le_mul_of_nonneg_left (min_le_left (w - (H - u * (d k * H))) (w - s * c))
      (mul_nonneg hB.le (hq k hk).le)
    nlinarith
  have I1 : 0 ≤ (s' - s) * (Bg * meanStop S q d * H) + (t' - t) * (Bo * meanStop S q d * H) := by
    have c1 := cl Bg s' s hBg le_rfl
    have c2 := cl Bo t' t hBo hts
    unfold twoV at h1
    simp only at h1
    rw [min_self, min_eq_right (by nlinarith : w - s * c ≤ w - t * c)] at h1
    have a1 := mul_le_mul_of_nonneg_left (min_le_right (w - s' * c) (w - s * c)) hAg
    have a2 := mul_le_mul_of_nonneg_left (min_le_right (w - t' * c) (w - s * c)) hAo
    linarith
  have I2 : 0 ≤ (s' - s) * Bg + (t' - t) * Bo := by
    have hp : 0 < meanStop S q d * H := mul_pos hM hH
    by_contra hn
    push Not at hn
    nlinarith [mul_neg_of_neg_of_pos hn hp]
  have I3 : 0 ≤ (s' - s) * (Bg * meanStop S q d * H - Ag * c) + (t' - t) * (Bo * meanStop S q d * H - Ao * c) := by
    linarith

  have I4 : t' ≤ t := by
    by_contra hn
    push Not at hn
    have k1 : 0 ≤ ((s' - s) * Bg + (t' - t) * Bo) * (Ag * c - Bg * meanStop S q d * H) := mul_nonneg I2 (by linarith)
    have k2 : 0 < (t' - t) * (c * (Ao * Bg - Ag * Bo)) := mul_pos (by linarith) (mul_pos hc (by linarith))
    have k3 := mul_nonneg I3 hBg.le
    nlinarith
  rcases I4.eq_or_lt with h | h
  ·
    rw [h, sub_self, zero_mul, add_zero] at I2 I3
    have : s' = s := by
      have a1 : 0 ≤ s' - s := by by_contra hn; push Not at hn; nlinarith
      nlinarith
    rw [h, this] at hlt
    exact lt_irrefl _ hlt
  ·
    have hz := hw _ (chooser_min (w - (H - t * (d k₀ * H))))
    set z := w - (H - t * (d k₀ * H)) with hzdef
    have m1 : t * (d k₀ * H) ≤ s * (d₁ * H) :=
      mul_le_mul hts (mul_le_mul_of_nonneg_right (hmax k₀ hk₀) hH.le) (mul_pos hd₀ hH).le (ht.trans hts)
    have b1 : z ≤ w - s * c := by rw [hzdef]; linarith
    have b2 : z ≤ w - t * c := b1.trans (by nlinarith)
    have b3 : ∀ u, t ≤ u → ∀ k ∈ S, 0 < d k → z ≤ w - (H - u * (d k * H)) := fun u hu k hk hdk => by
      have := mul_le_mul hu (mul_le_mul_of_nonneg_right (hmin k hk hdk) hH.le) (mul_pos hd₀ hH).le (ht.trans hu)
      rw [hzdef]; linarith
    have b4 : ∀ (B u : ℝ), 0 < B → t ≤ u → ∀ v, ∀ k ∈ S, B * q k * min (w - (H - v * (d k * H))) z ≤
        B * q k * min (w - (H - u * (d k * H))) z := by
      intro B u hB hu v k hk
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hB.le (hq k hk).le)
      rcases (hd k hk).eq_or_lt with h0 | h0
      · rw [← h0]; simp
      · rw [min_eq_right (b3 u hu k hk h0)]; exact min_le_right _ _
    have c1 := sum_le_sum (b4 Bg s hBg hts s')
    have c2 : ∑ k ∈ S, Bo * q k * min (w - (H - t' * (d k * H))) z < ∑ k ∈ S, Bo * q k * min (w - (H - t * (d k * H))) z := by
      refine sum_lt_sum (b4 Bo t hBo le_rfl t') ⟨k₀, hk₀, mul_lt_mul_of_pos_left ?_ (mul_pos hBo (hq k₀ hk₀))⟩
      have := mul_lt_mul_of_pos_right h (mul_pos hd₀ hH)
      rw [← hzdef, min_self]
      exact lt_of_le_of_lt (min_le_left _ _) (by rw [hzdef]; linarith)
    unfold twoV at hz
    simp only at hz
    rw [min_eq_right b1, min_eq_right b2] at hz
    have a1 := mul_le_mul_of_nonneg_left (min_le_right (w - s' * c) z) hAg
    have a2 := mul_le_mul_of_nonneg_left (min_le_right (w - t' * c) z) hAo
    linarith

theorem same_lot_iff (hc : 0 < c) (hH : 0 < H) (hAg : 0 < Ag) (hAo : 0 < Ao) (hBg : 0 < Bg) (hBo : 0 < Bo)
    (hq : ∀ k ∈ S, 0 < q k) (hd : ∀ k ∈ S, 0 ≤ d k) (hg : Bg * meanStop S q d * H < Ag * c)
    (ho : Bo * meanStop S q d * H < Ao * c) {k₀ : κ} (hk₀ : k₀ ∈ S) (hd₀ : 0 < d k₀)
    (hmin : ∀ k ∈ S, 0 < d k → d k₀ ≤ d k) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    Left₂ (twoV S w c H Ag Ao Bg Bo q d) s s ↔ s ≤ H / (c + d k₀ * H) := by
  have hpos : 0 < c + d k₀ * H := by linarith [mul_pos hd₀ hH]
  constructor
  · intro hL
    by_contra hlt
    push Not at hlt
    set u := H / (c + d k₀ * H) with hu
    have hu0 : 0 ≤ u := div_nonneg hH.le hpos.le
    have eu : u * (c + d k₀ * H) = H := div_mul_cancel₀ _ hpos.ne'
    have hall : ∀ k ∈ S, 0 < d k * H → w - u * c ≤ w - (H - u * (d k * H)) := by
      intro k hk hek
      have hdk : 0 < d k := by
        rcases (hd k hk).eq_or_lt with h | h
        · rw [← h, zero_mul] at hek; exact absurd hek (lt_irrefl 0)
        · exact h
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hmin k hk hdk) hH.le) hu0
      linarith
    have one : ∀ (A B : ℝ), 0 < A → 0 < B → B * meanStop S q d * H < A * c → ∀ φ, Chooser φ →
        A * φ (w - s * c) + ∑ k ∈ S, B * q k * φ (w - (H - s * (d k * H))) ≤
          A * φ (w - u * c) + ∑ k ∈ S, B * q k * φ (w - (H - u * (d k * H))) := by
      intro A B hA hB hT φ hφ
      have := weak_less (S := S) (K := fun _ => 0) (w := w) (A := A) (x := c) (B := fun k => B * q k)
        (y := fun _ => H) (e := fun k => d k * H) hc (fun k hk => mul_pos hB (hq k hk))
        (fun k hk => mul_nonneg (hd k hk) hH.le) (by rw [search_total]; exact hT.le) hlt.le hall hφ
      unfold patternV at this
      linarith
    refine hL u ⟨hu0, hlt.le.trans hs.2⟩ u ⟨hu0, hlt.le.trans hs.2⟩ ⟨fun φ hφ => ?_, id, chooser_id, ?_⟩
    · exact add_le_add (one Ag Bg hAg hBg hg φ hφ) (one Ao Bo hAo hBo ho φ hφ)
    · have := twoV_total (S := S) (w := w) (c := c) (H := H) (Ag := Ag) (Ao := Ao) (Bg := Bg) (Bo := Bo) (q := q)
        (d := d) s s u u
      nlinarith [mul_pos (sub_pos.2 hlt) (sub_pos.2 hg), mul_pos (sub_pos.2 hlt) (sub_pos.2 ho)]
  · intro hle
    have hsd : s * c + s * (d k₀ * H) ≤ H := by have := (le_div_iff₀ hpos).1 hle; linarith
    rintro s' hs' t' ht' ⟨hw, φ, hφ, hlt⟩
    set z := w - (H - s * (d k₀ * H)) with hzdef
    have hz := hw _ (chooser_min z)
    have b1 : z ≤ w - s * c := by rw [hzdef]; linarith
    have b4 : ∀ (B : ℝ), 0 < B → ∀ v, ∀ k ∈ S, B * q k * min (w - (H - v * (d k * H))) z ≤
        B * q k * min (w - (H - s * (d k * H))) z := by
      intro B hB v k hk
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hB.le (hq k hk).le)
      rcases (hd k hk).eq_or_lt with h0 | h0
      · rw [← h0]; simp
      · have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hmin k hk h0) hH.le) hs.1
        rw [min_eq_right (show z ≤ w - (H - s * (d k * H)) by rw [hzdef]; linarith)]; exact min_le_right _ _
    have b5 : ∀ (B : ℝ), 0 < B → ∀ v, v < s → ∑ k ∈ S, B * q k * min (w - (H - v * (d k * H))) z <
        ∑ k ∈ S, B * q k * min (w - (H - s * (d k * H))) z := by
      intro B hB v hv
      refine sum_lt_sum (b4 B hB v) ⟨k₀, hk₀, mul_lt_mul_of_pos_left ?_ (mul_pos hB (hq k₀ hk₀))⟩
      have := mul_lt_mul_of_pos_right hv (mul_pos hd₀ hH)
      rw [← hzdef, min_self]
      exact lt_of_le_of_lt (min_le_left _ _) (by rw [hzdef]; linarith)
    unfold twoV at hz
    simp only at hz
    rw [min_eq_right b1] at hz
    have a1 := mul_le_mul_of_nonneg_left (min_le_right (w - s' * c) z) hAg.le
    have a2 := mul_le_mul_of_nonneg_left (min_le_right (w - t' * c) z) hAo.le
    have g1 := sum_le_sum (b4 Bg hBg s')
    have g2 := sum_le_sum (b4 Bo hBo t')
    have h1 : s ≤ s' := by by_contra hn; push Not at hn; linarith [b5 Bg hBg s' hn]
    have h2 : s ≤ t' := by by_contra hn; push Not at hn; linarith [b5 Bo hBo t' hn]
    have T := hw id chooser_id
    have e := twoV_total (S := S) (w := w) (c := c) (H := H) (Ag := Ag) (Ao := Ao) (Bg := Bg) (Bo := Bo) (q := q)
      (d := d) s s s' t'
    have e1 : s' = s := by
      by_contra hn
      have := mul_pos (sub_pos.2 (lt_of_le_of_ne h1 (Ne.symm hn))) (sub_pos.2 hg)
      nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_pos.2 ho).le]
    have e2 : t' = s := by
      by_contra hn
      have := mul_pos (sub_pos.2 (lt_of_le_of_ne h2 (Ne.symm hn))) (sub_pos.2 ho)
      nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_pos.2 hg).le]
    rw [e1, e2] at hlt
    exact lt_irrefl _ hlt

end Two

section Bar

variable {κ : Type*} {S : Finset κ} {K : (ℝ → ℝ) → ℝ} {w A x : ℝ} {B y : κ → ℝ}

theorem barLots_iff (hA : 0 < A) (hx : 0 < x) (hB : ∀ k ∈ S, 0 < B k) (hy : ∀ k ∈ S, 0 ≤ y k)
    (htot : ∑ k ∈ S, B k * y k < A * x) {k₀ : κ} (hk₀ : k₀ ∈ S) (hy₀ : 0 < y k₀) (hmax : ∀ k ∈ S, y k ≤ y k₀) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : Permitted (patternV S K w A x B y y) t ↔ t ≤ y k₀ / (x + y k₀) := by
  refine patternLots_iff hA hx hB hy hy htot hk₀ hy₀ (fun k hk _ => ?_) ht
  unfold crossAt
  rw [div_le_div_iff₀ (by linarith [hy k hk]) (by linarith)]
  nlinarith [hmax k hk]

theorem bar_example {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (Permitted (patternV univ (fun _ => 0) w 1 3 (fun k : Bool => if k then 1 / 4 else 3 / 4) (fun k => if k then 6 else 1)
      fun k => if k then 6 else 1) t ↔ t ≤ 2 / 3) ∧ (9 / 4 : ℝ) / (3 + 9 / 4) = 3 / 7 := by
  refine ⟨?_, by norm_num⟩
  rw [barLots_iff (k₀ := true) one_pos (by norm_num) (fun k _ => by cases k <;> norm_num)
    (fun k _ => by cases k <;> norm_num) (by simp; norm_num) (Finset.mem_univ _) (by norm_num)
    (fun k _ => by cases k <;> norm_num) ht]
  norm_num

theorem equal_total_example {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Permitted (patternV univ (fun _ => 0) w 1 3 (fun k : Bool => if k then 1 / 4 else 3 / 4) (fun k => if k then 6 else 2)
      fun k => if k then 6 else 2) t ↔ 2 / 5 ≤ t ∧ t ≤ 2 / 3 := by
  rw [patternLots_eq_iff (k₀ := true) (k₁ := false) one_pos (by norm_num) (fun k _ => by cases k <;> norm_num)
    (fun k _ => by cases k <;> norm_num) (fun k _ => by cases k <;> norm_num) (by simp; norm_num) (Finset.mem_univ _)
    (by norm_num) (fun k _ _ => by cases k <;> norm_num [crossAt]) (Finset.mem_univ _) (by norm_num)
    (fun k _ _ => by cases k <;> norm_num [crossAt]) ht]
  norm_num [crossAt]
  intro _ h1
  rw [h1]; norm_num

theorem permission_weakly {ι κ : Type*} {I : Finset ι} {J : Finset κ} {B y : ι → ℝ} {A x : κ → ℝ} {Y : ℝ}
    (hB : ∀ i ∈ I, 0 ≤ B i) (hA : ∀ j ∈ J, 0 ≤ A j) (hy0 : ∀ i ∈ I, 0 ≤ y i) (hyY : ∀ i ∈ I, y i ≤ Y)
    (hx : ∀ j ∈ J, x j = 0 ∨ Y ≤ x j) (hY : 0 < Y) (htot : ∑ i ∈ I, B i * y i ≤ ∑ j ∈ J, A j * x j)
    {φ : ℝ → ℝ} (hφ : Chooser φ) :
    ∑ i ∈ I, B i * (φ w - φ (w - y i)) ≤ ∑ j ∈ J, A j * (φ w - φ (w - x j)) := by
  set D := φ w - φ (w - Y) with hD
  have hD0 : 0 ≤ D := sub_nonneg.2 (hφ.1 (by linarith))
  have h1 : ∀ i ∈ I, B i * (φ w - φ (w - y i)) ≤ B i * y i * (D / Y) := by
    intro i hi
    have := Chooser.secant_le' hφ (x₁ := w - Y) (y₁ := w) (x₂ := w - y i) (y₂ := w) (by linarith)
      (by linarith [hy0 i hi]) (by linarith [hyY i hi]) le_rfl
    have e : φ w - φ (w - y i) ≤ y i * (D / Y) := by
      rw [mul_div_assoc', le_div_iff₀ hY, hD]; linarith
    calc B i * (φ w - φ (w - y i)) ≤ B i * (y i * (D / Y)) := mul_le_mul_of_nonneg_left e (hB i hi)
      _ = _ := by ring
  have h2 : ∀ j ∈ J, A j * x j * (D / Y) ≤ A j * (φ w - φ (w - x j)) := by
    intro j hj
    rcases hx j hj with h0 | h0
    · rw [h0]; simp
    · have := Chooser.secant_le' hφ (x₁ := w - x j) (y₁ := w) (x₂ := w - Y) (y₂ := w) (by linarith)
        (by linarith) (by linarith) le_rfl
      have e : x j * (D / Y) ≤ φ w - φ (w - x j) := by
        rw [mul_div_assoc', div_le_iff₀ hY, hD]; linarith
      calc A j * x j * (D / Y) = A j * (x j * (D / Y)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left e (hA j hj)
  calc _ ≤ ∑ i ∈ I, B i * y i * (D / Y) := sum_le_sum h1
    _ = (∑ i ∈ I, B i * y i) * (D / Y) := by rw [sum_mul]
    _ ≤ (∑ j ∈ J, A j * x j) * (D / Y) := mul_le_mul_of_nonneg_right htot (div_nonneg hD0 hY.le)
    _ = ∑ j ∈ J, A j * x j * (D / Y) := by rw [sum_mul]
    _ ≤ _ := sum_le_sum h2

theorem means_split : (∃ φ, Chooser φ ∧ 1 / 4 * φ (w - 6) + 3 / 4 * φ (w - 1) + φ w < φ w + φ (w - 3)) ∧
    ∃ φ, Chooser φ ∧ φ w + φ (w - 3) < 1 / 4 * φ (w - 6) + 3 / 4 * φ (w - 1) + φ w := by
  refine ⟨⟨_, chooser_min (w - 3), ?_⟩, id, chooser_id, by simp only [id]; linarith⟩
  rw [min_eq_left (by linarith : w - 6 ≤ w - 3), min_eq_right (by linarith : w - 3 ≤ w - 1), min_self,
    min_eq_right (by linarith : w - 3 ≤ w)]
  linarith

end Bar

end Lex.PatternLots
