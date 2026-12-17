import Lex.ChooserFacts

open Finset

noncomputable section

namespace Lex
namespace CommonOrderMix

variable {ι σ : Type*}

def Sorted (r : ι → ℝ) (I : Finset ι) (a : ι → ℝ) : Prop := ∀ i ∈ I, ∀ j ∈ I, r i ≤ r j → a i ≤ a j

def below (r : ι → ℝ) (I : Finset ι) (j : ι) : Finset ι := I.filter fun i => r i ≤ r j

def pre (r : ι → ℝ) (I : Finset ι) (w a : ι → ℝ) (j : ι) : ℝ := ∑ i ∈ below r I j, w i * a i

section Split

variable [DecidableEq ι]

theorem stopLoss_le_split (I D : Finset ι) (hD : D ⊆ I) (w a : ι → ℝ) (hw : ∀ i ∈ I, 0 ≤ w i) (t : ℝ) :
    ∑ i ∈ I, w i * min (a i) t ≤ ∑ i ∈ D, w i * a i + t * ∑ i ∈ I \ D, w i := by
  rw [← sum_sdiff hD, mul_sum, add_comm]
  refine add_le_add (sum_le_sum fun i hi => ?_) (sum_le_sum fun i hi => ?_)
  · have := mul_le_mul_of_nonneg_left (min_le_left (a i) t) (hw i (hD hi))
    linarith
  · have := mul_le_mul_of_nonneg_left (min_le_right (a i) t) (hw i (mem_sdiff.1 hi).1)
    linarith

theorem stopLoss_at_own {r : ι → ℝ} {I : Finset ι} {a : ι → ℝ} (ha : Sorted r I a) (w : ι → ℝ) {j : ι}
    (hj : j ∈ I) :
    ∑ i ∈ I, w i * min (a i) (a j) = pre r I w a j + a j * ∑ i ∈ I \ below r I j, w i := by
  unfold pre
  rw [← sum_sdiff (filter_subset (fun i => r i ≤ r j) I), mul_sum, add_comm]
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    obtain ⟨hiI, hr⟩ := mem_filter.1 hi
    rw [min_eq_left (ha i hiI j hj hr)]
  · refine sum_congr rfl fun i hi => ?_
    have hi' := mem_sdiff.1 hi
    have hr : r j ≤ r i := by
      by_contra h
      exact hi'.2 (mem_filter.2 ⟨hi'.1, (not_le.1 h).le⟩)
    rw [min_eq_right (ha j hj i hi'.1 hr)]; ring

theorem prefix_le_of_chooser {r : ι → ℝ} {I : Finset ι} {w a b : ι → ℝ} (hw : ∀ i ∈ I, 0 ≤ w i)
    (hb : Sorted r I b)
    (h : ∀ φ, Chooser φ → ∑ i ∈ I, w i * φ (b i) ≤ ∑ i ∈ I, w i * φ (a i)) :
    ∀ j ∈ I, pre r I w b j ≤ pre r I w a j := by
  intro j hj
  have hsl := (Chooser.chooser_le_iff_stopLoss I w a b).1 h (b j)
  rw [stopLoss_at_own hb w hj] at hsl
  have := stopLoss_le_split I (below r I j) (filter_subset _ _) w a hw (b j)
  unfold pre at *
  linarith

theorem chooser_le_of_prefix {r : ι → ℝ} {I : Finset ι} {w a b : ι → ℝ} (hw : ∀ i ∈ I, 0 ≤ w i)
    (ha : Sorted r I a) (h : ∀ j ∈ I, pre r I w b j ≤ pre r I w a j) :
    ∀ φ, Chooser φ → ∑ i ∈ I, w i * φ (b i) ≤ ∑ i ∈ I, w i * φ (a i) := by
  refine (Chooser.chooser_le_iff_stopLoss I w a b).2 fun t => ?_
  set D := I.filter fun i => a i < t with hD
  rcases D.eq_empty_or_nonempty with hE | hne
  ·
    have ea : ∑ i ∈ I, w i * min (a i) t = t * ∑ i ∈ I, w i := by
      rw [mul_sum]
      refine sum_congr rfl fun i hi => ?_
      have : ¬ a i < t := fun hlt => by
        have : i ∈ D := mem_filter.2 ⟨hi, hlt⟩
        rw [hE] at this; simp at this
      rw [min_eq_right (not_lt.1 this)]; ring
    have := stopLoss_le_split I ∅ (empty_subset _) w b hw t
    rw [sum_empty, zero_add, sdiff_empty] at this
    linarith
  · obtain ⟨j, hjD, hjmax⟩ := D.exists_max_image r hne
    obtain ⟨hj, hjt⟩ := mem_filter.1 hjD
    have eD : below r I j = D := by
      ext i
      simp only [below, hD, mem_filter]
      constructor
      · rintro ⟨hi, hr⟩; exact ⟨hi, lt_of_le_of_lt (ha i hi j hj hr) hjt⟩
      · rintro ⟨hi, hlt⟩; exact ⟨hi, hjmax i (mem_filter.2 ⟨hi, hlt⟩)⟩
    have ea : ∑ i ∈ I, w i * min (a i) t = pre r I w a j + t * ∑ i ∈ I \ D, w i := by
      unfold pre
      rw [eD, ← sum_sdiff (filter_subset (fun i => a i < t) I), mul_sum, add_comm]
      congr 1
      · exact sum_congr rfl fun i hi => by rw [min_eq_left (mem_filter.1 hi).2.le]
      · refine sum_congr rfl fun i hi => ?_
        have hi' := mem_sdiff.1 hi
        have : ¬ a i < t := fun hlt => hi'.2 (mem_filter.2 ⟨hi'.1, hlt⟩)
        rw [min_eq_right (not_lt.1 this)]; ring
    have eb := stopLoss_le_split I D (filter_subset _ _) w b hw t
    have hp := h j hj
    unfold pre at hp ea
    rw [eD] at hp ea
    linarith

theorem chooser_le_iff_prefix {r : ι → ℝ} {I : Finset ι} {w a b : ι → ℝ} (hw : ∀ i ∈ I, 0 ≤ w i)
    (ha : Sorted r I a) (hb : Sorted r I b) :
    (∀ φ, Chooser φ → ∑ i ∈ I, w i * φ (b i) ≤ ∑ i ∈ I, w i * φ (a i)) ↔
      ∀ j ∈ I, pre r I w b j ≤ pre r I w a j :=
  ⟨prefix_le_of_chooser hw hb, chooser_le_of_prefix hw ha⟩

def mix (S : Finset σ) (π : σ → ℝ) (x : σ → ι → ℝ) (i : ι) : ℝ := ∑ s ∈ S, π s * x s i

omit [DecidableEq ι] in
theorem sorted_mix {r : ι → ℝ} {I : Finset ι} {S : Finset σ} {π : σ → ℝ} {x : σ → ι → ℝ}
    (hπ : ∀ s ∈ S, 0 ≤ π s) (hx : ∀ s ∈ S, Sorted r I (x s)) : Sorted r I (mix S π x) :=
  fun i hi j hj hr => sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (hx s hs i hi j hj hr) (hπ s hs)

omit [DecidableEq ι] in

theorem pre_mix (r : ι → ℝ) (I : Finset ι) (w : ι → ℝ) (S : Finset σ) (π : σ → ℝ) (x : σ → ι → ℝ) (j : ι) :
    pre r I w (mix S π x) j = ∑ s ∈ S, π s * pre r I w (x s) j := by
  unfold pre mix
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun s _ => sum_congr rfl fun i _ => by ring

def gap (r : ι → ℝ) (I : Finset ι) (w b : ι → ℝ) (y : ι → ℝ) (j : ι) : ℝ := pre r I w y j - pre r I w b j

omit [DecidableEq ι] in
theorem pre_mix_sub (r : ι → ℝ) (I : Finset ι) (w b : ι → ℝ) {S : Finset σ} {π : σ → ℝ} (hπ1 : ∑ s ∈ S, π s = 1)
    (x : σ → ι → ℝ) (j : ι) :
    pre r I w (mix S π x) j - pre r I w b j = ∑ s ∈ S, π s * gap r I w b (x s) j := by
  rw [pre_mix]
  unfold gap
  simp_rw [mul_sub]
  rw [sum_sub_distrib, ← sum_mul, hπ1, one_mul]

theorem mix_chooser_le_iff {r : ι → ℝ} {I : Finset ι} {w b : ι → ℝ} (hw : ∀ i ∈ I, 0 ≤ w i)
    {S : Finset σ} {π : σ → ℝ} (hπ : ∀ s ∈ S, 0 ≤ π s) (hπ1 : ∑ s ∈ S, π s = 1) {x : σ → ι → ℝ}
    (hx : ∀ s ∈ S, Sorted r I (x s)) (hb : Sorted r I b) :
    (∀ φ, Chooser φ → ∑ i ∈ I, w i * φ (b i) ≤ ∑ i ∈ I, w i * φ (mix S π x i)) ↔
      ∀ j ∈ I, 0 ≤ ∑ s ∈ S, π s * gap r I w b (x s) j := by
  rw [chooser_le_iff_prefix hw (sorted_mix hπ hx) hb]
  refine forall₂_congr fun j _ => ?_
  rw [← pre_mix_sub r I w b hπ1 x j, sub_nonneg]

theorem mix_superior_iff {r : ι → ℝ} {I : Finset ι} {w b : ι → ℝ} (hw : ∀ i ∈ I, 0 ≤ w i)
    {S : Finset σ} {π : σ → ℝ} (hπ : ∀ s ∈ S, 0 ≤ π s) (hπ1 : ∑ s ∈ S, π s = 1) {x : σ → ι → ℝ}
    (hx : ∀ s ∈ S, Sorted r I (x s)) (hb : Sorted r I b) :
    ((∀ φ, Chooser φ → ∑ i ∈ I, w i * φ (b i) ≤ ∑ i ∈ I, w i * φ (mix S π x i)) ∧
        ∃ φ, Chooser φ ∧ ∑ i ∈ I, w i * φ (b i) < ∑ i ∈ I, w i * φ (mix S π x i)) ↔
      (∀ j ∈ I, 0 ≤ ∑ s ∈ S, π s * gap r I w b (x s) j) ∧
        ∃ j ∈ I, 0 < ∑ s ∈ S, π s * gap r I w b (x s) j := by
  rw [mix_chooser_le_iff hw hπ hπ1 hx hb]
  refine and_congr Iff.rfl ?_
  have hrev := chooser_le_iff_prefix (r := r) (I := I) (w := w) hw hb (sorted_mix hπ hx)
  constructor
  · rintro ⟨φ, hφ, hlt⟩
    by_contra hno
    push Not at hno
    have : ∀ j ∈ I, pre r I w (mix S π x) j ≤ pre r I w b j := fun j hj => by
      have := hno j hj
      rw [← pre_mix_sub r I w b hπ1 x j] at this
      linarith
    exact absurd (hrev.2 this φ hφ) (not_le.2 hlt)
  · rintro ⟨j, hj, hpos⟩
    by_contra hno
    push Not at hno
    have hall := hrev.1 hno j hj
    rw [← pre_mix_sub r I w b hπ1 x j] at hpos
    linarith

def bW : Fin 3 → ℝ := ![0, 10, 20]

def xW : Fin 3 → Fin 3 → ℝ := ![![3, 6, 20], ![-1, 14, 16], ![-1, 10, 24]]

def rW : Fin 3 → ℝ := fun i => (i : ℝ)

theorem sorted_of_three (a : Fin 3 → ℝ) (h01 : a 0 ≤ a 1) (h12 : a 1 ≤ a 2) : Sorted rW univ a := by
  intro i _ j _ hr
  fin_cases i <;> fin_cases j <;> simp [rW] at hr ⊢ <;> linarith

theorem sorted_bW : Sorted rW univ bW := sorted_of_three _ (by norm_num [bW]) (by norm_num [bW])

theorem sorted_xW : ∀ s ∈ (univ : Finset (Fin 3)), Sorted rW univ (xW s) := by
  intro s _
  fin_cases s <;> exact sorted_of_three _ (by norm_num [xW]) (by norm_num [xW])

theorem gap_xW (s j : Fin 3) : gap rW univ (fun _ => 1) bW (xW s) j = if s = j then 3 else -1 := by
  fin_cases s <;> fin_cases j <;>
    simp [gap, pre, below, Finset.sum_filter, Fin.sum_univ_three, rW, bW, xW] <;> norm_num

theorem three_way_needed :
    (∀ s s' : Fin 3, ∀ π : Fin 3 → ℝ, (∀ k, 0 ≤ π k) → ∑ k, π k = 1 → (∀ k, k ≠ s → k ≠ s' → π k = 0) →
      ¬ ∀ φ, Chooser φ → ∑ i, (1 : ℝ) * φ (bW i) ≤ ∑ i, (1 : ℝ) * φ (mix univ π xW i)) ∧
    ((∀ φ, Chooser φ → ∑ i, (1 : ℝ) * φ (bW i) ≤ ∑ i, (1 : ℝ) * φ (mix univ (fun _ => 1 / 3) xW i)) ∧
      ∃ φ, Chooser φ ∧ ∑ i, (1 : ℝ) * φ (bW i) < ∑ i, (1 : ℝ) * φ (mix univ (fun _ => 1 / 3) xW i)) := by
  have hw : ∀ i ∈ (univ : Finset (Fin 3)), (0 : ℝ) ≤ (fun _ => (1 : ℝ)) i := fun _ _ => zero_le_one
  constructor
  · intro s s' π hπ hπ1 hsupp hall
    have hgap := (mix_chooser_le_iff hw (fun k _ => hπ k) hπ1 sorted_xW sorted_bW).1 hall

    obtain ⟨j, hjs, hjs'⟩ : ∃ j : Fin 3, j ≠ s ∧ j ≠ s' := by
      fin_cases s <;> fin_cases s' <;> first | exact ⟨0, by decide, by decide⟩ | exact ⟨1, by decide, by decide⟩ | exact ⟨2, by decide, by decide⟩
    have h := hgap j (mem_univ j)
    simp only [gap_xW] at h
    have e : ∑ k, π k * (if k = j then (3 : ℝ) else -1) = -1 := by
      have : ∀ k, π k * (if k = j then (3 : ℝ) else -1) = -π k + (if k = j then 4 * π k else 0) := by
        intro k; split_ifs <;> ring
      simp_rw [this]
      rw [sum_add_distrib, sum_neg_distrib, hπ1, sum_ite_eq' univ j]
      simp only [mem_univ, ite_true, hsupp j hjs hjs']
      ring
    linarith
  · have hπ : ∀ k ∈ (univ : Finset (Fin 3)), (0 : ℝ) ≤ (fun _ => (1 : ℝ) / 3) k := fun _ _ => by norm_num
    have hπ1 : ∑ _k : Fin 3, (1 : ℝ) / 3 = 1 := by simp
    have key := (mix_superior_iff hw hπ hπ1 sorted_xW sorted_bW).2
    refine key ⟨fun j _ => ?_, ⟨0, mem_univ _, ?_⟩⟩
    · simp only [gap_xW]
      fin_cases j <;> simp [Fin.sum_univ_three] <;> norm_num
    · simp only [gap_xW]
      simp [Fin.sum_univ_three]; norm_num

end Split

end CommonOrderMix
end Lex

end
