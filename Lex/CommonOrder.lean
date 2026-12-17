import Lex.CoreAPG

open Finset Filter

namespace Lex
namespace CommonOrder

variable {σ ι : Type*}

def avg (S : Finset σ) (p : σ → ℝ) (x : σ → ι → ℝ) (i : ι) : ℝ := ∑ s ∈ S, p s * x s i

def Common (S : Finset σ) (I : Finset ι) (x : σ → ι → ℝ) : Prop :=
  ∀ s ∈ S, ∀ s' ∈ S, ∀ i ∈ I, ∀ j ∈ I, x s i < x s j → x s' i ≤ x s' j

section Order

variable {S : Finset σ} {p : σ → ℝ} {I : Finset ι} {x : σ → ι → ℝ}

theorem le_of_avg_lt (hp : ∀ s ∈ S, 0 ≤ p s) (hx : Common S I x) {i j : ι} (hi : i ∈ I) (hj : j ∈ I)
    (h : avg S p x i < avg S p x j) : ∀ s ∈ S, x s i ≤ x s j := by
  intro s hs
  by_contra hlt
  have hlt' : x s j < x s i := not_le.1 hlt
  have hall : ∀ s' ∈ S, x s' j ≤ x s' i := fun s' hs' => hx s hs s' hs' j hj i hi hlt'
  have : avg S p x j ≤ avg S p x i :=
    sum_le_sum fun s' hs' => mul_le_mul_of_nonneg_left (hall s' hs') (hp s' hs')
  linarith

theorem le_of_avg_le (hp : ∀ s ∈ S, 0 < p s) (hx : Common S I x) {i j : ι} (hi : i ∈ I) (hj : j ∈ I)
    (h : avg S p x j ≤ avg S p x i) : ∀ s ∈ S, x s j ≤ x s i := by
  intro s hs
  by_contra hlt
  have hlt' : x s i < x s j := not_le.1 hlt
  have hall : ∀ s' ∈ S, x s' i ≤ x s' j := fun s' hs' => hx s hs s' hs' i hi j hj hlt'
  have : avg S p x i < avg S p x j :=
    sum_lt_sum (fun s' hs' => mul_le_mul_of_nonneg_left (hall s' hs') (hp s' hs').le)
      ⟨s, hs, mul_lt_mul_of_pos_left hlt' (hp s hs)⟩
  linarith

theorem sum_min_at (hp : ∀ s ∈ S, 0 < p s) (hx : Common S I x) (w : ι → ℝ) {j : ι} (hj : j ∈ I) :
    ∀ s ∈ S, ∑ i ∈ I, w i * min (x s i) (x s j) =
      ∑ i ∈ I.filter (fun i => avg S p x i < avg S p x j), w i * x s i +
        (∑ i ∈ I.filter (fun i => ¬ avg S p x i < avg S p x j), w i) * x s j := by
  intro s hs
  rw [← sum_filter_add_sum_filter_not I (fun i => avg S p x i < avg S p x j), sum_mul]
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    obtain ⟨hiI, hlt⟩ := mem_filter.1 hi
    rw [min_eq_left (le_of_avg_lt (fun s hs => (hp s hs).le) hx hiI hj hlt s hs)]
  · refine sum_congr rfl fun i hi => ?_
    obtain ⟨hiI, hlt⟩ := mem_filter.1 hi
    rw [min_eq_right (le_of_avg_le hp hx hiI hj (not_lt.1 hlt) s hs)]

end Order

theorem sum_min_self {I : Finset ι} (w y : ι → ℝ) (j : ι) :
    ∑ i ∈ I, w i * min (y i) (y j) =
      ∑ i ∈ I.filter (fun i => y i < y j), w i * y i + (∑ i ∈ I.filter (fun i => ¬ y i < y j), w i) * y j := by
  rw [← sum_filter_add_sum_filter_not I (fun i => y i < y j), sum_mul]
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    rw [min_eq_left (mem_filter.1 hi).2.le]
  · refine sum_congr rfl fun i hi => ?_
    rw [min_eq_right (not_lt.1 (mem_filter.1 hi).2)]

theorem sum_avg_linear (S : Finset σ) (p : σ → ℝ) (B : Finset ι) (a : ι → ℝ) (x : σ → ι → ℝ) :
    ∑ s ∈ S, p s * ∑ i ∈ B, a i * x s i = ∑ i ∈ B, a i * avg S p x i := by
  unfold avg
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun s _ => by ring

theorem exists_boundary {I : Finset ι} (w : ι → ℝ) (hw : ∀ i ∈ I, 0 ≤ w i) (y : ι → ℝ) (hI : I.Nonempty)
    {m : ℝ} (hm0 : 0 ≤ m) (hm : m ≤ ∑ i ∈ I, w i) :
    ∃ j ∈ I, ∑ i ∈ I.filter (fun i => y j < y i), w i ≤ m ∧ m ≤ ∑ i ∈ I.filter (fun i => y j ≤ y i), w i := by
  set Cand := I.filter (fun j => m ≤ ∑ i ∈ I.filter (fun i => y j ≤ y i), w i) with hCand
  have hC : Cand.Nonempty := by
    obtain ⟨k, hk, hmin⟩ := I.exists_min_image y hI
    refine ⟨k, mem_filter.2 ⟨hk, ?_⟩⟩
    have e : I.filter (fun i => y k ≤ y i) = I := filter_true_of_mem fun i hi => hmin i hi
    rw [e]; exact hm
  obtain ⟨j, hjC, hmax⟩ := Cand.exists_max_image y hC
  obtain ⟨hj, hjm⟩ := mem_filter.1 hjC
  refine ⟨j, hj, ?_, hjm⟩
  by_contra hnot
  have hlt : m < ∑ i ∈ I.filter (fun i => y j < y i), w i := not_le.1 hnot
  have hA : (I.filter (fun i => y j < y i)).Nonempty := by
    rcases (I.filter (fun i => y j < y i)).eq_empty_or_nonempty with he | hne
    · rw [he, sum_empty] at hlt
      exact absurd hm0 (not_le.2 hlt)
    · exact hne
  obtain ⟨k, hkA, hkmin⟩ := (I.filter (fun i => y j < y i)).exists_min_image y hA
  obtain ⟨hk, hjk⟩ := mem_filter.1 hkA
  have hsub : I.filter (fun i => y j < y i) ⊆ I.filter (fun i => y k ≤ y i) := fun i hi =>
    mem_filter.2 ⟨(mem_filter.1 hi).1, hkmin i hi⟩
  have hle : ∑ i ∈ I.filter (fun i => y j < y i), w i ≤ ∑ i ∈ I.filter (fun i => y k ≤ y i), w i :=
    sum_le_sum_of_subset_of_nonneg hsub fun i hi _ => hw i (mem_filter.1 hi).1
  have hkC : k ∈ Cand := mem_filter.2 ⟨hk, by linarith⟩
  have := hmax k hkC
  linarith

theorem stopLoss_le_boundary {I : Finset ι} (w : ι → ℝ) (hw : ∀ i ∈ I, 0 ≤ w i) (y : ι → ℝ) (j : ι) (t m' : ℝ)
    (hA : ∑ i ∈ I.filter (fun i => y j < y i), w i ≤ m')
    (hB : m' ≤ ∑ i ∈ I.filter (fun i => y j ≤ y i), w i) :
    ∑ i ∈ I, w i * min (y i) t ≤ ∑ i ∈ I, w i * min (y i) (y j) + (t - y j) * m' := by
  rcases le_or_gt t (y j) with htj | htj
  ·
    have key : (y j - t) * ∑ i ∈ I.filter (fun i => y j ≤ y i), w i ≤
        ∑ i ∈ I, w i * min (y i) (y j) - ∑ i ∈ I, w i * min (y i) t := by
      rw [← sum_sub_distrib, ← sum_filter_add_sum_filter_not I (fun i => y j ≤ y i), mul_sum]
      have h1 : ∑ i ∈ I.filter (fun i => y j ≤ y i), (y j - t) * w i =
          ∑ i ∈ I.filter (fun i => y j ≤ y i), (w i * min (y i) (y j) - w i * min (y i) t) := by
        refine sum_congr rfl fun i hi => ?_
        have hji := (mem_filter.1 hi).2
        rw [min_eq_right hji, min_eq_right (htj.trans hji)]; ring
      have h2 : 0 ≤ ∑ i ∈ I.filter (fun i => ¬ y j ≤ y i), (w i * min (y i) (y j) - w i * min (y i) t) :=
        sum_nonneg fun i hi => by
          have := hw i (mem_filter.1 hi).1
          have hm : min (y i) t ≤ min (y i) (y j) := min_le_min_left _ htj
          nlinarith
      linarith
    have := mul_le_mul_of_nonneg_left hB (sub_nonneg.2 htj)
    nlinarith
  ·
    have key : (y j - t) * ∑ i ∈ I.filter (fun i => y j < y i), w i ≤
        ∑ i ∈ I, w i * min (y i) (y j) - ∑ i ∈ I, w i * min (y i) t := by
      rw [← sum_sub_distrib, ← sum_filter_add_sum_filter_not I (fun i => y j < y i), mul_sum]
      have h1 : ∑ i ∈ I.filter (fun i => y j < y i), (y j - t) * w i ≤
          ∑ i ∈ I.filter (fun i => y j < y i), (w i * min (y i) (y j) - w i * min (y i) t) := by
        refine sum_le_sum fun i hi => ?_
        have hji := (mem_filter.1 hi).2
        have hwi := hw i (mem_filter.1 hi).1
        rw [min_eq_right hji.le]
        have : min (y i) t ≤ t := min_le_right _ _
        nlinarith
      have h2 : ∑ i ∈ I.filter (fun i => ¬ y j < y i), (w i * min (y i) (y j) - w i * min (y i) t) = 0 :=
        sum_eq_zero fun i hi => by
          have hij : y i ≤ y j := not_lt.1 (mem_filter.1 hi).2
          rw [min_eq_left hij, min_eq_left (hij.trans htj.le)]; ring
      linarith
    have := mul_le_mul_of_nonpos_left hA (sub_nonpos.2 htj.le)
    nlinarith

section Main

variable {S : Finset σ} {p : σ → ℝ} {I : Finset ι}

theorem stopLoss_avg (hp : ∀ s ∈ S, 0 < p s) (hp1 : ∑ s ∈ S, p s = 1) (w : ι → ℝ) (hw : ∀ i ∈ I, 0 ≤ w i)
    {d f : σ → ι → ℝ} (hd : Common S I d)
    (hst : ∀ s ∈ S, ∀ τ, ∑ i ∈ I, w i * min (d s i) τ ≤ ∑ i ∈ I, w i * min (f s i) τ) (t : ℝ) :
    ∑ i ∈ I, w i * min (avg S p d i) t ≤ ∑ i ∈ I, w i * min (avg S p f i) t := by
  rcases I.eq_empty_or_nonempty with hI | hI
  · simp [hI]
  set y := avg S p d with hy
  set U := I.filter (fun i => avg S p f i < t) with hU
  set Uc := I.filter (fun i => ¬ avg S p f i < t) with hUc
  set m' := ∑ i ∈ Uc, w i with hm'
  have hm1 : m' ≤ ∑ i ∈ I, w i :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i hi _ => hw i hi
  obtain ⟨j, hj, hA, hB⟩ := exists_boundary w hw y hI
    (sum_nonneg fun i hi => hw i (mem_filter.1 hi).1) hm1

  have e1 : ∑ i ∈ I, w i * min (avg S p f i) t =
      ∑ s ∈ S, p s * (∑ i ∈ U, w i * f s i + t * m') := by
    rw [← sum_filter_add_sum_filter_not I (fun i => avg S p f i < t)]
    have h1 : ∑ i ∈ U, w i * min (avg S p f i) t = ∑ i ∈ U, w i * avg S p f i :=
      sum_congr rfl fun i hi => by rw [min_eq_left (mem_filter.1 hi).2.le]
    have h2 : ∑ i ∈ Uc, w i * min (avg S p f i) t = t * m' := by
      rw [hm', mul_sum]
      exact sum_congr rfl fun i hi => by rw [min_eq_right (not_lt.1 (mem_filter.1 hi).2)]; ring
    rw [h1, h2, ← sum_avg_linear S p U w f]
    have e : ∑ s ∈ S, p s * (∑ i ∈ U, w i * f s i + t * m') =
        ∑ s ∈ S, p s * ∑ i ∈ U, w i * f s i + (∑ s ∈ S, p s) * (t * m') := by
      rw [sum_mul, ← sum_add_distrib]; exact sum_congr rfl fun s _ => by ring
    rw [e, hp1, one_mul]

  have hstate : ∀ s ∈ S, ∑ i ∈ I, w i * min (d s i) (d s j) + (t - d s j) * m' ≤
      ∑ i ∈ U, w i * f s i + t * m' := by
    intro s hs
    have hf : ∑ i ∈ I, w i * min (f s i) (d s j) ≤ ∑ i ∈ U, w i * f s i + d s j * m' := by
      rw [← sum_filter_add_sum_filter_not I (fun i => avg S p f i < t)]
      have h1 : ∑ i ∈ U, w i * min (f s i) (d s j) ≤ ∑ i ∈ U, w i * f s i :=
        sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (min_le_left _ _) (hw i (mem_filter.1 hi).1)
      have h2 : ∑ i ∈ Uc, w i * min (f s i) (d s j) ≤ d s j * m' := by
        rw [hm', mul_sum]
        exact sum_le_sum fun i hi => by
          have := mul_le_mul_of_nonneg_left (min_le_right (f s i) (d s j)) (hw i (mem_filter.1 hi).1)
          linarith
      linarith
    have := hst s hs (d s j)
    linarith

  have e5 : ∑ s ∈ S, p s * (∑ i ∈ I, w i * min (d s i) (d s j) + (t - d s j) * m') =
      ∑ i ∈ I, w i * min (y i) (y j) + (t - y j) * m' := by
    have hlin := sum_min_at hp hd w hj
    rw [sum_min_self w y j]
    have e : ∀ s ∈ S, p s * (∑ i ∈ I, w i * min (d s i) (d s j) + (t - d s j) * m') =
        p s * ∑ i ∈ I.filter (fun i => y i < y j), w i * d s i +
          ((∑ i ∈ I.filter (fun i => ¬ y i < y j), w i) - m') * (p s * d s j) + t * m' * p s := by
      intro s hs
      rw [hlin s hs]; ring
    rw [sum_congr rfl e, sum_add_distrib, sum_add_distrib, sum_avg_linear, ← mul_sum, ← mul_sum, hp1]
    have : ∑ s ∈ S, p s * d s j = y j := rfl
    rw [this]; ring
  calc ∑ i ∈ I, w i * min (y i) t ≤ ∑ i ∈ I, w i * min (y i) (y j) + (t - y j) * m' :=
        stopLoss_le_boundary w hw y j t m' hA hB
    _ = ∑ s ∈ S, p s * (∑ i ∈ I, w i * min (d s i) (d s j) + (t - d s j) * m') := e5.symm
    _ ≤ ∑ s ∈ S, p s * (∑ i ∈ U, w i * f s i + t * m') :=
        sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (hstate s hs) (hp s hs).le
    _ = ∑ i ∈ I, w i * min (avg S p f i) t := e1.symm

theorem prefers_avg_of_common (hp : ∀ s ∈ S, 0 < p s) (hp1 : ∑ s ∈ S, p s = 1) (w : ι → ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i) {d f : σ → ι → ℝ} (hd : Common S I d)
    (hst : ∀ s ∈ S, ∀ φ, Chooser φ → ∑ i ∈ I, w i * φ (d s i) ≤ ∑ i ∈ I, w i * φ (f s i)) :
    ∀ φ, Chooser φ → ∑ i ∈ I, w i * φ (avg S p d i) ≤ ∑ i ∈ I, w i * φ (avg S p f i) :=
  (Chooser.chooser_le_iff_stopLoss I w (avg S p f) (avg S p d)).2 fun t =>
    stopLoss_avg hp hp1 w hw hd
      (fun s hs τ => (Chooser.chooser_le_iff_stopLoss I w (f s) (d s)).1 (hst s hs) τ) t

end Main

def dX : Bool → Fin 2 → ℝ := fun s i => if s then (if i = 0 then 4 else 1) else (if i = 0 then 0 else 5)

def fX : Bool → Fin 2 → ℝ := fun _ i => if i = 0 then 4 else 1

theorem crossing_reverses :
    (∀ s, ∀ φ, Chooser φ → ∑ i, (1 : ℝ) * φ (dX s i) ≤ ∑ i, (1 : ℝ) * φ (fX s i)) ∧
      ¬ Common (Finset.univ : Finset Bool) (Finset.univ : Finset (Fin 2)) dX ∧
      ∑ i, (1 : ℝ) * min (avg Finset.univ (fun _ => (1 / 2 : ℝ)) fX i) 2 <
        ∑ i, (1 : ℝ) * min (avg Finset.univ (fun _ => (1 / 2 : ℝ)) dX i) 2 := by
  refine ⟨fun s => ?_, fun h => ?_, ?_⟩
  · refine (Chooser.chooser_le_iff_stopLoss Finset.univ (fun _ => (1 : ℝ)) (fX s) (dX s)).2 fun t => ?_
    cases s
    · simp only [Fin.sum_univ_two, dX, fX, one_mul]
      norm_num
      simp only [min_def]
      split_ifs <;> linarith
    · exact le_refl _
  · have := h true (Finset.mem_univ _) false (Finset.mem_univ _) 1 (Finset.mem_univ _) 0 (Finset.mem_univ _)
      (by simp [dX])
    norm_num [dX] at this
  · simp only [avg, Fintype.sum_bool, Fin.sum_univ_two, dX, fX, one_mul]
    norm_num

end CommonOrder

namespace Contract

open CommonOrder

variable {W : World} {C : Contract W}

theorem conductPart_eq_avg (w : C.State → W.Being → ℝ) (s : C.State) (b : W.Being) :
    C.conductPart w s b = avg (C.conductClass s) (fun x => C.prob x / C.classWeight s) w b := by
  rw [conductPart_eq]
  unfold classSum avg
  rw [sum_div]
  exact sum_congr rfl fun x _ => by ring

theorem valueP_eq_states (T : ℕ) (φ : ℝ → ℝ) (w : C.State → W.Being → ℝ) :
    C.valueP T φ w = ∑ s ∈ C.states, C.prob s * ∑ b ∈ W.upto T, C.chance b * φ (w s b) := by
  unfold valueP
  refine sum_congr rfl fun s _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun b _ => by ring

theorem prefersAPG_of_common_order {cap : W.Being → Prop} (hcap : ∀ b, cap b) {l l' : C.Law}
    (hco : ∀ s s', C.conduct s' = C.conduct s → ∀ b b',
      C.welfare l' s b < C.welfare l' s b' → C.welfare l' s' b ≤ C.welfare l' s' b')
    (hst : ∀ᶠ T in atTop, ∀ s, ∀ φ, Chooser φ →
      ∑ b ∈ W.upto T, C.chance b * φ (C.welfare l' s b) ≤ ∑ b ∈ W.upto T, C.chance b * φ (C.welfare l s b)) :
    C.PrefersAPG cap l l' := by
  refine hst.mono fun T hT φ hφ => ?_
  have hprof : ∀ (w : C.State → W.Being → ℝ), C.apgProfile cap w = C.conductPart w := by
    intro w; funext s b; simp [apgProfile, hcap b]
  unfold valueAPG
  rw [hprof, hprof, valueP_eq_states, valueP_eq_states]
  refine sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (C.prob_pos s).le
  simp only [conductPart_eq_avg]
  have hpos : ∀ x ∈ C.conductClass s, 0 < C.prob x / C.classWeight s :=
    fun x _ => div_pos (C.prob_pos x) (classWeight_pos s)
  have hsum : ∑ x ∈ C.conductClass s, C.prob x / C.classWeight s = 1 := by
    rw [← sum_div]; exact div_self (classWeight_pos s).ne'
  refine prefers_avg_of_common hpos hsum C.chance (fun b _ => (C.chance_pos b).le) ?_ ?_ φ hφ
  · intro x hx x' hx' b _ b' _ hlt
    have e : C.conduct x' = C.conduct x := by
      rw [mem_conductClass.1 hx', mem_conductClass.1 hx]
    exact hco x x' e b b' hlt
  · intro x _ ψ hψ
    exact hT x ψ hψ

theorem superiorAPG_of_common_order {cap : W.Being → Prop} (hcap : ∀ b, cap b) {l l' : C.Law}
    (hco : ∀ s s', C.conduct s' = C.conduct s → ∀ b b',
      C.welfare l' s b < C.welfare l' s b' → C.welfare l' s' b ≤ C.welfare l' s' b')
    (hst : ∀ᶠ T in atTop, ∀ s, ∀ φ, Chooser φ →
      ∑ b ∈ W.upto T, C.chance b * φ (C.welfare l' s b) ≤ ∑ b ∈ W.upto T, C.chance b * φ (C.welfare l s b))
    (hid : ∀ᶠ T in atTop, C.value T id l' < C.value T id l) : C.SuperiorAPG cap l l' :=
  superiorAPG_of_prefersAPG_of_id (prefersAPG_of_common_order hcap hco hst) hid

end Contract
end Lex
