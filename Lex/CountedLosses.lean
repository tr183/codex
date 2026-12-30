import Lex.DeeperHarm
import Lex.StrongerEvidence

namespace Lex.CountedLosses

open Finset Contract FiniteLots

theorem pause_counted_iff {f g κ x z : ℝ} (hf : 0 < f) (hf1 : f ≤ 1) (hg : 0 ≤ g) (hκ : 0 < κ) :
    (∀ φ, Chooser φ → (1 - f) * φ z + f * φ x ≤ (1 - f) * φ (z + g) + f * φ (x - κ)) ↔
      z ≤ x - κ ∧ f * κ ≤ (1 - f) * min g (x - z) := by
  have h := LossForLoss.loss_iff (p := f) (q := 1 - f) (a := x) (b := z + g) (c := κ) (h := g) hf (by linarith) hκ hg
  rw [add_sub_cancel_right] at h
  rw [mul_min_of_nonneg _ _ (by linarith : (0 : ℝ) ≤ 1 - f), le_min_iff, ← h]
  exact forall₂_congr fun φ _ => by constructor <;> intro H <;> linarith

theorem pause_victims_iff {ι : Type*} {J : Finset ι} {v t : ι → ℝ} {f g x z : ℝ} (hf : 0 ≤ f) (hf1 : f ≤ 1) (hg : 0 < g)
    (hx : z < x) (hv : ∀ j ∈ J, 0 ≤ v j) (ht : ∀ j ∈ J, 0 ≤ t j) (high : ∀ j ∈ J, z ≤ x - t j) :
    (∀ φ, Chooser φ → f * ∑ j ∈ J, v j * (φ x - φ (x - t j)) ≤ (1 - f) * (φ (z + g) - φ z)) ↔
      f * ∑ j ∈ J, v j * t j ≤ (1 - f) * min g (x - z) := by
  have hm : 0 < min g (x - z) := lt_min hg (sub_pos.2 hx)
  have hle : z + min g (x - z) ≤ x := by linarith [min_le_right g (x - z)]
  have k := PaidInstead.many_payers_iff (J := J) (w := fun j => f * v j) (y := fun _ => x) (t := t) (p := 1 - f)
    (b := z + min g (x - z)) (h := min g (x - z)) (fun j hj => mul_nonneg hf (hv j hj)) ht hm
    fun j hj => ⟨hle, by rw [add_sub_cancel_right]; exact high j hj⟩
  rw [add_sub_cancel_right] at k
  simp only [mul_assoc, ← mul_sum] at k
  constructor
  · intro H
    have h1 := H _ (chooser_min x)
    have e1 : ∑ j ∈ J, v j * (min x x - min (x - t j) x) = ∑ j ∈ J, v j * t j := sum_congr rfl fun j hj => by
      rw [min_self, min_eq_left (by linarith [ht j hj])]; ring
    have e2 : min (z + g) x - min z x = min g (x - z) := by
      rw [min_eq_left hx.le]
      rcases le_total (z + g) x with h | h
      · rw [min_eq_left h, min_eq_left (by linarith)]; ring
      · rw [min_eq_right h, min_eq_right (by linarith)]
    simp only [e1, e2] at h1
    exact h1
  · intro H φ hφ
    exact (k.2 H φ hφ).trans (mul_le_mul_of_nonneg_left
      (sub_le_sub_right (hφ.1 (by linarith [min_le_left g (x - z)])) _) (by linarith))

theorem many_spared_counted {κ : Type*} {J : Finset κ} {w y t : κ → ℝ} {p a c : ℝ} (hc : 0 < c) (hw : ∀ j ∈ J, 0 ≤ w j)
    (ht : ∀ j ∈ J, 0 ≤ t j)
    (h : p * c ≤ ∑ j ∈ J with y j - t j ≤ a - c, w j * (min (y j) a - (y j - t j))) :
    ∀ φ, Chooser φ → p * (φ a - φ (a - c)) ≤ ∑ j ∈ J, w j * (φ (y j) - φ (y j - t j)) := by
  intro φ hφ
  have hD : 0 ≤ φ a - φ (a - c) := sub_nonneg.2 (hφ.1 (by linarith))
  have one : ∀ j ∈ J, y j - t j ≤ a - c →
      (min (y j) a - (y j - t j)) * (φ a - φ (a - c)) ≤ c * (φ (y j) - φ (y j - t j)) := fun j hj hle => by
    have hv : y j - t j ≤ min (y j) a := le_min (by linarith [ht j hj]) (by linarith)
    have hm : φ (min (y j) a) ≤ φ (y j) := hφ.1 (min_le_left _ _)
    rcases hv.eq_or_lt with e | hlt
    · rw [← e, sub_self, zero_mul]
      exact mul_nonneg hc.le (sub_nonneg.2 (hφ.1 (by linarith [ht j hj])))
    · have k := (LossForLoss.loss_iff (p := min (y j) a - (y j - t j)) (q := c) (a := a) (b := min (y j) a) (c := c)
        (h := min (y j) a - (y j - t j)) (sub_pos.2 hlt) hc.le hc (sub_nonneg.2 hv)).2
        ⟨by linarith, by rw [mul_comm], by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith [min_le_right (y j) a]) hc.le⟩ φ hφ
      rw [sub_sub_cancel] at k
      exact k.trans (mul_le_mul_of_nonneg_left (by linarith) hc.le)
  have h1 : c * (p * (φ a - φ (a - c))) ≤ c * ∑ j ∈ J with y j - t j ≤ a - c, w j * (φ (y j) - φ (y j - t j)) := by
    calc c * (p * (φ a - φ (a - c))) = p * c * (φ a - φ (a - c)) := by ring
      _ ≤ (∑ j ∈ J with y j - t j ≤ a - c, w j * (min (y j) a - (y j - t j))) * (φ a - φ (a - c)) :=
        mul_le_mul_of_nonneg_right h hD
      _ ≤ _ := by
        rw [sum_mul, mul_sum]
        refine sum_le_sum fun j hj => ?_
        obtain ⟨hj1, hj2⟩ := mem_filter.1 hj
        have := mul_le_mul_of_nonneg_left (one j hj1 hj2) (hw j hj1)
        linarith
  refine (le_of_mul_le_mul_left h1 hc).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun j hj _ => ?_)
  exact mul_nonneg (hw j hj) (sub_nonneg.2 (hφ.1 (by linarith [ht j hj])))

theorem many_for_many_iff {ι κ : Type*} {I : Finset ι} {J : Finset κ} {w y t : ι → ℝ} {v b h : κ → ℝ}
    (hw : ∀ i ∈ I, 0 ≤ w i)
    (ht : ∀ i ∈ I, 0 ≤ t i) (hv : ∀ j ∈ J, 0 ≤ v j) (hh : ∀ j ∈ J, 0 ≤ h j) (high : ∀ i ∈ I, ∀ j ∈ J, b j ≤ y i - t i) :
    (∀ φ, Chooser φ → ∑ i ∈ I, w i * (φ (y i) - φ (y i - t i)) ≤ ∑ j ∈ J, v j * (φ (b j) - φ (b j - h j))) ↔
      ∑ i ∈ I, w i * t i ≤ ∑ j ∈ J, v j * h j := by
  constructor
  · intro H
    have := H id chooser_id
    simpa only [id, sub_sub_cancel] using this
  intro H φ hφ
  have dJ : 0 ≤ ∑ j ∈ J, v j * (φ (b j) - φ (b j - h j)) := sum_nonneg fun j hj =>
    mul_nonneg (hv j hj) (sub_nonneg.2 (hφ.1 (by linarith [hh j hj])))
  have pair : ∀ i ∈ I, ∀ j ∈ J, h j * (φ (y i) - φ (y i - t i)) ≤ t i * (φ (b j) - φ (b j - h j)) := fun i hi j hj => by
    have h1 := ht i hi; have h2 := hh j hj; have h3 := high i hi j hj
    rcases h1.eq_or_lt with e | ht'
    · simp [← e]
    rcases h2.eq_or_lt with e | hh'
    · simp [← e]
    exact (LossForLoss.loss_iff hh' h1 ht' h2).2 ⟨by linarith, by rw [mul_comm], by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith) h1⟩ φ hφ
  have S0 : 0 ≤ ∑ j ∈ J, v j * h j := sum_nonneg fun j hj => mul_nonneg (hv j hj) (hh j hj)
  rcases S0.eq_or_lt with e | hS
  · have z : ∀ i ∈ I, w i * t i = 0 := (sum_eq_zero_iff_of_nonneg fun i hi => mul_nonneg (hw i hi) (ht i hi)).1
      (le_antisymm (by rw [e]; exact H) (sum_nonneg fun i hi => mul_nonneg (hw i hi) (ht i hi)))
    refine le_trans (le_of_eq (sum_eq_zero fun i hi => ?_)) dJ
    rcases mul_eq_zero.1 (z i hi) with h0 | h0 <;> simp [h0]
  · refine le_of_mul_le_mul_left ?_ hS
    calc (∑ j ∈ J, v j * h j) * ∑ i ∈ I, w i * (φ (y i) - φ (y i - t i))
        = ∑ i ∈ I, ∑ j ∈ J, w i * v j * (h j * (φ (y i) - φ (y i - t i))) := by
          rw [mul_comm, sum_mul_sum]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
      _ ≤ ∑ i ∈ I, ∑ j ∈ J, w i * v j * (t i * (φ (b j) - φ (b j - h j))) := sum_le_sum fun i hi =>
          sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (pair i hi j hj) (mul_nonneg (hw i hi) (hv j hj))
      _ = (∑ i ∈ I, w i * t i) * ∑ j ∈ J, v j * (φ (b j) - φ (b j - h j)) := by
          rw [sum_mul_sum]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right H dJ

theorem early_both_iff {p x s c w H : ℝ} (h1 : p ≤ 1) (hc : 0 ≤ c) (hw : 0 ≤ w) (hH : 0 < H) (high : x ≤ s) :
    (∀ φ, Chooser φ → φ s + (1 - p) * φ x + p * φ (x - H) ≤ φ (s - c) + φ (x - w)) ↔ c + w ≤ p * H := by
  constructor
  · intro h
    have := h id chooser_id
    simp only [id] at this
    linarith
  · intro h φ hφ
    have hpH : p * H ≤ H := mul_le_of_le_one_left hH.le h1
    have e : ∀ z : ℝ, z ≤ z / H * H := fun z => (div_mul_cancel₀ z hH.ne').ge
    have k1 := (PaidInstead.share_iff (div_nonneg hc hH.le) ((div_le_one hH).2 (by linarith)) hc hH.le high).2 (e c) φ
      hφ
    have k2 := (PaidInstead.share_iff (div_nonneg hw hH.le) ((div_le_one hH).2 (by linarith)) hw hH.le (le_refl x)).2
      (e w) φ hφ
    have k3 : (c / H + w / H) * (φ x - φ (x - H)) ≤ p * (φ x - φ (x - H)) :=
      mul_le_mul_of_nonneg_right (by rw [← add_div]; exact (div_le_iff₀ hH).2 h) (sub_nonneg.2 (hφ.1 (by linarith)))
    linarith

section Kept

variable {W : World} {C : Contract W} {a b : C.Law} {P : Finset (C.State × W.Being)}
  {compt : C.State → W.Being → Prop} {t : ℝ} {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ}

theorem lowest_of_losers {u v : C.State → W.Being → ℝ}
    (low : ∃ p ∈ P, v p.1 p.2 < u p.1 p.2 ∧ ∀ q ∈ P, u q.1 q.2 < v q.1 q.2 → v p.1 p.2 < u q.1 q.2) :
    ∃ p ∈ P, ∃ k, v p.1 p.2 < k ∧ k ≤ u p.1 p.2 ∧ ∀ q ∈ P, u q.1 q.2 < v q.1 q.2 → k ≤ u q.1 q.2 := by
  classical
  obtain ⟨p, hp, hlt, hq⟩ := low
  obtain ⟨m, hm, hmin⟩ := (insert p (P.filter fun q => u q.1 q.2 < v q.1 q.2)).exists_min_image
    (fun q => u q.1 q.2) ⟨p, mem_insert_self _ _⟩
  refine ⟨p, hp, u m.1 m.2, ?_, hmin p (mem_insert_self _ _), fun q h h' =>
    hmin q (mem_insert_of_mem (mem_filter.2 ⟨h, h'⟩))⟩
  rcases mem_insert.1 hm with rfl | hm
  · exact hlt
  · exact hq m (mem_filter.1 hm).1 (mem_filter.1 hm).2

theorem not_prefersP_of_losers {u v : C.State → W.Being → ℝ} (same : ∀ s x, (s, x) ∉ P → v s x = u s x)
    (low : ∃ p ∈ P, v p.1 p.2 < u p.1 p.2 ∧ ∀ q ∈ P, u q.1 q.2 < v q.1 q.2 → v p.1 p.2 < u q.1 q.2) :
    ¬ PrefersP C v u := by
  obtain ⟨p, -, k, h1, h2, h3⟩ := lowest_of_losers low
  intro hp
  obtain ⟨T, h4, h5⟩ := (hp.and (Filter.eventually_ge_atTop (W.gen p.2))).exists
  have key : ∀ s x, min (v s x) k ≤ min (u s x) k := fun s x => by
    by_cases h : (s, x) ∈ P
    · rcases le_or_gt (v s x) (u s x) with e | e
      · exact min_le_min_right _ e
      · rw [min_eq_right (h3 _ h e)]; exact min_le_right _ _
    · rw [same s x h]
  refine absurd (h4 _ (chooser_min k)) (not_le.2 (sum_lt_sum (fun s _ => sum_le_sum fun c _ =>
    mul_le_mul_of_nonneg_left (key s c) (C.weight_pos s c).le) ⟨p.1, C.mem_states p.1, sum_lt_sum (fun c _ =>
      mul_le_mul_of_nonneg_left (key p.1 c) (C.weight_pos p.1 c).le) ⟨p.2, W.mem_upto.2 h5, ?_⟩⟩))
  refine mul_lt_mul_of_pos_left ?_ (C.weight_pos p.1 p.2)
  show min (v p.1 p.2) k < min (u p.1 p.2) k
  rw [min_eq_left h1.le, min_eq_right h2]; exact h1

theorem kept_of_losers (same : ∀ s x, (s, x) ∉ P → C.welfare b s x = C.welfare a s x)
    (sameS : ∀ s x, (s, x) ∉ P → A (negS C b) s x = A (negS C a) s x)
    (low : ∃ p ∈ P, C.welfare b p.1 p.2 < C.welfare a p.1 p.2 ∧
      ∀ q ∈ P, C.welfare a q.1 q.2 < C.welfare b q.1 q.2 → C.welfare b p.1 p.2 < C.welfare a q.1 q.2)
    (deep : ∃ p ∈ P, A (negS C b) p.1 p.2 < A (negS C a) p.1 p.2 ∧
      ∀ q ∈ P, A (negS C a) q.1 q.2 < A (negS C b) q.1 q.2 → A (negS C b) p.1 p.2 < A (negS C a) q.1 q.2)
    (free : ∀ x z, C.free a x z) (rights : AlikeReading.RightsTestR C A b → AlikeReading.RightsTestR C A a) :
    a ∈ OrderOfDecision C A {a, b} compt t := by
  refine ⟨Set.mem_insert _ _, ?_⟩
  rintro m (rfl | rfl) ⟨-, Q, hQ, h1, h2⟩
  · exact h2 h1
  refine h2 ?_
  rcases (PairModels.mem_odTests C).1 hQ with rfl | rfl | rfl | rfl
  · rintro l (rfl | rfl) hsup
    · exact absurd hsup (OrdinalSuffering.not_superiorP_self _)
    · exact absurd hsup.1 (not_prefersP_of_losers sameS deep)
  · exact freedomTest_of_free C free
  · exact rights h1
  · intro s x
    by_cases h : (s, x) ∈ P
    · rcases le_or_gt (C.welfare m s x) (C.welfare a s x) with e | e
      · exact (h1 s x).trans e
      · obtain ⟨p, -, -, hq⟩ := low
        exact ((h1 p.1 p.2).trans (hq _ h e).le)
    · rw [← same s x h]; exact h1 s x

theorem kept_without_suffering {θ : ℝ} (same : ∀ s x, (s, x) ∉ P → C.welfare b s x = C.welfare a s x)
    (killed : ∃ p ∈ P, C.welfare b p.1 p.2 < C.welfare a p.1 p.2 ∧ C.welfare b p.1 p.2 < θ)
    (others : ∀ q ∈ P, C.welfare a q.1 q.2 < C.welfare b q.1 q.2 → θ ≤ C.welfare a q.1 q.2)
    (none : ∀ s x, negS C b s x ≤ negS C a s x) (some : ∃ s x, negS C b s x < negS C a s x) :
    a ∈ OrderOfDecision C id {a, b} compt t ∧ ¬ SufferingTest C id {a, b} b := by
  have hS : SuperiorP C (negS C a) (negS C b) := superiorP_of_le none some
  obtain ⟨p, hp, h1, h2⟩ := killed
  have sb := OrdinalSuffering.suff_fail_sup hS
    (not_prefersP_of_losers same ⟨p, hp, h1, fun q hq h => h2.trans_le (others q hq h)⟩)
  refine ⟨⟨Set.mem_insert _ _, ?_⟩, sb⟩
  rintro m (rfl | rfl) ⟨h0, Q, hQ, h1, h2⟩
  · exact h2 h1
  · exact sb (h0 _ ((PairModels.mem_odTests C).2 (Or.inl rfl)) (OrdinalSuffering.suff_pass_pref hS.1))

end Kept

example : (¬ ∀ φ, Chooser φ → (1 - 1 / 10) * φ 5 + 1 / 10 * φ 8 ≤ (1 - 1 / 10) * φ (5 + 2) + 1 / 10 * φ (8 - 4)) ∧
    ∀ φ, Chooser φ → (1 - 1 / 10) * φ 5 + 1 / 10 * φ 10 ≤ (1 - 1 / 10) * φ (5 + 2) + 1 / 10 * φ (10 - 4) :=
  ⟨fun H => absurd ((pause_counted_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1 H).1 (by norm_num),
    (pause_counted_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 ⟨by norm_num, by norm_num⟩⟩

example : ∀ φ, Chooser φ → 1 * (φ 8 - φ (8 - 2)) ≤ ∑ j : Fin 2, 3 / 4 * (φ (![10, 7] j) - φ (![10, 7] j - 4)) :=
  many_spared_counted (J := univ) (w := fun _ => 3 / 4) (y := ![10, 7]) (t := fun _ => 4) (by norm_num)
    (fun _ _ => by norm_num) (fun _ _ => by norm_num) (by
      have : (univ.filter fun j : Fin 2 => (![10, 7] j : ℝ) - 4 ≤ 8 - 2) = univ := by
        ext j; fin_cases j <;> norm_num
      rw [this, Fin.sum_univ_two]; norm_num)

example : (∀ φ, Chooser φ → φ 10 + (1 - 1 / 2) * φ 10 + 1 / 2 * φ (10 - 10) ≤ φ (10 - 3) + φ (10 - 2)) ∧
    (¬ ∀ φ, Chooser φ → φ 10 + (1 - 1 / 2) * φ 10 + 1 / 2 * φ (10 - 10) ≤ φ (10 - 4) + φ (10 - 3)) ∧
    ¬ ∀ φ, Chooser φ → φ 2 + (1 - 1 / 2) * φ 10 + 1 / 2 * φ (10 - 10) ≤ φ (2 - 2) + φ (10 - 0) := by
  refine ⟨(early_both_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl).2 (by norm_num),
    fun H => absurd ((early_both_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl).1 H)
      (by norm_num), fun H => ?_⟩
  have := H _ (chooser_min 2)
  norm_num at this

example : ∀ φ, Chooser φ → (1 / 10 : ℝ) * ∑ j : Fin 2, (![9 / 10, 1 / 10] : Fin 2 → ℝ) j *
      (φ 60 - φ (60 - (![1, 20] : Fin 2 → ℝ) j)) ≤
    (1 - 1 / 10) * (φ (30 + 25) - φ 30) :=
  (pause_victims_iff (J := univ) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro j _; fin_cases j <;> norm_num) (by intro j _; fin_cases j <;> norm_num)
    (by intro j _; fin_cases j <;> norm_num)).2 (by rw [Fin.sum_univ_two]; norm_num)

example : ∀ φ, Chooser φ → ∑ i : Fin 2, 1 * (φ ((![12, 9] : Fin 2 → ℝ) i) -
      φ ((![12, 9] : Fin 2 → ℝ) i - (![2, 1] : Fin 2 → ℝ) i)) ≤
    ∑ j : Fin 2, 1 * (φ ((![8, 6] : Fin 2 → ℝ) j) - φ ((![8, 6] : Fin 2 → ℝ) j - (![1, 3] : Fin 2 → ℝ) j)) :=
  (many_for_many_iff (I := univ) (J := univ) (w := fun _ => 1) (v := fun _ => 1) (fun _ _ => zero_le_one)
    (by intro j _; fin_cases j <;> norm_num) (fun _ _ => zero_le_one) (by intro j _; fin_cases j <;> norm_num)
    (by intro i _ j _; fin_cases i <;> fin_cases j <;> norm_num)).2 (by simp only [Fin.sum_univ_two]; norm_num)

example (x : ℝ) : ∀ φ, Chooser φ → 1 / 2 * (φ x - φ (x - 1)) ≤ 1 / 40 * (φ x - φ (x - 32)) :=
  (LossForLoss.loss_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 ⟨by linarith, by norm_num, by
    ring_nf; norm_num⟩

example : ¬ ∀ φ, Chooser φ → φ 0 + 2 * φ (0 + 1) ≤ φ 2 + 2 * φ 0 := fun H => by
  have := H _ (chooser_min 1)
  norm_num at this

def killTab (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ :=
  if b = 4 then 5 else if b = 0 then (if l then 5 else if s = 0 then -6 else 5) else (if l then 6 else 9)

example (compt : Fin 3 → Fin 5 → Prop) (t : ℝ) :
    true ∈ OrderOfDecision (SmallTable.mk killTab) id {true, false} compt t ∧
      ¬ SufferingTest (SmallTable.mk killTab) id {true, false} false := by
  refine kept_without_suffering (C := SmallTable.mk killTab) (P := DeeperHarm.exP) (a := true) (b := false) (θ := 0)
    (fun s b h => ?_) ⟨(0, 0), by simp [DeeperHarm.exP], ?_, ?_⟩ ?_ (fun s b => ?_) ⟨(0 : Fin 3), (0 : Fin 5), ?_⟩
  · have hb : b = 4 := by simpa [DeeperHarm.exP] using h
    subst hb; show killTab false s 4 = killTab true s 4; norm_num [killTab]
  · show killTab false 0 0 < killTab true 0 0; norm_num [killTab]
  · show killTab false 0 0 < 0; norm_num [killTab]
  · rintro ⟨s, b⟩ - -
    show 0 ≤ killTab true s b
    unfold killTab; split_ifs <;> first | (norm_num; done) | simp_all
  · rw [SmallTable.negS_eq, SmallTable.negS_eq]
    show min (killTab false s b) 0 ≤ min (killTab true s b) 0
    unfold killTab; split_ifs <;> first | (norm_num; done) | simp_all
  · rw [SmallTable.negS_eq, SmallTable.negS_eq]
    show min (killTab false 0 0) 0 < min (killTab true 0 0) 0
    norm_num [killTab]

example (compt : Fin 3 → Fin 5 → Prop) (t : ℝ) :
    true ∈ OrderOfDecision (SmallTable.mk DeeperHarm.exTab) id {true, false} compt t :=
  kept_of_losers (C := SmallTable.mk DeeperHarm.exTab) (P := DeeperHarm.exP) (A := id) DeeperHarm.exTab_same
    DeeperHarm.exTab_sameS
    ⟨(0, 0), by simp [DeeperHarm.exP], (DeeperHarm.exTab_low (0, 0) (by simp [DeeperHarm.exP])).1, fun q hq _ =>
      (DeeperHarm.exTab_low q hq).1⟩
    ⟨(0, 0), by simp [DeeperHarm.exP], DeeperHarm.exTab_deep (0, 0) (by simp [DeeperHarm.exP]), fun q hq _ =>
      DeeperHarm.exTab_deep q hq⟩ (fun _ _ => trivial) fun _ => SmallTable.rights _

end Lex.CountedLosses
