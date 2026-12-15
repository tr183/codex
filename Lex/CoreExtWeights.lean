import Lex.Bridges
import Lex.CopiesPair

open Finset Filter

namespace Lex.CoreExtWeights

section Residence

open Classical

variable {W : World} (C : Contract W)

noncomputable def lweight (E : Finset W.Being) (L : W.Lineage) : ℝ :=
  ∑ b ∈ E.filter (fun b => W.lineage b = L), C.chance b

variable {C}

theorem filter_sub_lineage (E : Finset W.Being) (L : W.Lineage) :
    E.filter (fun b => W.lineage b = L) ⊆ (W.finite_lineage L).toFinset := fun b hb =>
  (Set.Finite.mem_toFinset _).2 (Finset.mem_filter.1 hb).2

theorem lweight_le (E : Finset W.Being) (L : W.Lineage) : lweight C E L ≤ C.standing L := by
  rw [← C.standing_split L]
  exact Finset.sum_le_sum_of_subset_of_nonneg (filter_sub_lineage E L) fun b _ _ => (C.chance_pos b).le

theorem lweight_eq_of_all {E : Finset W.Being} {L : W.Lineage} (h : ∀ b, W.lineage b = L → b ∈ E) :
    lweight C E L = C.standing L := by
  rw [← C.standing_split L, lweight]
  refine Finset.sum_congr (Finset.ext fun b => ?_) fun _ _ => rfl
  rw [Finset.mem_filter, Set.Finite.mem_toFinset]
  exact ⟨fun hb => hb.2, fun hb => ⟨h b hb, hb⟩⟩

theorem lweight_lt_of_absent {E : Finset W.Being} {b₀ : W.Being} (hb₀ : b₀ ∉ E) :
    lweight C E (W.lineage b₀) < C.standing (W.lineage b₀) := by
  rw [← C.standing_split, lweight]
  refine Finset.sum_lt_sum_of_subset (filter_sub_lineage E _) ((Set.Finite.mem_toFinset _).2 rfl)
    (fun h => hb₀ (Finset.mem_filter.1 h).1) (C.chance_pos b₀) fun b _ _ => (C.chance_pos b).le

theorem lweight_sum_le {ι : Type*} (I : Finset ι) (E : ι → Finset W.Being)
    (hd : (I : Set ι).PairwiseDisjoint E) (L : W.Lineage) : ∑ i ∈ I, lweight C (E i) L ≤ C.standing L := by
  have hd' : (I : Set ι).PairwiseDisjoint (fun i => (E i).filter (fun b => W.lineage b = L)) :=
    fun i hi j hj hij => Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (hd hi hj hij)
  unfold lweight
  rw [← Finset.sum_biUnion hd', ← C.standing_split L]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun b hb => ?_) fun b _ _ => (C.chance_pos b).le
  obtain ⟨i, _, hb⟩ := Finset.mem_biUnion.1 hb
  exact filter_sub_lineage (E i) L hb

theorem lweight_eq_card (E : Finset W.Being) (b : W.Being) :
    lweight C E (W.lineage b) = ((E.filter (fun c => W.lineage c = W.lineage b)).card : ℝ) * C.chance b := by
  rw [lweight, Finset.sum_congr rfl fun c hc => C.copies_equal c b (Finset.mem_filter.1 hc).2, Finset.sum_const,
    nsmul_eq_mul]

theorem lweight_le_individual (E : Finset W.Being) {b h : W.Being} (hb : W.kind b ≠ .animal)
    (hh : W.kind h ≠ .animal) : lweight C E (W.lineage b) ≤ C.standing (W.lineage h) :=
  (lweight_le E _).trans (C.persons_equal b h hb hh).le

end Residence

theorem copy_weight_le {m k : ℕ} (hk : 0 < k) (hm : m ≤ k) {σ : ℝ} (hσ : 0 ≤ σ) : (m : ℝ) * (σ / k) ≤ σ := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hm' : (m : ℝ) ≤ k := by exact_mod_cast hm
  rw [mul_div_assoc', div_le_iff₀ hk']
  nlinarith

theorem copy_weight_mono {m k : ℕ} (j : ℕ) (hk : 0 < k) (hm : m ≤ k) {σ : ℝ} (hσ : 0 ≤ σ) :
    (m : ℝ) * (σ / k) ≤ ((m + j : ℕ) : ℝ) * (σ / ((k + j : ℕ) : ℝ)) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hkj : (0 : ℝ) < ((k + j : ℕ) : ℝ) := by exact_mod_cast (show 0 < k + j by omega)
  have hm' : (m : ℝ) ≤ k := by exact_mod_cast hm
  rw [mul_div_assoc', mul_div_assoc', div_le_div_iff₀ hk' hkj]
  push_cast
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  nlinarith [mul_le_mul_of_nonneg_left hm' (mul_nonneg hσ hj)]

theorem min_le_min_of_le {a b : ℝ} (t : ℝ) (h : a ≤ b) : min a t ≤ min b t := by
  rw [min_def, min_def]; split_ifs <;> linarith

theorem sub_le_min_sub_min {a b : ℝ} (t : ℝ) (h : a ≤ b) : a - b ≤ min a t - min b t := by
  rw [min_def, min_def]; split_ifs <;> linarith

section Thresholds

theorem rise_eq_repr {ι : Type*} (U : Finset ι) (w x y : ι → ℝ) {φ : ℝ → ℝ} (hφ : Chooser φ) :
    ∃ S : Finset ℝ, ∃ β : ℝ → ℝ, (∀ t, 0 ≤ β t) ∧
      ∑ i ∈ U, w i * (φ (y i) - φ (x i)) =
        ∑ t ∈ S, β t * ∑ i ∈ U, w i * (min (y i) t - min (x i) t) := by
  classical
  set S := U.image x ∪ U.image y
  obtain ⟨c, a, ha, heq, -⟩ := Chooser.chooser_repr φ hφ S
  have hx : ∀ i ∈ U, x i ∈ S := fun i hi => Finset.mem_union_left _ (Finset.mem_image_of_mem x hi)
  have hy : ∀ i ∈ U, y i ∈ S := fun i hi => Finset.mem_union_right _ (Finset.mem_image_of_mem y hi)
  refine ⟨S, fun t => if t ∈ S then a t else 0, fun t => by dsimp only; split_ifs with h; exacts [ha t h, le_rfl], ?_⟩
  calc ∑ i ∈ U, w i * (φ (y i) - φ (x i))
      = ∑ i ∈ U, ∑ t ∈ S, w i * (a t * (min (y i) t - min (x i) t)) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [heq (y i) (hy i hi), heq (x i) (hx i hi), add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun t _ => by ring
    _ = ∑ t ∈ S, ∑ i ∈ U, w i * (a t * (min (y i) t - min (x i) t)) := Finset.sum_comm
    _ = ∑ t ∈ S, (if t ∈ S then a t else 0) * ∑ i ∈ U, w i * (min (y i) t - min (x i) t) := by
        refine Finset.sum_congr rfl fun t ht => ?_
        rw [if_pos ht, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring

theorem rise_nonneg_of_thresholds {ι : Type*} (U : Finset ι) (w x y : ι → ℝ)
    (hT : ∀ t, 0 ≤ ∑ i ∈ U, w i * (min (y i) t - min (x i) t)) {φ : ℝ → ℝ} (hφ : Chooser φ) :
    0 ≤ ∑ i ∈ U, w i * (φ (y i) - φ (x i)) := by
  have h := (Chooser.chooser_le_iff_stopLoss U w y x).2 (fun t => by
    have := hT t
    simp only [mul_sub, Finset.sum_sub_distrib] at this
    linarith) φ hφ
  simp only [mul_sub, Finset.sum_sub_distrib]
  linarith

theorem exists_threshold_pos {ι : Type*} (U : Finset ι) (w x y : ι → ℝ) {φ : ℝ → ℝ} (hφ : Chooser φ)
    (hpos : 0 < ∑ i ∈ U, w i * (φ (y i) - φ (x i))) :
    ∃ t, 0 < ∑ i ∈ U, w i * (min (y i) t - min (x i) t) := by
  simp only [mul_sub, Finset.sum_sub_distrib] at hpos ⊢
  obtain ⟨t, -, ht⟩ := (Chooser.exists_chooser_lt_iff U w y x).1 ⟨φ, hφ, by linarith⟩
  exact ⟨t, by linarith⟩

variable {W : World} {C : Contract W}

noncomputable def thr (C : Contract W) (l l' : C.Law) (G : C.State → Finset W.Being) (t : ℝ) : ℝ :=
  ∑ s ∈ C.states, ∑ b ∈ G s, C.prob s * C.chance b * (min (C.welfare l s b) t - min (C.welfare l' s b) t)

theorem sum_flat (C : Contract W) (G : C.State → Finset W.Being) (f : C.State → W.Being → ℝ) :
    ∑ s ∈ C.states, ∑ b ∈ G s, C.prob s * C.chance b * f s b =
      ∑ x ∈ C.states.sigma G, C.prob x.1 * C.chance x.2 * f x.1 x.2 :=
  Finset.sum_sigma' C.states G (fun s b => C.prob s * C.chance b * f s b)

theorem prefers_iff_thresholds {l l' : C.Law} (G : C.State → Finset W.Being)
    (hout : ∀ s b, b ∉ G s → C.welfare l s b = C.welfare l' s b) :
    C.Prefers l l' ↔ ∀ t, 0 ≤ thr C l l' G t := by
  rw [RetreatRegion.prefers_iff_of_eq (RetreatRegion.value_sub_local_unif G hout)]
  constructor
  · intro h t
    unfold thr
    exact h (fun x => min x t) (chooser_min t)
  · intro h φ hφ
    rw [sum_flat C G (fun s b => φ (C.welfare l s b) - φ (C.welfare l' s b))]
    refine rise_nonneg_of_thresholds _ (fun x : (Σ _ : C.State, W.Being) => C.prob x.1 * C.chance x.2)
      (fun x : (Σ _ : C.State, W.Being) => C.welfare l' x.1 x.2)
      (fun x : (Σ _ : C.State, W.Being) => C.welfare l x.1 x.2) (fun t => ?_) hφ
    have := h t
    rwa [thr, sum_flat C G (fun s b => min (C.welfare l s b) t - min (C.welfare l' s b) t)] at this

theorem superior_iff_thresholds {l l' : C.Law} (G : C.State → Finset W.Being)
    (hout : ∀ s b, b ∉ G s → C.welfare l s b = C.welfare l' s b) :
    C.Superior l l' ↔ (∀ t, 0 ≤ thr C l l' G t) ∧ ∃ t, 0 < thr C l l' G t := by
  refine and_congr (prefers_iff_thresholds G hout) ?_
  rw [RetreatRegion.strict_iff_of_eq (RetreatRegion.value_sub_local G hout)]
  constructor
  · rintro ⟨φ, hφ, hpos⟩
    rw [sum_flat C G (fun s b => φ (C.welfare l s b) - φ (C.welfare l' s b))] at hpos
    obtain ⟨t, ht⟩ := exists_threshold_pos _ (fun x : (Σ _ : C.State, W.Being) => C.prob x.1 * C.chance x.2)
      (fun x : (Σ _ : C.State, W.Being) => C.welfare l' x.1 x.2)
      (fun x : (Σ _ : C.State, W.Being) => C.welfare l x.1 x.2) hφ hpos
    refine ⟨t, ?_⟩
    rwa [thr, sum_flat C G (fun s b => min (C.welfare l s b) t - min (C.welfare l' s b) t)]
  · rintro ⟨t, ht⟩
    exact ⟨_, chooser_min t, ht⟩

open Classical in

theorem group_transfer_prefers_iff {l l' : C.Law} {P R : Finset W.Being} (hPR : Disjoint P R)
    {τ : C.State → W.Being → ℝ} (hτ : ∀ s b, 0 ≤ τ s b)
    (hR : ∀ s, ∀ r ∈ R, C.welfare l s r = C.welfare l' s r + τ s r)
    (hP : ∀ s, ∀ p ∈ P, C.welfare l s p = C.welfare l' s p - τ s p)
    (hout : ∀ s b, b ∉ P ∪ R → C.welfare l s b = C.welfare l' s b)
    (hover : ∀ s s', ∀ r ∈ R, ∀ p ∈ P, C.welfare l s r ≤ C.welfare l s' p) :
    C.Prefers l l' ↔
      0 ≤ ∑ s ∈ C.states, C.prob s * (∑ r ∈ R, C.chance r * τ s r - ∑ p ∈ P, C.chance p * τ s p) := by
  classical

  have hsplit : ∀ (f : C.State → W.Being → ℝ) s, ∑ b ∈ P ∪ R, C.prob s * C.chance b * f s b =
      ∑ b ∈ P, C.prob s * C.chance b * f s b + ∑ b ∈ R, C.prob s * C.chance b * f s b :=
    fun f s => Finset.sum_union hPR
  have hid : ∑ s ∈ C.states, ∑ b ∈ P ∪ R, C.prob s * C.chance b * (C.welfare l s b - C.welfare l' s b) =
      ∑ s ∈ C.states, C.prob s * (∑ r ∈ R, C.chance r * τ s r - ∑ p ∈ P, C.chance p * τ s p) := by
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hsplit (fun s b => C.welfare l s b - C.welfare l' s b) s]
    have eP : ∑ p ∈ P, C.prob s * C.chance p * (C.welfare l s p - C.welfare l' s p) =
        -∑ p ∈ P, C.prob s * (C.chance p * τ s p) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun p hp => by rw [hP s p hp]; ring
    have eR : ∑ r ∈ R, C.prob s * C.chance r * (C.welfare l s r - C.welfare l' s r) =
        ∑ r ∈ R, C.prob s * (C.chance r * τ s r) :=
      Finset.sum_congr rfl fun r hr => by rw [hR s r hr]; ring
    rw [eP, eR, mul_sub, Finset.mul_sum, Finset.mul_sum]
    ring
  rw [prefers_iff_thresholds (fun _ => P ∪ R) hout]
  constructor
  · intro h
    have := (RetreatRegion.prefers_iff_of_eq (RetreatRegion.value_sub_local_unif (fun _ => P ∪ R) hout)).1
      ((prefers_iff_thresholds (fun _ => P ∪ R) hout).2 h) id chooser_id
    simpa only [id_eq, hid] using this
  · intro hnet t
    unfold thr
    by_cases hA : ∀ s, ∀ p ∈ P, t ≤ C.welfare l s p
    ·
      refine Finset.sum_nonneg fun s _ => ?_
      rw [hsplit (fun s b => min (C.welfare l s b) t - min (C.welfare l' s b) t) s]
      refine add_nonneg (Finset.sum_nonneg fun p hp => ?_) (Finset.sum_nonneg fun r hr => ?_)
      · have h1 := hA s p hp
        have h2 : t ≤ C.welfare l' s p := by rw [hP s p hp] at h1; linarith [hτ s p]
        have e : min (C.welfare l s p) t - min (C.welfare l' s p) t = 0 := by
          rw [min_eq_right h1, min_eq_right h2, sub_self]
        exact le_of_eq (by rw [e, mul_zero])
      · refine mul_nonneg (mul_pos (C.prob_pos s) (C.chance_pos r)).le (sub_nonneg.2 ?_)
        exact min_le_min_of_le t (by rw [hR s r hr]; linarith [hτ s r])
    · push_neg at hA
      obtain ⟨s₀, p₀, hp₀, hlt⟩ := hA
      refine le_trans hnet (le_of_eq_of_le hid.symm ?_)
      refine Finset.sum_le_sum fun s _ => ?_
      rw [hsplit (fun s b => min (C.welfare l s b) t - min (C.welfare l' s b) t) s,
        hsplit (fun s b => C.welfare l s b - C.welfare l' s b) s]
      refine add_le_add (Finset.sum_le_sum fun p hp => ?_) (le_of_eq (Finset.sum_congr rfl fun r hr => ?_))
      · refine mul_le_mul_of_nonneg_left ?_ (mul_pos (C.prob_pos s) (C.chance_pos p)).le
        have hle : C.welfare l s p ≤ C.welfare l' s p := by rw [hP s p hp]; linarith [hτ s p]
        exact sub_le_min_sub_min t hle
      · have h1 : C.welfare l s r ≤ t := (hover s s₀ r hr p₀ hp₀).trans hlt.le
        have h2 : C.welfare l' s r ≤ t := by rw [hR s r hr] at h1; linarith [hτ s r]
        rw [min_eq_left h1, min_eq_left h2]

end Thresholds

end Lex.CoreExtWeights
