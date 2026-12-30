import Lex.BareReform

namespace Lex.BareTaxByClass

open Finset Contract Filter FiniteLots BareAnyTwo BareReform

variable {W : World} {C : Contract W} {S : Finset W.Being} {l l' : C.Law}

noncomputable def slope (k lo hi : ℝ) : ℝ := if lo < hi then (min hi k - min lo k) / (hi - lo) else if lo ≤ k then 1 else 0

theorem min_sub_le {k p q : ℝ} (h : p ≤ q) : min q k - min p k ≤ q - p := by
  rcases le_total p k with h1 | h1
  · rw [min_eq_left h1]; linarith [min_le_left q k]
  · rw [min_eq_right h1, min_eq_right (h1.trans h)]; linarith

theorem slope_nonneg (k : ℝ) {lo hi : ℝ} : 0 ≤ slope k lo hi := by
  unfold slope
  split_ifs with h1 h2
  · exact div_nonneg (sub_nonneg.2 (min_le_min_right k h1.le)) (sub_pos.2 h1).le
  · exact zero_le_one
  · exact le_rfl

theorem slope_up (k : ℝ) {lo hi p q : ℝ} (hpq : p ≤ q) (hp : p ≤ lo) (hq : q ≤ hi) :
    slope k lo hi * (q - p) ≤ min q k - min p k := by
  unfold slope
  split_ifs with h1 h2
  · rw [div_mul_eq_mul_div, div_le_iff₀ (sub_pos.2 h1)]
    linarith [Chooser.secant_le' (chooser_min k) hpq h1.le hp hq]
  · have : q ≤ k := (hq.trans (not_lt.1 h1)).trans h2
    rw [min_eq_left this, min_eq_left (hpq.trans this)]; linarith
  · rw [zero_mul]; exact sub_nonneg.2 (min_le_min_right k hpq)

theorem slope_down (k : ℝ) {lo hi p q : ℝ} (hpq : p ≤ q) (hp : lo ≤ p) (hq : hi ≤ q) :
    min q k - min p k ≤ slope k lo hi * (q - p) := by
  unfold slope
  split_ifs with h1 h2
  · rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.2 h1)]
    linarith [Chooser.secant_le' (chooser_min k) h1.le hpq hp hq]
  · rw [one_mul]; exact min_sub_le hpq
  · have : k ≤ p := (not_le.1 h2).le.trans hp
    rw [min_eq_right this, min_eq_right (this.trans hpq)]; simp

theorem slope_anti (k : ℝ) {lo hi lo' hi' : ℝ} (h1 : lo ≤ lo') (h2 : hi ≤ hi') (h : lo ≤ hi) :
    slope k lo' hi' ≤ slope k lo hi := by
  rcases h.eq_or_lt with rfl | hlt
  · rcases le_or_gt lo k with hk | hk
    · have e : slope k lo lo = 1 := by unfold slope; rw [ite_eq_right (lt_irrefl _), ite_eq_left hk]
      rw [e]; unfold slope
      split_ifs with h3 h4
      · rw [div_le_one (sub_pos.2 h3)]; exact min_sub_le h3.le
      · exact le_rfl
      · exact zero_le_one
    · have e : slope k lo' hi' = 0 := by
        unfold slope
        split_ifs with h3 h4
        · rw [min_eq_right (hk.le.trans h2), min_eq_right (hk.le.trans h1)]; simp
        · exact absurd (hk.trans_le h1) (not_lt.2 h4)
        · rfl
      rw [e]; exact slope_nonneg k
  · by_cases h3 : lo' < hi'
    · unfold slope
      rw [ite_eq_left h3, ite_eq_left hlt, div_le_div_iff₀ (sub_pos.2 h3) (sub_pos.2 hlt)]
      linarith [Chooser.secant_le' (chooser_min k) hlt.le h3.le h1 h2]
    · by_cases h4 : lo' ≤ k
      · have h5 : hi ≤ k := (h2.trans (not_lt.1 h3)).trans h4
        have e : slope k lo hi = 1 := by
          unfold slope
          rw [ite_eq_left hlt, min_eq_left h5, min_eq_left (hlt.le.trans h5), div_self (sub_pos.2 hlt).ne']
        rw [e]; unfold slope; rw [ite_eq_right h3, ite_eq_left h4]
      · have e : slope k lo' hi' = 0 := by unfold slope; rw [ite_eq_right h3, ite_eq_right h4]
        rw [e]; exact slope_nonneg k

theorem running {σ t g : ℕ → ℝ} (hσ : Antitone σ) (h0 : ∀ n, 0 ≤ σ n)
    (h : ∀ n, ∑ m ∈ range (n + 1), t m ≤ ∑ m ∈ range (n + 1), g m) (N : ℕ) :
    ∑ m ∈ range N, σ m * t m ≤ ∑ m ∈ range N, σ m * g m := by
  have h' : ∀ n, 0 ≤ ∑ m ∈ range n, (g m - t m) := fun n => by
    cases n with
    | zero => simp
    | succ n => rw [Finset.sum_sub_distrib]; linarith [h n]
  have key : ∀ N, σ N * ∑ m ∈ range N, (g m - t m) ≤ ∑ m ∈ range N, σ m * (g m - t m) := fun N => by
    induction N with
    | zero => simp
    | succ N ih =>
      have h2 := mul_le_mul_of_nonneg_right (hσ (Nat.le_succ N)) (h' (N + 1))
      rw [Finset.sum_range_succ] at h2 ⊢
      rw [Finset.sum_range_succ]
      have h3 : σ N * (∑ m ∈ range N, (g m - t m) + (g N - t N)) = σ N * ∑ m ∈ range N, (g m - t m) + σ N * (g N - t N) := by ring
      linarith
  have h1 := (mul_nonneg (h0 N) (h' N)).trans (key N)
  have e : ∑ m ∈ range N, σ m * (g m - t m) = ∑ m ∈ range N, σ m * g m - ∑ m ∈ range N, σ m * t m := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun m _ => by ring
  linarith

section Tables

variable {K : Type*} [DecidableEq K]

noncomputable def paid (C : Contract W) (S : Finset W.Being) (ρ : C.State → W.Being → K) (r u : C.State → W.Being → ℝ) (n : K) : ℝ :=
  ∑ i ∈ C.states ×ˢ S with ρ i.1 i.2 = n, C.prob i.1 * C.chance i.2 * (r i.1 i.2 - u i.1 i.2)

noncomputable def spared (C : Contract W) (S : Finset W.Being) (κ : W.Being → K) (γ : C.State → W.Being → K)
    (v a r : C.State → W.Being → ℝ) (n : K) : ℝ :=
  ∑ x ∈ S with κ x = n, C.chance x * own C a v x +
    ∑ i ∈ C.states ×ˢ S with γ i.1 i.2 = n, C.prob i.1 * C.chance i.2 * (r i.1 i.2 - a i.1 i.2)

theorem fiber {A : Type*} {P : Finset A} {b : A → K} {T : Finset K} (hT : ∀ j ∈ P, b j ∈ T) (σ : K → ℝ) (g : A → ℝ) :
    ∑ j ∈ P, σ (b j) * g j = ∑ n ∈ T, σ n * ∑ j ∈ P with b j = n, g j := by
  rw [← Finset.sum_fiberwise_of_maps_to hT]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.1 hj).2]

variable {lo hi : K → ℝ} {κ : W.Being → K} {γ ρ : C.State → W.Being → K} {v a r u : C.State → W.Being → ℝ}

def Within (C : Contract W) (S : Finset W.Being) (lo hi : K → ℝ) (κ : W.Being → K) (γ ρ : C.State → W.Being → K)
    (v a r u : C.State → W.Being → ℝ) : Prop :=
  (∀ x ∈ S, Move C (lo (κ x)) (hi (κ x)) a v x) ∧
    (∀ s, ∀ x ∈ S, a s x ≤ r s x ∧ (a s x < r s x → a s x ≤ lo (γ s x) ∧ r s x ≤ hi (γ s x))) ∧
      ∀ s, ∀ x ∈ S, u s x ≤ r s x ∧ (u s x < r s x → lo (ρ s x) ≤ u s x ∧ hi (ρ s x) ≤ r s x)

theorem seen_ge (h : Within C S lo hi κ γ ρ v a r u) {T : Finset K}
    (hT : ∀ x ∈ S, κ x ∈ T ∧ ∀ s, γ s x ∈ T ∧ ρ s x ∈ T) (k : ℝ) :
    ∑ n ∈ T, slope k (lo n) (hi n) * spared C S κ γ v a r n - ∑ n ∈ T, slope k (lo n) (hi n) * paid C S ρ r u n ≤
      ∑ i ∈ C.states ×ˢ S, C.prob i.1 * C.chance i.2 * (min (u i.1 i.2) k - min (v i.1 i.2) k) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hw : ∀ i : C.State × W.Being, 0 ≤ C.prob i.1 * C.chance i.2 := fun i => (C.weight_pos i.1 i.2).le
  have A : ∑ x ∈ S, slope k (lo (κ x)) (hi (κ x)) * (C.chance x * own C a v x) ≤
      ∑ i ∈ C.states ×ˢ S, C.prob i.1 * C.chance i.2 * (min (a i.1 i.2) k - min (v i.1 i.2) k) := by
    rw [Finset.sum_product_right]
    refine Finset.sum_le_sum fun x hx => ?_
    have := mul_le_mul_of_nonneg_left ((h1 x hx).own_le (φ := fun y => min y k) (k := slope k (lo (κ x)) (hi (κ x)))
      (fun p q hpq hp hq => slope_up k hpq hp hq) fun p q hpq hp hq => slope_down k hpq hp hq) (C.chance_pos x).le
    have e : ∑ s ∈ C.states, C.prob s * C.chance x * (min (a s x) k - min (v s x) k) =
        C.chance x * ∑ s ∈ C.states, C.prob s * (min (a s x) k - min (v s x) k) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
    rw [e]; linarith
  have B : ∑ i ∈ C.states ×ˢ S, slope k (lo (γ i.1 i.2)) (hi (γ i.1 i.2)) * (C.prob i.1 * C.chance i.2 * (r i.1 i.2 - a i.1 i.2)) ≤
      ∑ i ∈ C.states ×ˢ S, C.prob i.1 * C.chance i.2 * (min (r i.1 i.2) k - min (a i.1 i.2) k) := by
    refine Finset.sum_le_sum fun i hi' => ?_
    obtain ⟨g1, g2⟩ := h2 i.1 i.2 (Finset.mem_product.1 hi').2
    have : slope k (lo (γ i.1 i.2)) (hi (γ i.1 i.2)) * (r i.1 i.2 - a i.1 i.2) ≤ min (r i.1 i.2) k - min (a i.1 i.2) k := by
      rcases g1.eq_or_lt with e | hlt
      · rw [e]; simp
      · exact slope_up k g1 (g2 hlt).1 (g2 hlt).2
    have := mul_le_mul_of_nonneg_left this (hw i)
    linarith
  have D : ∑ i ∈ C.states ×ˢ S, C.prob i.1 * C.chance i.2 * (min (r i.1 i.2) k - min (u i.1 i.2) k) ≤
      ∑ i ∈ C.states ×ˢ S, slope k (lo (ρ i.1 i.2)) (hi (ρ i.1 i.2)) * (C.prob i.1 * C.chance i.2 * (r i.1 i.2 - u i.1 i.2)) := by
    refine Finset.sum_le_sum fun i hi' => ?_
    obtain ⟨g1, g2⟩ := h3 i.1 i.2 (Finset.mem_product.1 hi').2
    have : min (r i.1 i.2) k - min (u i.1 i.2) k ≤ slope k (lo (ρ i.1 i.2)) (hi (ρ i.1 i.2)) * (r i.1 i.2 - u i.1 i.2) := by
      rcases g1.eq_or_lt with e | hlt
      · rw [e]; simp
      · exact slope_down k g1 (g2 hlt).1 (g2 hlt).2
    have := mul_le_mul_of_nonneg_left this (hw i)
    linarith
  rw [fiber (fun x hx => (hT x hx).1) (fun n => slope k (lo n) (hi n))] at A
  rw [fiber (fun i hi' => ((hT i.2 (Finset.mem_product.1 hi').2).2 i.1).1) (fun n => slope k (lo n) (hi n))] at B
  rw [fiber (fun i hi' => ((hT i.2 (Finset.mem_product.1 hi').2).2 i.1).2) (fun n => slope k (lo n) (hi n))] at D
  have e1 : ∑ n ∈ T, slope k (lo n) (hi n) * spared C S κ γ v a r n =
      ∑ n ∈ T, slope k (lo n) (hi n) * ∑ x ∈ S with κ x = n, C.chance x * own C a v x +
        ∑ n ∈ T, slope k (lo n) (hi n) * ∑ i ∈ C.states ×ˢ S with γ i.1 i.2 = n, C.prob i.1 * C.chance i.2 * (r i.1 i.2 - a i.1 i.2) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun n _ => by unfold spared; ring
  have e2 : ∑ i ∈ C.states ×ˢ S, C.prob i.1 * C.chance i.2 * (min (u i.1 i.2) k - min (v i.1 i.2) k) =
      ∑ i ∈ C.states ×ˢ S, C.prob i.1 * C.chance i.2 * (min (a i.1 i.2) k - min (v i.1 i.2) k) +
        ∑ i ∈ C.states ×ˢ S, C.prob i.1 * C.chance i.2 * (min (r i.1 i.2) k - min (a i.1 i.2) k) -
          ∑ i ∈ C.states ×ˢ S, C.prob i.1 * C.chance i.2 * (min (r i.1 i.2) k - min (u i.1 i.2) k) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  have e3 : ∑ n ∈ T, slope k (lo n) (hi n) * paid C S ρ r u n = ∑ n ∈ T, slope k (lo n) (hi n) *
      ∑ i ∈ C.states ×ˢ S with ρ i.1 i.2 = n, C.prob i.1 * C.chance i.2 * (r i.1 i.2 - u i.1 i.2) := rfl
  rw [e1, e2, e3]; linarith

theorem total {T : Finset K} (hT : ∀ x ∈ S, κ x ∈ T ∧ ∀ s, γ s x ∈ T ∧ ρ s x ∈ T) :
    ∑ n ∈ T, spared C S κ γ v a r n - ∑ n ∈ T, paid C S ρ r u n = net C S u v := by
  have f : ∀ {A : Type _} {P : Finset A} {b : A → K} (_ : ∀ j ∈ P, b j ∈ T) (g : A → ℝ),
      ∑ n ∈ T, ∑ j ∈ P with b j = n, g j = ∑ j ∈ P, g j := fun h g => Finset.sum_fiberwise_of_maps_to h g
  unfold spared paid
  rw [Finset.sum_add_distrib, f (fun x hx => (hT x hx).1), f fun i hi' => ((hT i.2 (Finset.mem_product.1 hi').2).2 i.1).1,
    Finset.sum_fiberwise_of_maps_to fun i hi' => ((hT i.2 (Finset.mem_product.1 hi').2).2 i.1).2, ← net_eq_sum]
  unfold net
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem exists_classes (κ : W.Being → K) (γ ρ : C.State → W.Being → K) :
    ∃ T : Finset K, ∀ x ∈ S, κ x ∈ T ∧ ∀ s ∈ C.states, γ s x ∈ T ∧ ρ s x ∈ T := by
  classical
  refine ⟨S.image κ ∪ (C.states ×ˢ S).image (fun i => γ i.1 i.2) ∪ (C.states ×ˢ S).image (fun i => ρ i.1 i.2), fun x hx =>
    ⟨?_, fun s hs => ⟨?_, ?_⟩⟩⟩
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem κ hx))
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(s, x), Finset.mem_product.2 ⟨hs, hx⟩, rfl⟩))
  · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨(s, x), Finset.mem_product.2 ⟨hs, hx⟩, rfl⟩)

theorem prefersP_of_seen (ho : ∀ s x, x ∉ S → v s x ≤ u s x)
    (h : ∀ k, 0 ≤ ∑ i ∈ C.states ×ˢ S, C.prob i.1 * C.chance i.2 * (min (u i.1 i.2) k - min (v i.1 i.2) k)) : PrefersP C u v := by
  classical
  let u' : C.State → W.Being → ℝ := fun s x => if x ∈ S then u s x else v s x
  have h1 : PrefersP C u' v := (prefersP_iff_caps (S := S) fun s x hx => ite_eq_right hx).2 fun k => by
    have := h k
    have e : ∑ i ∈ C.states ×ˢ S, C.prob i.1 * C.chance i.2 * min (u' i.1 i.2) k =
        ∑ i ∈ C.states ×ˢ S, C.prob i.1 * C.chance i.2 * min (u i.1 i.2) k :=
      Finset.sum_congr rfl fun i hi' => by rw [show u' i.1 i.2 = u i.1 i.2 from ite_eq_left (Finset.mem_product.1 hi').2]
    rw [e, ← sub_nonneg, ← Finset.sum_sub_distrib]
    refine this.trans_eq (Finset.sum_congr rfl fun i _ => by ring)
  refine h1.mono fun T hT φ hφ => (hT φ hφ).trans (valueP_le_of_le (fun s x => ?_) hφ T)
  show (if x ∈ S then u s x else v s x) ≤ u s x
  split_ifs with hx
  · exact le_rfl
  · exact ho s x hx

theorem strict_of_seen (ho : ∀ s x, x ∉ S → v s x ≤ u s x) {φ : ℝ → ℝ} (hφ : Chooser φ)
    (h : 0 < ∑ i ∈ C.states ×ˢ S, C.prob i.1 * C.chance i.2 * (φ (u i.1 i.2) - φ (v i.1 i.2))) :
    ∀ᶠ T in atTop, valueP C T φ v < valueP C T φ u := by
  classical
  filter_upwards [(Filter.eventually_all_finset S).2 fun c _ => eventually_ge_atTop (W.gen c)] with T hT
  have e := valueP_sub_eq (C := C) (u := u) (v := v) T φ
  have h1 : ∑ x ∈ S, C.chance x * ∑ s ∈ C.states, C.prob s * (φ (u s x) - φ (v s x)) ≤ valueP C T φ u - valueP C T φ v := by
    rw [e]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun c hc => W.mem_upto.2 (hT c hc)) fun x _ hx =>
      mul_nonneg (C.chance_pos x).le (Finset.sum_nonneg fun s _ => mul_nonneg (C.prob_pos s).le (sub_nonneg.2 (hφ.1 (ho s x hx))))
  have h2 : ∑ x ∈ S, C.chance x * ∑ s ∈ C.states, C.prob s * (φ (u s x) - φ (v s x)) =
      ∑ i ∈ C.states ×ˢ S, C.prob i.1 * C.chance i.2 * (φ (u i.1 i.2) - φ (v i.1 i.2)) := by
    rw [Finset.sum_product_right]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
  linarith

def Gains (C : Contract W) (S : Finset W.Being) (v r u : C.State → W.Being → ℝ) : Prop :=
  0 < net C S u v ∨ ∃ m, (∀ s, ∀ x ∈ S, u s x < r s x → m ≤ u s x) ∧
    0 < ∑ i ∈ C.states ×ˢ S, C.prob i.1 * C.chance i.2 * (min (r i.1 i.2) m - min (v i.1 i.2) m)

theorem Gains.strict (h : Gains C S v r u) (h3 : ∀ s, ∀ x ∈ S, u s x ≤ r s x) (ho : ∀ s x, x ∉ S → v s x ≤ u s x) :
    ∃ φ, Chooser φ ∧ ∀ᶠ T in atTop, valueP C T φ v < valueP C T φ u := by
  rcases h with h | ⟨m, h1, h2⟩
  · exact ⟨id, chooser_id, strict_of_seen ho chooser_id h⟩
  · refine ⟨_, chooser_min m, strict_of_seen ho (chooser_min m) (h2.trans_eq (Finset.sum_congr rfl fun i hi' => ?_))⟩
    have hx := (Finset.mem_product.1 hi').2
    rcases (h3 i.1 i.2 hx).eq_or_lt with e | hlt
    · rw [e]
    · have := h1 i.1 i.2 hx hlt
      rw [min_eq_right this, min_eq_right (this.trans hlt.le)]

end Tables

section Ordered

variable {lo hi : ℕ → ℝ} {κ : W.Being → ℕ} {γ ρ : C.State → W.Being → ℕ} {v a r u : C.State → W.Being → ℝ}

theorem prefersP_of_classes (hlo : Monotone lo) (hhi : Monotone hi) (hle : ∀ n, lo n ≤ hi n) (ho : ∀ s x, x ∉ S → v s x ≤ u s x)
    (h : Within C S lo hi κ γ ρ v a r u)
    (hc : ∀ n, ∑ m ∈ range (n + 1), paid C S ρ r u m ≤ ∑ m ∈ range (n + 1), spared C S κ γ v a r m) : PrefersP C u v := by
  refine prefersP_of_seen ho fun k => ?_
  obtain ⟨T, hT⟩ := exists_classes (C := C) (S := S) κ γ ρ
  have hN : ∀ x ∈ S, κ x ∈ range (T.sup id + 1) ∧ ∀ s, γ s x ∈ range (T.sup id + 1) ∧ ρ s x ∈ range (T.sup id + 1) := fun x hx => by
    have g : ∀ n ∈ T, n ∈ range (T.sup id + 1) := fun n hn => Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn))
    exact ⟨g _ (hT x hx).1, fun s => ⟨g _ ((hT x hx).2 s (C.mem_states s)).1, g _ ((hT x hx).2 s (C.mem_states s)).2⟩⟩
  have := running (σ := fun n => slope k (lo n) (hi n)) (fun m n hmn => slope_anti k (hlo hmn) (hhi hmn) (hle m)) (fun n => slope_nonneg k) hc
    (T.sup id + 1)
  linarith [seen_ge h hN k]

theorem prefers_of_classes (hlo : Monotone lo) (hhi : Monotone hi) (hle : ∀ n, lo n ≤ hi n)
    (ho : ∀ s x, x ∉ S → C.welfare l s x ≤ C.welfare l' s x) (h : Within C S lo hi κ γ ρ (C.welfare l) a r (C.welfare l'))
    (hc : ∀ n, ∑ m ∈ range (n + 1), paid C S ρ r (C.welfare l') m ≤ ∑ m ∈ range (n + 1), spared C S κ γ (C.welfare l) a r m) :
    C.Prefers l' l := prefersP_of_classes hlo hhi hle ho h hc

theorem superior_of_classes (hlo : Monotone lo) (hhi : Monotone hi) (hle : ∀ n, lo n ≤ hi n)
    (ho : ∀ s x, x ∉ S → C.welfare l s x ≤ C.welfare l' s x) (h : Within C S lo hi κ γ ρ (C.welfare l) a r (C.welfare l'))
    (hc : ∀ n, ∑ m ∈ range (n + 1), paid C S ρ r (C.welfare l') m ≤ ∑ m ∈ range (n + 1), spared C S κ γ (C.welfare l) a r m)
    (hs : Gains C S (C.welfare l) r (C.welfare l')) : C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) :=
  have hS : C.Superior l' l := ⟨prefers_of_classes hlo hhi hle ho h hc, hs.strict (fun s x hx => (h.2.2 s x hx).1) ho⟩
  ⟨hS, fun hf => not_justified_of_superior hf hS⟩

end Ordered

section Apart

variable {K : Type*} [DecidableEq K] {lo hi : K → ℝ} {κ : W.Being → K} {γ ρ : C.State → W.Being → K} {v a r u : C.State → W.Being → ℝ}

theorem prefersP_of_each_class (ho : ∀ s x, x ∉ S → v s x ≤ u s x) (h : Within C S lo hi κ γ ρ v a r u)
    (hc : ∀ n, paid C S ρ r u n ≤ spared C S κ γ v a r n) : PrefersP C u v := by
  refine prefersP_of_seen ho fun k => ?_
  obtain ⟨T, hT⟩ := exists_classes (C := C) (S := S) κ γ ρ
  have := Finset.sum_le_sum fun n (_ : n ∈ T) => mul_le_mul_of_nonneg_left (hc n) (slope_nonneg k (lo := lo n) (hi := hi n))
  linarith [seen_ge h (fun x hx => ⟨(hT x hx).1, fun s => (hT x hx).2 s (C.mem_states s)⟩) k]

theorem superior_of_each_class (ho : ∀ s x, x ∉ S → C.welfare l s x ≤ C.welfare l' s x)
    (h : Within C S lo hi κ γ ρ (C.welfare l) a r (C.welfare l'))
    (hc : ∀ n, paid C S ρ r (C.welfare l') n ≤ spared C S κ γ (C.welfare l) a r n)
    (hs : Gains C S (C.welfare l) r (C.welfare l')) : C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) :=
  have hS : C.Superior l' l := ⟨prefersP_of_each_class ho h hc, hs.strict (fun s x hx => (h.2.2 s x hx).1) ho⟩
  ⟨hS, fun hf => not_justified_of_superior hf hS⟩

theorem key_iff (ho : ∀ s x, x ∉ S → C.welfare l' s x = C.welfare l s x) (h : Within C S lo hi κ γ ρ (C.welfare l) a r (C.welfare l'))
    {T : Finset K} (hT : ∀ x ∈ S, κ x ∈ T ∧ ∀ s, γ s x ∈ T ∧ ρ s x ∈ T) {B G : ℝ} (hG : 0 < G)
    (hB : ∑ n ∈ T, paid C S ρ r (C.welfare l') n = B) (hG' : ∑ n ∈ T, spared C S κ γ (C.welfare l) a r n = G)
    (hpos : ∀ n, 0 ≤ spared C S κ γ (C.welfare l) a r n)
    (hkey : ∀ n, paid C S ρ r (C.welfare l') n = B * (spared C S κ γ (C.welfare l) a r n / G)) : C.Prefers l' l ↔ B ≤ G := by
  refine ⟨fun hp => ?_, fun hle => prefersP_of_each_class (fun s x hx => (ho s x hx).ge) h fun n => ?_⟩
  · have := net_nonneg_of_prefersP (S := S) ho hp
    rw [← total (κ := κ) (γ := γ) (ρ := ρ) (a := a) (r := r) hT, hB, hG'] at this
    linarith
  · rw [hkey n, ← mul_div_assoc, div_le_iff₀ hG]
    linarith [mul_le_mul_of_nonneg_right hle (hpos n)]

end Apart

end Lex.BareTaxByClass

#print axioms Lex.BareTaxByClass.superior_of_classes
#print axioms Lex.BareTaxByClass.prefers_of_classes
#print axioms Lex.BareTaxByClass.superior_of_each_class
#print axioms Lex.BareTaxByClass.key_iff
