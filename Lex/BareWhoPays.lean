import Lex.BareRemedy

namespace Lex.BareWhoPays

open Finset Contract Filter FiniteLots BareAnyTwo BareEnds

theorem slope_anti {φ : ℝ → ℝ} (hφ : Chooser φ) {lo hi a b : ℝ} (h : lo < hi) (hab : a < b) (h1 : lo ≤ a) (h2 : hi ≤ b) :
    φ b - φ a ≤ (φ hi - φ lo) / (hi - lo) * (b - a) := by
  have hl : lo < b := h.trans_le h2
  have hb : 0 < b - lo := sub_pos.2 hl
  have hh : 0 < hi - lo := sub_pos.2 h
  have e1 := chord_le hφ hl h1 hab.le
  have e2 := chord_le hφ hl h.le h2
  have e3 : (φ b - φ lo) / (b - lo) * (b - lo) = φ b - φ lo := div_mul_cancel₀ _ hb.ne'
  have e4 : (φ b - φ lo) / (b - lo) ≤ (φ hi - φ lo) / (hi - lo) := by rw [le_div_iff₀ hh]; linarith
  have e5 := mul_le_mul_of_nonneg_right e4 (sub_nonneg.2 hab.le)
  have e6 : (φ b - φ lo) / (b - lo) * (b - a) = (φ b - φ lo) / (b - lo) * (b - lo) - (φ b - φ lo) / (b - lo) * (a - lo) := by ring
  linarith

variable {ι K : Type*} [DecidableEq ι] [DecidableEq K]

theorem guarded_weak {A B : Finset ι} (hd : Disjoint A B) (hA : A.Nonempty) {w x y : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {kd : ι → K} {m D : K → ℝ}
    (hD : ∀ k, 0 < D k) (two : ∀ i ∈ A, y i = m (kd i) ∨ y i = m (kd i) - D (kd i)) (within : ∀ i ∈ A, m (kd i) - D (kd i) ≤ x i ∧ x i ≤ m (kd i))
    (own : ∀ k, ∑ i ∈ A.filter (fun i => kd i = k), w i * y i ≤ ∑ i ∈ A.filter (fun i => kd i = k), w i * x i)
    (pays : ∀ j ∈ B, x j ≤ y j) (levels : ∀ j ∈ B, x j < y j → ∀ i ∈ A, m (kd i) ≤ y j ∧ m (kd i) - D (kd i) ≤ x j)
    (total : ∑ i ∈ A ∪ B, w i * y i ≤ ∑ i ∈ A ∪ B, w i * x i) : Weak (A ∪ B) w x y := by
  intro φ hφ
  set σ : K → ℝ := fun k => (φ (m k) - φ (m k - D k)) / (m k - (m k - D k)) with hσ
  have hlt : ∀ k, m k - D k < m k := fun k => by linarith [hD k]
  have hne : ∀ k, m k - (m k - D k) ≠ 0 := fun k => by rw [sub_sub_cancel]; exact (hD k).ne'
  obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_min_image A (fun i => σ (kd i)) hA
  have h0 : 0 ≤ σ (kd i₀) := slope_nonneg hφ (hlt _)
  have hAi : ∀ i ∈ A, σ (kd i) * (x i - y i) ≤ φ (x i) - φ (y i) := fun i hi => by
    have hx := chord_le hφ (hlt (kd i)) (within i hi).1 (within i hi).2
    have hy : φ (y i) = φ (m (kd i) - D (kd i)) + σ (kd i) * (y i - (m (kd i) - D (kd i))) := by
      rcases two i hi with e | e
      · rw [e, hσ]; dsimp only; rw [div_mul_cancel₀ _ (hne _)]; ring
      · rw [e, sub_self, mul_zero, add_zero]
    have hx' : φ (m (kd i) - D (kd i)) + σ (kd i) * (x i - (m (kd i) - D (kd i))) ≤ φ (x i) := hx
    rw [hy]; linarith
  have hBj : ∀ j ∈ B, φ (y j) - φ (x j) ≤ σ (kd i₀) * (y j - x j) := fun j hj => by
    rcases (pays j hj).lt_or_eq with h | h
    · obtain ⟨h1, h2⟩ := levels j hj h i₀ hi₀
      exact slope_anti hφ (hlt _) h h2 h1
    · rw [h, sub_self, sub_self, mul_zero]
  have hfib : 0 ≤ ∑ i ∈ A, w i * ((σ (kd i) - σ (kd i₀)) * (x i - y i)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := A) (t := A.image kd) (g := kd) fun i hi => Finset.mem_image_of_mem kd hi]
    refine Finset.sum_nonneg fun k hk => ?_
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hk
    have e : ∑ j ∈ A with kd j = kd i, w j * ((σ (kd j) - σ (kd i₀)) * (x j - y j)) =
        (σ (kd i) - σ (kd i₀)) * (∑ j ∈ A.filter (fun j => kd j = kd i), w j * x j - ∑ j ∈ A.filter (fun j => kd j = kd i), w j * y j) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.1 hj).2]; ring
    rw [e]
    exact mul_nonneg (sub_nonneg.2 (hmin i hi)) (sub_nonneg.2 (own _))
  have hsA : σ (kd i₀) * ∑ i ∈ A, w i * (x i - y i) ≤ ∑ i ∈ A, w i * (φ (x i) - φ (y i)) := by
    have : ∑ i ∈ A, w i * (σ (kd i) * (x i - y i)) ≤ ∑ i ∈ A, w i * (φ (x i) - φ (y i)) :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hAi i hi) (hw i)
    refine le_trans ?_ this
    rw [← sub_nonneg, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact hfib.trans (le_of_eq (Finset.sum_congr rfl fun i _ => by ring))
  have hsB : σ (kd i₀) * ∑ i ∈ B, w i * (x i - y i) ≤ ∑ i ∈ B, w i * (φ (x i) - φ (y i)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have := mul_le_mul_of_nonneg_left (hBj j hj) (hw j)
    linarith
  have ht : 0 ≤ ∑ i ∈ A, w i * (x i - y i) + ∑ i ∈ B, w i * (x i - y i) := by
    rw [← Finset.sum_union hd]
    simp only [mul_sub, Finset.sum_sub_distrib]
    linarith
  have hfin : 0 ≤ ∑ i ∈ A ∪ B, w i * (φ (x i) - φ (y i)) := by
    rw [Finset.sum_union hd]
    have := mul_nonneg h0 ht
    linarith
  simp only [mul_sub, Finset.sum_sub_distrib] at hfin
  linarith

variable {W : World} {C : Contract W} [DecidableEq W.Being] {G J : Finset W.Being} {u v : C.State → W.Being → ℝ} {l l' : C.Law}

theorem guarded_by_payers {kind : C.State → W.Being → K} {m D : K → ℝ} (hd : Disjoint G J) (hG : G.Nonempty) (hD : ∀ k, 0 < D k)
    (ho : ∀ s b, b ∉ G → b ∉ J → u s b = v s b) (two : ∀ s, ∀ b ∈ G, v s b = m (kind s b) ∨ v s b = m (kind s b) - D (kind s b))
    (within : ∀ s, ∀ b ∈ G, m (kind s b) - D (kind s b) ≤ u s b ∧ u s b ≤ m (kind s b))
    (own : ∀ k, ∑ i ∈ (C.states ×ˢ G).filter (fun i => kind i.1 i.2 = k), C.prob i.1 * C.chance i.2 * v i.1 i.2 ≤
      ∑ i ∈ (C.states ×ˢ G).filter (fun i => kind i.1 i.2 = k), C.prob i.1 * C.chance i.2 * u i.1 i.2)
    (pays : ∀ s, ∀ j ∈ J, u s j ≤ v s j)
    (levels : ∀ s, ∀ j ∈ J, u s j < v s j → ∀ s', ∀ b ∈ G, m (kind s' b) ≤ v s j ∧ m (kind s' b) - D (kind s' b) ≤ u s j)
    (total : 0 ≤ net C G u v + net C J u v) :
    PrefersP C u v ∧ (0 < net C G u v + net C J u v → SuperiorP C u v) := by
  classical
  have ho' : ∀ s b, b ∉ G ∪ J → u s b = v s b := fun s b hb =>
    ho s b (fun h => hb (Finset.mem_union_left _ h)) fun h => hb (Finset.mem_union_right _ h)
  have hn : net C (G ∪ J) u v = net C G u v + net C J u v := BareRemedy.net_union hd
  have hdp : Disjoint (C.states ×ˢ G) (C.states ×ˢ J) := Finset.disjoint_left.2 fun i h1 h2 =>
    Finset.disjoint_left.1 hd (Finset.mem_product.1 h1).2 (Finset.mem_product.1 h2).2
  have hp : PrefersP C u v := by
    rcases C.states.eq_empty_or_nonempty with he | hne
    · refine (prefersP_iff (onLots (G ∪ J) ho')).2 fun φ _ => ?_
      rw [he, Finset.empty_product, Finset.sum_empty, Finset.sum_empty]
    · refine (prefersP_iff (onLots (G ∪ J) ho')).2 ?_
      have h := guarded_weak (ι := C.State × W.Being) (A := C.states ×ˢ G) (B := C.states ×ˢ J) hdp (hne.product hG)
        (w := fun i => C.prob i.1 * C.chance i.2) (x := fun i => u i.1 i.2) (y := fun i => v i.1 i.2) (kd := fun i => kind i.1 i.2)
        (fun i => mul_nonneg (C.prob_pos _).le (C.chance_pos _).le) hD (fun i hi => two i.1 i.2 (Finset.mem_product.1 hi).2)
        (fun i hi => within i.1 i.2 (Finset.mem_product.1 hi).2) own (fun j hj => pays j.1 j.2 (Finset.mem_product.1 hj).2)
        (fun j hj h i hi => levels j.1 j.2 (Finset.mem_product.1 hj).2 h i.1 i.2 (Finset.mem_product.1 hi).2) (by
          rw [← Finset.product_union]
          have := net_eq (C := C) (S := G ∪ J) (u := u) (v := v)
          rw [hn] at this
          linarith)
      rwa [← Finset.product_union] at h
  refine ⟨hp, fun h => superiorP_of_not ho' hp fun hb => ?_⟩
  have h1 := net_nonneg_of_prefersP (S := G ∪ J) (fun s b hb => (ho' s b hb).symm) hb
  have h2 := net_eq (C := C) (S := G ∪ J) (u := u) (v := v)
  have h3 := net_eq (C := C) (S := G ∪ J) (u := v) (v := u)
  linarith

omit [DecidableEq K] [DecidableEq W.Being] in

theorem levels_of_dividing {kind : C.State → W.Being → K} {m D : K → ℝ} {t : ℝ} (hD : ∀ k, 0 < D k) (below : ∀ s, ∀ b ∈ G, m (kind s b) ≤ t)
    (above : ∀ s, ∀ j ∈ J, u s j < v s j → t ≤ u s j) :
    ∀ s, ∀ j ∈ J, u s j < v s j → ∀ s', ∀ b ∈ G, m (kind s' b) ≤ v s j ∧ m (kind s' b) - D (kind s' b) ≤ u s j := fun s j hj h s' b hb =>
  ⟨by linarith [below s' b hb, above s j hj h], by linarith [below s' b hb, above s j hj h, hD (kind s' b)]⟩

#print axioms guarded_by_payers

end Lex.BareWhoPays
