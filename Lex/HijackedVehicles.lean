import Lex.DoorShutOnFew

namespace Lex.HijackedVehicles

open Finset Filter Contract DoorShutOnFew

variable {W : World} {C : Contract W} {S K : Finset W.Being} {E : Finset C.State} {f o : C.State → W.Being → ℝ}

theorem counted_iff (ho : ∀ s b, b ∉ S → f s b = o s b) : PrefersP C f o ↔
    WorstFirst (C.states ×ˢ S) (fun i => C.prob i.1 * C.chance i.2) (fun i => -f i.1 i.2) fun i => -o i.1 i.2 :=
  one_level_iff ho (z := 0) (p := fun s b => -f s b) (d := fun s b => -o s b) (fun _ _ _ => by ring) fun _ _ _ => by ring

theorem superior_iff (ho : ∀ s b, b ∉ S → f s b = o s b) : SuperiorP C f o ↔ PrefersP C f o ∧ ¬ PrefersP C o f := by
  have h := BareAnyTwo.onLots (C := C) S ho
  rw [FiniteLots.superiorP_iff h, FiniteLots.prefersP_iff h, FiniteLots.prefersP_iff h.symm]
  unfold FiniteLots.Sup
  refine and_congr_right fun _ => ⟨fun ⟨φ, hφ, hlt⟩ hw => absurd (hw φ hφ) (not_le.2 hlt), fun hn => ?_⟩
  unfold FiniteLots.Weak at hn
  push Not at hn
  exact hn

theorem case_sum (hE : E.Nonempty) (ho : ∀ s b, s ∉ E ∨ b ∉ S → f s b = o s b) {c : ℝ} (hc : ∀ b ∈ S, C.chance b = c) (hc0 : 0 < c)
    {x y : W.Being → ℝ} (hx : ∀ s ∈ E, ∀ b ∈ S, f s b = x b) (hy : ∀ s ∈ E, ∀ b ∈ S, o s b = y b) (g : ℝ → ℝ) :
    ∃ q : ℝ, 0 < q ∧ ∑ i ∈ C.states ×ˢ S, C.prob i.1 * C.chance i.2 * g (f i.1 i.2) -
      ∑ i ∈ C.states ×ˢ S, C.prob i.1 * C.chance i.2 * g (o i.1 i.2) = q * (∑ b ∈ S, g (x b) - ∑ b ∈ S, g (y b)) := by
  refine ⟨(∑ s ∈ E, C.prob s) * c, mul_pos (Finset.sum_pos (fun s _ => C.prob_pos s) hE) hc0, ?_⟩
  rw [← Finset.sum_sub_distrib, Finset.sum_product, ← Finset.sum_subset (fun s _ => C.mem_states s : E ⊆ C.states) fun s _ hs =>
    Finset.sum_eq_zero fun b _ => by rw [ho s b (Or.inl hs), sub_self], mul_assoc, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b hb => by rw [hx s hs b hb, hy s hs b hb, hc b hb]; ring

theorem case_caps (hE : E.Nonempty) (ho : ∀ s b, s ∉ E ∨ b ∉ S → f s b = o s b) {c : ℝ} (hc : ∀ b ∈ S, C.chance b = c)
    {x y : W.Being → ℝ} (hx : ∀ s ∈ E, ∀ b ∈ S, f s b = x b) (hy : ∀ s ∈ E, ∀ b ∈ S, o s b = y b) :
    PrefersP C f o ↔ ∀ k, ∑ b ∈ S, min (y b) k ≤ ∑ b ∈ S, min (x b) k := by
  rw [BareAnyTwo.prefersP_iff_caps fun s b hb => ho s b (Or.inr hb)]
  rcases S.eq_empty_or_nonempty with rfl | ⟨b0, hb0⟩
  · simp
  refine forall_congr' fun k => ?_
  obtain ⟨q, hq, e⟩ := case_sum hE ho hc (hc b0 hb0 ▸ C.chance_pos b0) hx hy fun t => min t k
  constructor
  · intro h
    exact sub_nonneg.1 (nonneg_of_mul_nonneg_right (e ▸ sub_nonneg.2 h) hq)
  · intro h
    exact sub_nonneg.1 (e ▸ mul_nonneg hq.le (sub_nonneg.2 h))

theorem groups_iff {x y : W.Being → ℝ} : (∀ A ⊆ S, ∃ B ⊆ S, B.card = A.card ∧ ∑ b ∈ B, y b ≤ ∑ b ∈ A, x b) ↔
    ∀ k, ∑ b ∈ S, min (y b) k ≤ ∑ b ∈ S, min (x b) k := by
  have h := worstFirst_sets_iff (I := S) (p := fun b => -x b) (d := fun b => -y b)
  simp only [Finset.sum_neg_distrib, neg_le_neg_iff] at h
  rw [h]
  have e : ∀ (z : W.Being → ℝ) (k : ℝ), ∑ b ∈ S, max (-z b - -k) 0 = ∑ _b ∈ S, k - ∑ b ∈ S, min (z b) k := fun z k => by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rcases le_total (z b) k with h | h
    · rw [min_eq_left h, max_eq_left (by linarith)]; ring
    · rw [min_eq_right h, max_eq_right (by linarith)]; ring
  constructor
  · intro h k
    have := h (-k)
    rw [e, e] at this
    linarith
  · intro h r
    have := h (-r)
    have e1 := e x (-r)
    have e2 := e y (-r)
    rw [neg_neg] at e1 e2
    rw [e1, e2]
    linarith

theorem case_iff (hE : E.Nonempty) (ho : ∀ s b, s ∉ E ∨ b ∉ S → f s b = o s b) {c : ℝ} (hc : ∀ b ∈ S, C.chance b = c)
    {x y : W.Being → ℝ} (hx : ∀ s ∈ E, ∀ b ∈ S, f s b = x b) (hy : ∀ s ∈ E, ∀ b ∈ S, o s b = y b) :
    PrefersP C f o ↔ ∀ A ⊆ S, ∃ B ⊆ S, B.card = A.card ∧ ∑ b ∈ B, y b ≤ ∑ b ∈ A, x b :=
  (case_caps hE ho hc hx hy).trans groups_iff.symm

theorem case_superior_iff (hE : E.Nonempty) (ho : ∀ s b, s ∉ E ∨ b ∉ S → f s b = o s b) {c : ℝ} (hc : ∀ b ∈ S, C.chance b = c)
    {x y : W.Being → ℝ} (hx : ∀ s ∈ E, ∀ b ∈ S, f s b = x b) (hy : ∀ s ∈ E, ∀ b ∈ S, o s b = y b) :
    SuperiorP C f o ↔ (∀ A ⊆ S, ∃ B ⊆ S, B.card = A.card ∧ ∑ b ∈ B, y b ≤ ∑ b ∈ A, x b) ∧
      ∃ B ⊆ S, ∀ A ⊆ S, A.card = B.card → ∑ b ∈ B, y b < ∑ b ∈ A, x b := by
  rw [superior_iff fun s b hb => ho s b (Or.inr hb), case_iff hE ho hc hx hy, case_iff hE (fun s b h => (ho s b h).symm) hc hy hx]
  refine and_congr_right fun _ => ?_
  push Not
  exact Iff.rfl

theorem same_gain (hE : E.Nonempty) (hS : S.Nonempty) (ho : ∀ s b, s ∉ E ∨ b ∉ S → f s b = o s b) {δ : ℝ}
    (hδ : ∀ s ∈ E, ∀ b ∈ S, f s b = o s b + δ) : (PrefersP C f o ↔ 0 ≤ δ) ∧ (SuperiorP C f o ↔ 0 < δ) := by
  classical
  have fwd : ∀ {u v : C.State → W.Being → ℝ} {η : ℝ}, (∀ s b, s ∉ E ∨ b ∉ S → u s b = v s b) →
      (∀ s ∈ E, ∀ b ∈ S, u s b = v s b + η) → (PrefersP C u v ↔ 0 ≤ η) := by
    intro u v η h1 h2
    constructor
    · intro h
      by_contra hn
      push Not at hn
      obtain ⟨s, hs⟩ := hE
      obtain ⟨b, hb⟩ := hS
      have key : SuperiorP C v u := superiorP_of_le (fun s b => by
        by_cases h : s ∈ E ∧ b ∈ S
        · rw [h2 s h.1 b h.2]; linarith
        · rw [h1 s b (by tauto)]) ⟨s, b, by rw [h2 s hs b hb]; linarith⟩
      exact ((superior_iff (S := S) fun s b hb => (h1 s b (Or.inr hb)).symm).1 key).2 h
    · intro h
      refine Filter.Eventually.of_forall fun T φ hφ => Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun b _ =>
        mul_le_mul_of_nonneg_left (hφ.1 ?_) (Contract.weight_pos s b).le
      by_cases h' : s ∈ E ∧ b ∈ S
      · rw [h2 s h'.1 b h'.2]; linarith
      · rw [h1 s b (by tauto)]
  have a := fwd ho hδ
  have b := fwd (fun s b h => (ho s b h).symm) (η := -δ) fun s hs b hb => by rw [hδ s hs b hb]; ring
  refine ⟨a, ?_⟩
  rw [superior_iff fun s b hb => ho s b (Or.inr hb), a, b]
  constructor
  · rintro ⟨-, h⟩; linarith
  · intro h; exact ⟨h.le, by linarith⟩

variable {lF lO : C.Law} {cap : W.Being → Prop}

theorem lots_average {ι : Type*} [Fintype ι] [DecidableEq ι] (closed : ∀ s ∈ E, ∀ t, C.conduct t = C.conduct s → t ∈ E)
    {l : C.Law} {lot : C.State → W.Being → ι} {μ q : ι → ℝ} {L : ℝ} {b : W.Being} (hb : cap b)
    (alike : ∀ s ∈ E, ∀ i, C.classSum (fun t => if lot t b = i then 1 else 0) s = μ i * C.classWeight s)
    (hl : ∀ s ∈ E, C.welfare l s b = L - q (lot s b)) {s : C.State} (hs : s ∈ E) :
    C.apgProfile cap (C.welfare l) s b = L - ∑ i, μ i * q i := by
  have hW := classWeight_pos (C := C) s
  simp only [apgProfile, hb, ite_true]
  rw [conductPart_eq, div_eq_iff hW.ne']
  have e : C.classSum (fun t => C.welfare l t b) s =
      L * C.classWeight s - ∑ i, q i * C.classSum (fun t => if lot t b = i then 1 else 0) s := by
    unfold classSum classWeight
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [hl t (closed s hs t (mem_conductClass.1 ht)), Finset.sum_eq_single (lot t b) (fun i _ hi => by simp [Ne.symm hi]) (by simp)]
    simp; ring
  rw [e, sub_mul, Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [alike s hs i]; ring

theorem travelers_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (hE : E.Nonempty) (hS : S.Nonempty)
    (closed : ∀ s ∈ E, ∀ t, C.conduct t = C.conduct s → t ∈ E) (hcap : ∀ b ∈ S, cap b)
    (ho : ∀ s b, s ∉ E ∨ b ∉ S → C.welfare lF s b = C.welfare lO s b) {lot : C.State → W.Being → ι} {μ q r : ι → ℝ}
    (alike : ∀ s ∈ E, ∀ b ∈ S, ∀ i, C.classSum (fun t => if lot t b = i then 1 else 0) s = μ i * C.classWeight s) {L : W.Being → ℝ}
    (hF : ∀ s ∈ E, ∀ b ∈ S, C.welfare lF s b = L b - q (lot s b)) (hO : ∀ s ∈ E, ∀ b ∈ S, C.welfare lO s b = L b - r (lot s b)) :
    (C.PrefersAPG cap lF lO ↔ ∑ i, μ i * q i ≤ ∑ i, μ i * r i) ∧ (C.SuperiorAPG cap lF lO ↔ ∑ i, μ i * q i < ∑ i, μ i * r i) := by
  have hoA : ∀ s b, s ∉ E ∨ b ∉ S → C.apgProfile cap (C.welfare lF) s b = C.apgProfile cap (C.welfare lO) s b := by
    rintro s b (h | h)
    · unfold apgProfile
      split_ifs
      · rw [conductPart_eq, conductPart_eq]
        congr 1
        exact Finset.sum_congr rfl fun t ht => by
          dsimp only
          rw [ho t b (Or.inl fun ht' => h (closed t ht' s (mem_conductClass.1 ht).symm))]
      · exact ho s b (Or.inl h)
    · exact TotalAsChooser.same_apg (S := S) (fun s b hb => ho s b (Or.inr hb)) cap s b h
  have h := same_gain (δ := ∑ i, μ i * r i - ∑ i, μ i * q i) hE hS hoA fun s hs b hb => by
    rw [lots_average closed (hcap b hb) (fun s hs => alike s hs b hb) (fun s hs => hF s hs b hb) hs,
      lots_average closed (hcap b hb) (fun s hs => alike s hs b hb) (fun s hs => hO s hs b hb) hs]
    ring
  exact ⟨h.1.trans sub_nonneg, h.2.trans sub_pos⟩

theorem travelers_count {ι : Type*} [Fintype ι] [DecidableEq ι] (hE : E.Nonempty) (hS : S.Nonempty)
    (closed : ∀ s ∈ E, ∀ t, C.conduct t = C.conduct s → t ∈ E) (hcap : ∀ b ∈ S, cap b)
    (ho : ∀ s b, s ∉ E ∨ b ∉ S → C.welfare lF s b = C.welfare lO s b) {lot : C.State → W.Being → ι} {μ q r : ι → ℝ}
    (alike : ∀ s ∈ E, ∀ b ∈ S, ∀ i, C.classSum (fun t => if lot t b = i then 1 else 0) s = μ i * C.classWeight s) {L : W.Being → ℝ}
    (hF : ∀ s ∈ E, ∀ b ∈ S, C.welfare lF s b = L b - q (lot s b)) (hO : ∀ s ∈ E, ∀ b ∈ S, C.welfare lO s b = L b - r (lot s b))
    {h N n g m k : ℝ} (hh : 0 < h) (hN : 0 < N) (count : ∑ i, μ i * q i - ∑ i, μ i * r i = h / N * (n * g + k - m)) :
    (C.PrefersAPG cap lF lO ↔ n * g + k ≤ m) ∧ (C.SuperiorAPG cap lF lO ↔ n * g + k < m) := by
  have a := travelers_iff hE hS closed hcap ho alike hF hO
  have hq : 0 < h / N := div_pos hh hN
  refine ⟨a.1.trans ?_, a.2.trans ?_⟩
  · rw [← sub_nonpos, count]
    refine ⟨fun h => ?_, fun h => mul_nonpos_of_nonneg_of_nonpos hq.le (sub_nonpos.2 h)⟩
    by_contra hn
    push Not at hn
    linarith [mul_pos hq (sub_pos.2 hn)]
  · rw [← sub_neg, count, mul_neg_iff, sub_neg]
    exact ⟨fun h => h.elim And.right fun h => absurd h.1 (not_lt.2 hq.le), fun h => Or.inl ⟨hq, h⟩⟩

theorem cap_diff (z a b r : ℝ) : min a (z - r) - min b (z - r) = max (z - b - r) 0 - max (z - a - r) 0 := by
  have e : ∀ t : ℝ, min t (z - r) = z - r - max (z - t - r) 0 := fun t => by
    rcases le_total t (z - r) with h | h
    · rw [min_eq_left h, max_eq_left (by linarith)]; ring
    · rw [min_eq_right h, max_eq_right (by linarith)]; ring
  rw [e, e]; ring

theorem prefers_of_losses (ho : ∀ s b, b ∉ S → f s b = o s b) (z : ℝ)
    (h : ∀ r, 0 ≤ ∑ i ∈ C.states ×ˢ S, C.prob i.1 * C.chance i.2 * (max (z - o i.1 i.2 - r) 0 - max (z - f i.1 i.2 - r) 0)) :
    PrefersP C f o := by
  rw [BareAnyTwo.prefersP_iff_caps ho]
  intro k
  rw [← sub_nonneg, ← Finset.sum_sub_distrib]
  refine (h (z - k)).trans_eq (Finset.sum_congr rfl fun i _ => ?_)
  rw [← mul_sub, ← cap_diff z, sub_sub_cancel]

theorem travelers_with_children [DecidableEq W.Being] (hKS : K ⊆ S) (ho : ∀ s b, b ∉ S → f s b = o s b)
    (adults : ∀ s, ∀ b ∈ S \ K, o s b ≤ f s b) {z g h : ℝ} (hg : 0 < g) (hgh : g ≤ h)
    (hf : ∀ s, ∀ b ∈ K, f s b = z ∨ f s b = z - g ∨ f s b = z - h) (hoK : ∀ s, ∀ b ∈ K, o s b = z ∨ o s b = z - g ∨ o s b = z - h)
    (harm : ∑ i ∈ C.states ×ˢ K, C.prob i.1 * C.chance i.2 * (z - f i.1 i.2) ≤
      ∑ i ∈ C.states ×ˢ K, C.prob i.1 * C.chance i.2 * (z - o i.1 i.2))
    (deaths : ∑ i ∈ C.states ×ˢ K, C.prob i.1 * C.chance i.2 * max (z - f i.1 i.2 - g) 0 ≤
      ∑ i ∈ C.states ×ˢ K, C.prob i.1 * C.chance i.2 * max (z - o i.1 i.2 - g) 0) : PrefersP C f o := by
  classical
  refine prefers_of_losses ho z fun r => ?_
  rw [← Finset.sdiff_union_of_subset hKS, Finset.product_union,
    Finset.sum_union (Finset.disjoint_product.2 (Or.inr Finset.sdiff_disjoint))]
  refine add_nonneg (Finset.sum_nonneg fun i hi => mul_nonneg (C.weight_pos i.1 i.2).le ?_) ?_
  · have := adults i.1 i.2 (Finset.mem_product.1 hi).2
    exact sub_nonneg.2 (max_le_max_right 0 (by linarith))
  set I := C.states ×ˢ K
  have hw : ∀ i ∈ I, 0 ≤ C.prob i.1 * C.chance i.2 := BareAnyTwo.wt_nonneg
  have eq1 : ∀ t x : ℝ, ∑ i ∈ I, C.prob i.1 * C.chance i.2 * (t * (z - o i.1 i.2 - (z - f i.1 i.2)) +
      x * (max (z - o i.1 i.2 - g) 0 - max (z - f i.1 i.2 - g) 0)) =
      t * (∑ i ∈ I, C.prob i.1 * C.chance i.2 * (z - o i.1 i.2) - ∑ i ∈ I, C.prob i.1 * C.chance i.2 * (z - f i.1 i.2)) +
      x * (∑ i ∈ I, C.prob i.1 * C.chance i.2 * max (z - o i.1 i.2 - g) 0 -
        ∑ i ∈ I, C.prob i.1 * C.chance i.2 * max (z - f i.1 i.2 - g) 0) := fun t x => by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have grade : ∀ (t x : ℝ), (∀ l : ℝ, l = 0 ∨ l = g ∨ l = h → max (l - r) 0 = t * l + x * max (l - g) 0 + max (-r) 0) → 0 ≤ t → 0 ≤ x →
      0 ≤ ∑ i ∈ I, C.prob i.1 * C.chance i.2 * (max (z - o i.1 i.2 - r) 0 - max (z - f i.1 i.2 - r) 0) := fun t x hl ht hx => by
    have key : ∀ i ∈ I, C.prob i.1 * C.chance i.2 * (max (z - o i.1 i.2 - r) 0 - max (z - f i.1 i.2 - r) 0) =
        C.prob i.1 * C.chance i.2 * (t * (z - o i.1 i.2 - (z - f i.1 i.2)) +
          x * (max (z - o i.1 i.2 - g) 0 - max (z - f i.1 i.2 - g) 0)) := fun i hi => by
      have hb := (Finset.mem_product.1 hi).2
      rw [hl (z - o i.1 i.2) (by rcases hoK i.1 i.2 hb with e | e | e <;> rw [e] <;> simp),
        hl (z - f i.1 i.2) (by rcases hf i.1 i.2 hb with e | e | e <;> rw [e] <;> simp)]
      ring
    rw [Finset.sum_congr rfl key, eq1 t x]
    exact add_nonneg (mul_nonneg ht (sub_nonneg.2 harm)) (mul_nonneg hx (sub_nonneg.2 deaths))
  rcases le_total r 0 with h0 | h0
  · refine grade 1 0 (fun l hl => ?_) zero_le_one le_rfl
    have : 0 ≤ l := by rcases hl with e | e | e <;> rw [e] <;> linarith
    rw [max_eq_left (by linarith : 0 ≤ l - r), max_eq_left (by linarith : 0 ≤ -r)]; ring
  rcases le_total r g with h1 | h1
  · refine grade ((g - r) / g) (r / g) (fun l hl => ?_) (div_nonneg (by linarith) hg.le) (div_nonneg h0 hg.le)
    rw [max_eq_right (by linarith : -r ≤ 0)]
    rcases hl with e | e | e <;> rw [e]
    · rw [max_eq_right (by linarith), max_eq_right (by linarith)]; ring
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; field_simp; ring
    · rw [max_eq_left (by linarith), max_eq_left (by linarith)]; field_simp; ring
  rcases le_total h r with h2 | h2
  · refine grade 0 0 (fun l hl => ?_) le_rfl le_rfl
    have : l ≤ h := by rcases hl with e | e | e <;> rw [e] <;> linarith
    rw [max_eq_right (by linarith : l - r ≤ 0), max_eq_right (by linarith : -r ≤ 0)]; ring
  rcases hgh.eq_or_lt with h3 | h3
  · refine grade 0 0 (fun l hl => ?_) le_rfl le_rfl
    have : l ≤ h := by rcases hl with e | e | e <;> rw [e] <;> linarith
    rw [max_eq_right (by linarith : l - r ≤ 0), max_eq_right (by linarith : -r ≤ 0)]; ring
  · refine grade 0 ((h - r) / (h - g)) (fun l hl => ?_) le_rfl (div_nonneg (by linarith) (by linarith))
    rw [max_eq_right (by linarith : -r ≤ 0)]
    have hne : h - g ≠ 0 := (sub_pos.2 h3).ne'
    rcases hl with e | e | e <;> rw [e]
    · rw [max_eq_right (by linarith), max_eq_right (by linarith)]; ring
    · rw [max_eq_right (by linarith), max_eq_right (by linarith)]; ring
    · rw [max_eq_left (by linarith), max_eq_left (by linarith)]; field_simp; ring

theorem printed_enough (ho : ∀ s b, b ∉ S → f s b = o s b)
    (risk : ∀ s b s' b', o s b < f s b → f s' b' < o s' b' → o s' b' - f s' b' ≤ f s b - o s b)
    (level : ∀ s b s' b', o s b < f s b → f s' b' < o s' b' → f s b ≤ o s' b') :
    (PrefersP C f o ↔ 0 ≤ BareAnyTwo.net C S f o) ∧ (0 < BareAnyTwo.net C S f o → SuperiorP C f o) := by
  have hb : BareAnyTwo.Borne f o := fun s b s' b' h1 h2 =>
    ⟨by linarith [risk s b s' b' h1 h2, level s b s' b' h1 h2], level s b s' b' h1 h2⟩
  exact ⟨BareAnyTwo.prefersP_iff_net ho hb, fun h => BareAnyTwo.superiorP_of_net ho hb (Or.inl h)⟩

theorem place_ge {τ p d r : ℝ} (hτ : 0 < τ) (hr : 0 ≤ r) (hrτ : r ≤ τ)
    (h : p = d ∨ (d = 0 ∧ 0 ≤ p ∧ p ≤ τ) ∨ (0 ≤ p ∧ p + τ ≤ d)) : (τ - r) * (d - p) ≤ τ * (max (d - r) 0 - max (p - r) 0) := by
  rcases h with h | ⟨rfl, h1, h2⟩ | ⟨h1, h2⟩
  · subst h; simp
  · rw [max_eq_right (by linarith : (0 : ℝ) - r ≤ 0)]
    rcases le_total p r with h | h
    · rw [max_eq_right (by linarith)]; nlinarith [mul_nonneg (sub_nonneg.2 hrτ) h1]
    · rw [max_eq_left (by linarith)]; nlinarith [mul_nonneg hr (sub_nonneg.2 h2)]
  · rw [max_eq_left (by linarith : 0 ≤ d - r)]
    rcases le_total p r with h | h
    · rw [max_eq_right (by linarith)]
      nlinarith [mul_nonneg hr (by linarith : 0 ≤ d - p - τ), mul_nonneg hτ.le h1, mul_nonneg hr h1]
    · rw [max_eq_left (by linarith)]; nlinarith [mul_nonneg hr (by linarith : 0 ≤ d - p)]

theorem place_top {τ p d r : ℝ} (hrτ : τ ≤ r) (hτ : 0 < τ)
    (h : p = d ∨ (d = 0 ∧ 0 ≤ p ∧ p ≤ τ) ∨ (0 ≤ p ∧ p + τ ≤ d)) : 0 ≤ max (d - r) 0 - max (p - r) 0 := by
  rcases h with h | ⟨rfl, h1, h2⟩ | ⟨h1, h2⟩
  · subst h; simp
  · rw [max_eq_right (by linarith : p - r ≤ 0), sub_zero]; exact le_max_right _ _
  · exact sub_nonneg.2 (max_le_max_right 0 (by linarith))

theorem printed_with_children [DecidableEq W.Being] (hKS : K ⊆ S) (ho : ∀ s b, b ∉ S → f s b = o s b) {z τ κ : ℝ} (hτ : 0 < τ)
    (hκ : τ ≤ κ) (top : ∀ s, ∀ b ∈ S, f s b ≤ z ∧ o s b ≤ z)
    (adults : ∀ s, ∀ b ∈ S \ K, f s b = o s b ∨ (o s b = z ∧ z - τ ≤ f s b) ∨ o s b + τ ≤ f s b)
    (children : ∀ s, ∀ b ∈ K, f s b = o s b ∨ (o s b = z ∧ z - κ ≤ f s b) ∨ o s b + κ ≤ f s b)
    (forChildren : 0 ≤ BareAnyTwo.net C K f o) (total : 0 ≤ BareAnyTwo.net C S f o) :
    PrefersP C f o ∧ (0 < BareAnyTwo.net C S f o → SuperiorP C f o) := by
  classical
  have hκ0 : 0 < κ := hτ.trans_le hκ
  have main : PrefersP C f o := by
    refine prefers_of_losses ho z fun r => ?_
    have hdis : Disjoint (C.states ×ˢ (S \ K)) (C.states ×ˢ K) := Finset.disjoint_product.2 (Or.inr Finset.sdiff_disjoint)
    have hS : C.states ×ˢ S = C.states ×ˢ (S \ K) ∪ C.states ×ˢ K := by rw [← Finset.product_union, Finset.sdiff_union_of_subset hKS]
    have hn : BareAnyTwo.net C S f o = BareAnyTwo.net C (S \ K) f o + BareAnyTwo.net C K f o := by
      unfold BareAnyTwo.net; rw [hS, Finset.sum_union hdis]
    have cond : ∀ {H : Finset W.Being} {t : ℝ}, H ⊆ S →
        (∀ s, ∀ b ∈ H, f s b = o s b ∨ (o s b = z ∧ z - t ≤ f s b) ∨ o s b + t ≤ f s b) → ∀ i ∈ C.states ×ˢ H,
        z - f i.1 i.2 = z - o i.1 i.2 ∨ (z - o i.1 i.2 = 0 ∧ 0 ≤ z - f i.1 i.2 ∧ z - f i.1 i.2 ≤ t) ∨
          (0 ≤ z - f i.1 i.2 ∧ z - f i.1 i.2 + t ≤ z - o i.1 i.2) := fun hH h i hi => by
      have hb := (Finset.mem_product.1 hi).2
      have ht := (top i.1 i.2 (hH hb)).1
      rcases h i.1 i.2 hb with e | ⟨e, e'⟩ | e
      · exact Or.inl (by rw [e])
      · exact Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩)
      · exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)
    have cA := cond Finset.sdiff_subset adults
    have cK := cond hKS children
    have low : ∀ {H : Finset W.Being} {t : ℝ}, 0 < t → 0 ≤ r → r ≤ t → (∀ i ∈ C.states ×ˢ H,
        z - f i.1 i.2 = z - o i.1 i.2 ∨ (z - o i.1 i.2 = 0 ∧ 0 ≤ z - f i.1 i.2 ∧ z - f i.1 i.2 ≤ t) ∨
          (0 ≤ z - f i.1 i.2 ∧ z - f i.1 i.2 + t ≤ z - o i.1 i.2)) → (t - r) * BareAnyTwo.net C H f o ≤
        t * ∑ i ∈ C.states ×ˢ H, C.prob i.1 * C.chance i.2 * (max (z - o i.1 i.2 - r) 0 - max (z - f i.1 i.2 - r) 0) :=
      fun ht h0 h1 h => by
        unfold BareAnyTwo.net
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun i hi => ?_
        have := mul_le_mul_of_nonneg_left (place_ge ht h0 h1 (h i hi)) (C.weight_pos i.1 i.2).le
        linarith
    have high : ∀ {H : Finset W.Being} {t : ℝ}, 0 < t → t ≤ r → (∀ i ∈ C.states ×ˢ H,
        z - f i.1 i.2 = z - o i.1 i.2 ∨ (z - o i.1 i.2 = 0 ∧ 0 ≤ z - f i.1 i.2 ∧ z - f i.1 i.2 ≤ t) ∨
          (0 ≤ z - f i.1 i.2 ∧ z - f i.1 i.2 + t ≤ z - o i.1 i.2)) →
        0 ≤ ∑ i ∈ C.states ×ˢ H, C.prob i.1 * C.chance i.2 * (max (z - o i.1 i.2 - r) 0 - max (z - f i.1 i.2 - r) 0) :=
      fun ht h1 h => Finset.sum_nonneg fun i hi => mul_nonneg (C.weight_pos i.1 i.2).le (place_top h1 ht (h i hi))
    rcases le_total r 0 with h0 | h0
    · refine total.trans_eq (Finset.sum_congr rfl fun i hi => ?_)
      have := top i.1 i.2 (Finset.mem_product.1 hi).2
      rw [max_eq_left (by linarith), max_eq_left (by linarith)]; ring
    rw [hS, Finset.sum_union hdis]
    rcases le_total r τ with h1 | h1
    · have a := low hτ h0 h1 cA
      have b := low hκ0 h0 (h1.trans hκ) cK
      set A := ∑ i ∈ C.states ×ˢ (S \ K), C.prob i.1 * C.chance i.2 * (max (z - o i.1 i.2 - r) 0 - max (z - f i.1 i.2 - r) 0)
      set B := ∑ i ∈ C.states ×ˢ K, C.prob i.1 * C.chance i.2 * (max (z - o i.1 i.2 - r) 0 - max (z - f i.1 i.2 - r) 0)
      rw [hn] at total
      have h2 : 0 ≤ τ * κ * (A + B) := by
        have e1 := mul_le_mul_of_nonneg_left a hκ0.le
        have e2 := mul_le_mul_of_nonneg_left b hτ.le
        have e3 := mul_nonneg (mul_nonneg hκ0.le (sub_nonneg.2 h1)) total
        have e4 := mul_nonneg (mul_nonneg h0 (sub_nonneg.2 hκ)) forChildren
        nlinarith
      exact nonneg_of_mul_nonneg_right h2 (mul_pos hτ hκ0)
    · refine add_nonneg (high hτ h1 cA) ?_
      rcases le_total r κ with h2 | h2
      · exact nonneg_of_mul_nonneg_right ((mul_nonneg (sub_nonneg.2 h2) forChildren).trans (low hκ0 h0 h2 cK)) hκ0
      · exact high hκ0 h2 cK
  refine ⟨main, fun h => (superior_iff ho).2 ⟨main, fun h' => ?_⟩⟩
  have := BareAnyTwo.net_nonneg_of_prefersP (fun s b hb => (ho s b hb).symm) h'
  have e : BareAnyTwo.net C S o f = -BareAnyTwo.net C S f o := by
    unfold BareAnyTwo.net; rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  linarith

theorem not_needed (hE : E.Nonempty) {a b c : W.Being} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (h1 : C.chance b = C.chance a)
    (h2 : C.chance c = C.chance a) (ho : ∀ s x, s ∉ E ∨ (x ≠ a ∧ x ≠ b ∧ x ≠ c) → f s x = o s x)
    (fa : ∀ s ∈ E, f s a = 7) (fb : ∀ s ∈ E, f s b = 10) (fc : ∀ s ∈ E, f s c = 10)
    (oa : ∀ s ∈ E, o s a = 10) (ob : ∀ s ∈ E, o s b = 5) (oc : ∀ s ∈ E, o s c = 8) : SuperiorP C f o := by
  classical
  have ho' : ∀ s x, s ∉ E ∨ x ∉ ({a, b, c} : Finset W.Being) → f s x = o s x := fun s x h => ho s x (by
    simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using h)
  have hc : ∀ x ∈ ({a, b, c} : Finset W.Being), C.chance x = C.chance a := by simp [h1, h2]
  have hx : ∀ s ∈ E, ∀ x ∈ ({a, b, c} : Finset W.Being), f s x = if x = a then 7 else 10 := fun s hs x hx => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · rw [fa s hs]; simp
    · rw [fb s hs]; simp [Ne.symm hab]
    · rw [fc s hs]; simp [Ne.symm hac]
  have hy : ∀ s ∈ E, ∀ x ∈ ({a, b, c} : Finset W.Being), o s x = if x = a then 10 else if x = b then 5 else 8 := fun s hs x hx => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · rw [oa s hs]; simp
    · rw [ob s hs]; simp [Ne.symm hab]
    · rw [oc s hs]; simp [Ne.symm hac, Ne.symm hbc]
  have sum3 : ∀ g : W.Being → ℝ, ∑ x ∈ ({a, b, c} : Finset W.Being), g x = g a + (g b + g c) := fun g => by
    rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc]
  rw [superior_iff fun s x hx => ho' s x (Or.inr hx), case_caps hE ho' hc hx hy, case_caps hE (fun s x h => (ho' s x h).symm) hc hy hx]
  simp only [sum3, ite_true, Ne.symm hab, Ne.symm hac, Ne.symm hbc, ite_false]
  refine ⟨fun k => ?_, fun h => ?_⟩
  · simp only [min_def]; split_ifs <;> linarith
  · have := h 10; norm_num at this

theorem prisoners [DecidableEq W.Being] (hE : E.Nonempty) {A B : Finset W.Being} (hAB : Disjoint A B) (hA : A.card = 40) (hB : B.card = 50) {c : ℝ}
    (hc : ∀ b ∈ A ∪ B, C.chance b = c) (ho : ∀ s b, s ∉ E ∨ b ∉ A ∪ B → f s b = o s b)
    (oA : ∀ s ∈ E, ∀ b ∈ A, o s b = 1) (fA : ∀ s ∈ E, ∀ b ∈ A, f s b = 0)
    (oB : ∀ s ∈ E, ∀ b ∈ B, o s b = 8) (fB : ∀ s ∈ E, ∀ b ∈ B, f s b = 10) :
    (∀ s ∈ E, ∑ b ∈ A, (o s b - f s b) / 10 = 4) ∧ (∀ s ∈ E, ∑ b ∈ B, (f s b - o s b) / 10 = 10) ∧
      (∀ s ∈ E, ∀ a ∈ A, ∀ b ∈ B, o s a - f s a ≤ f s b - o s b) ∧ ¬ PrefersP C f o ∧ ¬ PrefersP C o f := by
  have nB : ∀ b ∈ B, b ∉ A := fun b h h' => Finset.disjoint_left.1 hAB h' h
  have hx : ∀ s ∈ E, ∀ b ∈ A ∪ B, f s b = if b ∈ A then 0 else 10 := fun s hs b hb => by
    rcases Finset.mem_union.1 hb with h | h
    · rw [fA s hs b h]; simp [h]
    · rw [fB s hs b h]; simp [nB b h]
  have hy : ∀ s ∈ E, ∀ b ∈ A ∪ B, o s b = if b ∈ A then 1 else 8 := fun s hs b hb => by
    rcases Finset.mem_union.1 hb with h | h
    · rw [oA s hs b h]; simp [h]
    · rw [oB s hs b h]; simp [nB b h]
  have sum2 : ∀ u v k : ℝ, ∑ b ∈ A ∪ B, min (if b ∈ A then u else v) k = 40 * min u k + 50 * min v k := fun u v k => by
    rw [Finset.sum_union hAB, Finset.sum_congr rfl fun b (hb : b ∈ A) => by rw [ite_eq_left hb],
      Finset.sum_congr rfl fun b (hb : b ∈ B) => by rw [ite_eq_right (nB b hb)]]
    simp only [Finset.sum_const, nsmul_eq_mul, hA, hB]
    norm_num
  refine ⟨fun s hs => ?_, fun s hs => ?_, fun s hs a ha b hb => ?_, fun h => ?_, fun h => ?_⟩
  · rw [Finset.sum_congr rfl fun b hb => by rw [oA s hs b hb, fA s hs b hb]]; simp [hA]; norm_num
  · rw [Finset.sum_congr rfl fun b hb => by rw [oB s hs b hb, fB s hs b hb]]; simp [hB]; norm_num
  · rw [oA s hs a ha, fA s hs a ha, oB s hs b hb, fB s hs b hb]; norm_num
  · have := (case_caps hE ho hc hx hy).1 h 1
    rw [sum2, sum2] at this; norm_num at this
  · have := (case_caps hE (fun s b h => (ho s b h).symm) hc hy hx).1 h 10
    rw [sum2, sum2] at this; norm_num at this

theorem all_lost (aboard : ∀ s b, o s b ≤ f s b) (spared : ∃ s b, o s b < f s b) : SuperiorP C f o :=
  superiorP_of_le aboard spared

section Numbers

open SmallTable TotalAsChooser

theorem bus_small : let C := mk (tb (L := Bool) (fun l => if l then 0 else 1) fun l => if l then 10 else 8)
    ¬ C.Prefers true false ∧ ¬ C.Prefers false true := by
  intro C
  constructor <;> intro h <;> have := tb_prefers.1 h <;> norm_num at this

theorem near_unlike : let C := mk (tb (L := Bool) (fun l => if l then 2 else 3) fun l => if l then 10 else 5)
    ¬ C.Prefers true false ∧ ¬ C.Prefers false true := by
  intro C
  constructor <;> intro h <;> have := tb_prefers.1 h <;> norm_num at this

end Numbers

end Lex.HijackedVehicles
