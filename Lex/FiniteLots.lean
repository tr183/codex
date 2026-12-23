import Lex.OrdinalSuffering
import Lex.SmallTable

namespace Lex.FiniteLots

open Finset Contract Filter

section Tables

variable {ι : Type*} {P : Finset ι} {w x y : ι → ℝ}

def Weak (P : Finset ι) (w x y : ι → ℝ) : Prop := ∀ φ, Chooser φ → ∑ i ∈ P, w i * φ (y i) ≤ ∑ i ∈ P, w i * φ (x i)

def Sup (P : Finset ι) (w x y : ι → ℝ) : Prop :=
  Weak P w x y ∧ ∃ φ, Chooser φ ∧ ∑ i ∈ P, w i * φ (y i) < ∑ i ∈ P, w i * φ (x i)

theorem weak_iff_caps : Weak P w x y ↔ ∀ k, ∑ i ∈ P, w i * min (y i) k ≤ ∑ i ∈ P, w i * min (x i) k := by
  refine ⟨fun h k => h _ (chooser_min k), fun h => OrdinalSuffering.shortfall_iff.1 fun k => ?_⟩
  have := h k
  rw [OrdinalSuffering.sum_min_eq, OrdinalSuffering.sum_min_eq] at this
  linarith

theorem sup_iff_caps : Sup P w x y ↔ (∀ k, ∑ i ∈ P, w i * min (y i) k ≤ ∑ i ∈ P, w i * min (x i) k) ∧
    ∃ k, ∑ i ∈ P, w i * min (y i) k < ∑ i ∈ P, w i * min (x i) k := by
  unfold Sup
  rw [weak_iff_caps]
  refine and_congr_right fun h => ⟨fun hs => ?_, fun ⟨k, hk⟩ => ⟨_, chooser_min k, hk⟩⟩
  have hS : ∀ k, OrdinalSuffering.shortfall P w x k ≤ OrdinalSuffering.shortfall P w y k := fun k => by
    have := h k
    rw [OrdinalSuffering.sum_min_eq, OrdinalSuffering.sum_min_eq] at this
    linarith
  obtain ⟨k, hk⟩ := (OrdinalSuffering.shortfall_strict_iff hS).1 hs
  refine ⟨k, ?_⟩
  rw [OrdinalSuffering.sum_min_eq, OrdinalSuffering.sum_min_eq]
  linarith

theorem Weak.mean (h : Weak P w x y) : ∑ i ∈ P, w i * y i ≤ ∑ i ∈ P, w i * x i := h id chooser_id

theorem Sup.not_symm (h : Sup P w x y) : ¬ Sup P w y x := fun h' => by
  obtain ⟨φ, hφ, hlt⟩ := h.2
  exact absurd (h'.1 φ hφ) (not_le.2 hlt)

theorem not_sup_self : ¬ Sup P w x x := fun h => h.not_symm h

theorem not_sup_of_same (h : ∀ i ∈ P, w i ≠ 0 → x i = y i) : ¬ Sup P w x y := by
  rintro ⟨-, φ, -, hlt⟩
  refine absurd hlt (not_lt.2 (Finset.sum_le_sum fun i hi => ?_))
  by_cases h0 : w i = 0
  · rw [h0, zero_mul, zero_mul]
  · rw [h i hi h0]

theorem sup_of_le (hw : ∀ i ∈ P, 0 ≤ w i) (h : ∀ i ∈ P, y i ≤ x i) {j : ι} (hj : j ∈ P) (hwj : 0 < w j)
    (hlt : y j < x j) : Sup P w x y :=
  ⟨fun _ hφ => Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hφ.1 (h i hi)) (hw i hi), id, chooser_id,
    Finset.sum_lt_sum (fun i hi => mul_le_mul_of_nonneg_left (h i hi) (hw i hi)) ⟨j, hj, mul_lt_mul_of_pos_left hlt hwj⟩⟩

theorem weak_and_sup_or_same (hw : ∀ i ∈ P, 0 ≤ w i)
    (hco : ∀ i ∈ P, ∀ j ∈ P, x i < x j → x j - y j ≤ x i - y i)
    (hm : ∑ i ∈ P, w i * y i ≤ ∑ i ∈ P, w i * x i) :
    Weak P w x y ∧ (Sup P w x y ∨ ∀ i ∈ P, 0 < w i → x i = y i) := by
  have hmd : 0 ≤ ∑ i ∈ P, w i * (x i - y i) := by
    simp only [mul_sub, Finset.sum_sub_distrib]; linarith
  have hW : ∀ k, ∑ i ∈ P, w i * min (y i) k ≤ ∑ i ∈ P, w i * min (x i) k := by
    intro k
    by_cases hc : ∀ i ∈ P, x i < k → 0 ≤ x i - y i
    · refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hw i hi)
      rcases lt_or_ge (x i) k with h | h
      · exact min_le_min_right k (by linarith [hc i hi h])
      · rw [min_eq_right h]; exact min_le_right _ _
    · push Not at hc
      obtain ⟨j, hj, hjk, hjd⟩ := hc
      have key : ∑ i ∈ P, w i * (x i - y i) ≤ ∑ i ∈ P, w i * (min (x i) k - min (y i) k) := by
        refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hw i hi)
        rcases lt_or_ge (x i) k with h | h
        · rw [min_eq_left h.le]; linarith [min_le_left (y i) k]
        · rw [min_eq_right h]
          linarith [hco j hj i hi (hjk.trans_le h), min_le_right (y i) k]
      simp only [mul_sub, Finset.sum_sub_distrib] at key hmd
      linarith
  refine ⟨weak_iff_caps.2 hW, ?_⟩
  by_cases hp : ∃ j ∈ P, 0 < w j ∧ 0 < x j - y j
  · obtain ⟨j, hj, hwj, hd⟩ := hp
    left
    refine sup_iff_caps.2 ⟨hW, x j, Finset.sum_lt_sum (fun i hi => mul_le_mul_of_nonneg_left ?_ (hw i hi))
      ⟨j, hj, mul_lt_mul_of_pos_left (by rw [min_self]; exact (min_le_left _ _).trans_lt (by linarith)) hwj⟩⟩
    rcases le_total 0 (x i - y i) with h | h
    · exact min_le_min_right _ (by linarith)
    · have : x j ≤ x i := by
        by_contra hlt
        linarith [hco i hi j hj (not_le.1 hlt)]
      rw [min_eq_right this]; exact min_le_right _ _
  · push Not at hp
    right
    intro i hi hwi
    have hz : ∀ i ∈ P, w i * (x i - y i) ≤ 0 := fun i hi => by
      rcases eq_or_lt_of_le (hw i hi) with h | h
      · rw [← h, zero_mul]
      · exact mul_nonpos_of_nonneg_of_nonpos h.le (hp i hi h)
    have h0 := (Finset.sum_eq_zero_iff_of_nonpos hz).1 (le_antisymm (Finset.sum_nonpos hz) hmd) i hi
    rcases mul_eq_zero.1 h0 with h | h
    · exact absurd h hwi.ne'
    · linarith

theorem sup_or_same (hw : ∀ i ∈ P, 0 ≤ w i) (hco : ∀ i ∈ P, ∀ j ∈ P, x i < x j → x j - y j ≤ x i - y i)
    (hm : ∑ i ∈ P, w i * y i ≤ ∑ i ∈ P, w i * x i) : Sup P w x y ∨ ∀ i ∈ P, 0 < w i → x i = y i :=
  (weak_and_sup_or_same hw hco hm).2

theorem sup_iff_of_comonotone (hw : ∀ i ∈ P, 0 ≤ w i)
    (hco : ∀ i ∈ P, ∀ j ∈ P, x i < x j → x j - y j ≤ x i - y i) :
    Sup P w x y ↔ ∑ i ∈ P, w i * y i ≤ ∑ i ∈ P, w i * x i ∧ ¬ ∀ i ∈ P, 0 < w i → x i = y i := by
  refine ⟨fun h => ⟨h.1.mean, fun he => not_sup_of_same (fun i hi h0 => he i hi (lt_of_le_of_ne (hw i hi) h0.symm)) h⟩,
    fun h => (sup_or_same hw hco h.1).resolve_right h.2⟩

end Tables

section InContract

variable {W : World} {C : Contract W} {ι : Type*} {P : Finset ι} {w x y : ι → ℝ} {u v : C.State → W.Being → ℝ}

def OnLots (C : Contract W) (u v : C.State → W.Being → ℝ) (P : Finset ι) (w x y : ι → ℝ) : Prop :=
  ∃ k : ℕ → ℝ, ∃ r : ℕ → (ℝ → ℝ) → ℝ, ∀ᶠ T in atTop, 0 < k T ∧ ∀ φ,
    valueP C T φ u = k T * ∑ i ∈ P, w i * φ (x i) + r T φ ∧ valueP C T φ v = k T * ∑ i ∈ P, w i * φ (y i) + r T φ

theorem OnLots.symm (h : OnLots C u v P w x y) : OnLots C v u P w y x := by
  obtain ⟨k, r, h⟩ := h
  exact ⟨k, r, h.mono fun T hT => ⟨hT.1, fun φ => (hT.2 φ).symm⟩⟩

theorem prefersP_iff (h : OnLots C u v P w x y) : PrefersP C u v ↔ Weak P w x y := by
  obtain ⟨k, r, h⟩ := h
  constructor
  · intro hp φ hφ
    obtain ⟨T, h1, h2⟩ := (h.and hp).exists
    have := h2 φ hφ
    rw [(h1.2 φ).1, (h1.2 φ).2] at this
    exact le_of_mul_le_mul_left (by linarith) h1.1
  · intro hp
    refine h.mono fun T hT φ hφ => ?_
    rw [(hT.2 φ).1, (hT.2 φ).2]
    linarith [mul_le_mul_of_nonneg_left (hp φ hφ) hT.1.le]

theorem superiorP_iff (h : OnLots C u v P w x y) : SuperiorP C u v ↔ Sup P w x y := by
  unfold SuperiorP Sup
  rw [prefersP_iff h]
  obtain ⟨k, r, h⟩ := h
  refine and_congr_right fun _ => exists_congr fun φ => and_congr_right fun _ => ⟨fun hs => ?_, fun hs => ?_⟩
  · obtain ⟨T, h1, h2⟩ := (h.and hs).exists
    rw [(h1.2 φ).1, (h1.2 φ).2] at h2
    exact lt_of_mul_lt_mul_left (by linarith) h1.1.le
  · refine h.mono fun T hT => ?_
    rw [(hT.2 φ).1, (hT.2 φ).2]
    linarith [mul_lt_mul_of_pos_left hs hT.1]

theorem superior_iff {a b : C.Law} (h : OnLots C (C.welfare a) (C.welfare b) P w x y) :
    C.Superior a b ↔ Sup P w x y := superiorP_iff h

theorem OnLots.of_cells [Fintype ι] [DecidableEq ι] {G : Finset W.Being} (cell : C.State → W.Being → ι)
    (hu : ∀ s, ∀ b ∈ G, u s b = x (cell s b)) (hv : ∀ s, ∀ b ∈ G, v s b = y (cell s b))
    (ho : ∀ s b, b ∉ G → u s b = v s b) :
    OnLots C u v Finset.univ
      (fun i => ∑ q ∈ C.states ×ˢ G, if cell q.1 q.2 = i then C.prob q.1 * C.chance q.2 else 0) x y := by
  classical
  refine ⟨fun _ => 1, fun T φ => ∑ s ∈ C.states, ∑ b ∈ W.upto T \ G, C.prob s * C.chance b * φ (v s b), ?_⟩
  have key : ∀ (z : C.State → W.Being → ℝ) (m : ι → ℝ), (∀ s, ∀ b ∈ G, z s b = m (cell s b)) → ∀ T φ, G ⊆ W.upto T →
      valueP C T φ z = 1 * ∑ i, (∑ q ∈ C.states ×ˢ G, if cell q.1 q.2 = i then C.prob q.1 * C.chance q.2 else 0) *
        φ (m i) + ∑ s ∈ C.states, ∑ b ∈ W.upto T \ G, C.prob s * C.chance b * φ (z s b) := by
    intro z m hz T φ hT
    have e1 : ∑ i, (∑ q ∈ C.states ×ˢ G, if cell q.1 q.2 = i then C.prob q.1 * C.chance q.2 else 0) * φ (m i) =
        ∑ s ∈ C.states, ∑ b ∈ G, C.prob s * C.chance b * φ (z s b) := by
      simp only [Finset.sum_mul, ite_mul, zero_mul]
      rw [Finset.sum_comm, Finset.sum_product]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b hb => ?_
      rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _), hz s b hb]
    rw [one_mul, e1, ← Finset.sum_add_distrib]
    unfold Contract.valueP
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_sdiff hT, add_comm]
  filter_upwards [(Filter.eventually_all_finset G).2 fun c _ => eventually_ge_atTop (W.gen c)] with T hT
  have hsub : G ⊆ W.upto T := fun c hc => W.mem_upto.2 (hT c hc)
  refine ⟨one_pos, fun φ => ⟨?_, key v y hv T φ hsub⟩⟩
  rw [key u x hu T φ hsub]
  congr 1
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b hb => by rw [ho s b (Finset.mem_sdiff.1 hb).2]

noncomputable def mass [DecidableEq ι] (C : Contract W) (G : Finset W.Being) (role : C.State → W.Being → Option ι)
    (i : ι) : ℝ := ∑ q ∈ C.states ×ˢ G, if role q.1 q.2 = some i then C.prob q.1 * C.chance q.2 else 0

theorem mass_nonneg [DecidableEq ι] {G : Finset W.Being} {role : C.State → W.Being → Option ι} (i : ι) :
    0 ≤ mass C G role i :=
  Finset.sum_nonneg fun q _ => by split_ifs; exacts [(C.weight_pos q.1 q.2).le, le_rfl]

theorem mass_pos [DecidableEq ι] {G : Finset W.Being} {role : C.State → W.Being → Option ι} {i : ι} {s : C.State}
    {b : W.Being} (hb : b ∈ G) (h : role s b = some i) : 0 < mass C G role i :=
  Finset.sum_pos' (fun q _ => by split_ifs; exacts [(C.weight_pos q.1 q.2).le, le_rfl])
    ⟨(s, b), Finset.mem_product.2 ⟨C.mem_states s, hb⟩, by simp only [h, ite_true]; exact C.weight_pos s b⟩

theorem OnLots.of_roles [Fintype ι] [DecidableEq ι] {G : Finset W.Being} (role : C.State → W.Being → Option ι)
    (hG : ∀ s b, b ∉ G → role s b = none) (hu : ∀ s b i, role s b = some i → u s b = x i)
    (hv : ∀ s b i, role s b = some i → v s b = y i) (ho : ∀ s b, role s b = none → u s b = v s b) :
    OnLots C u v Finset.univ (mass C G role) x y := by
  classical
  refine ⟨fun _ => 1, fun T φ => ∑ s ∈ C.states, ∑ b ∈ W.upto T,
    if role s b = none then C.prob s * C.chance b * φ (v s b) else 0, ?_⟩
  have key : ∀ (z : C.State → W.Being → ℝ) (m : ι → ℝ), (∀ s b i, role s b = some i → z s b = m i) → ∀ T φ,
      G ⊆ W.upto T → valueP C T φ z = 1 * ∑ i, mass C G role i * φ (m i) + ∑ s ∈ C.states, ∑ b ∈ W.upto T,
        if role s b = none then C.prob s * C.chance b * φ (z s b) else 0 := by
    intro z m hz T φ hT
    have e1 : ∑ i, mass C G role i * φ (m i) = ∑ s ∈ C.states, ∑ b ∈ G,
        if role s b = none then 0 else C.prob s * C.chance b * φ (z s b) := by
      simp only [mass, Finset.sum_mul, ite_mul, zero_mul]
      rw [Finset.sum_comm, Finset.sum_product]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ => ?_
      rcases h : role s b with _ | j
      · simp
      · simp only [Option.some.injEq, Finset.sum_ite_eq, Finset.mem_univ, ite_true, reduceCtorEq, ite_false]
        rw [hz s b j h]
    have e2 : ∀ s, ∑ b ∈ G, (if role s b = none then 0 else C.prob s * C.chance b * φ (z s b)) =
        ∑ b ∈ W.upto T, if role s b = none then 0 else C.prob s * C.chance b * φ (z s b) := fun s =>
      Finset.sum_subset hT fun b _ hb => by rw [hG s b hb]; simp
    rw [one_mul, e1, ← Finset.sum_add_distrib]
    unfold Contract.valueP
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [e2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => by split_ifs <;> simp
  filter_upwards [(Filter.eventually_all_finset G).2 fun c _ => eventually_ge_atTop (W.gen c)] with T hT
  have hsub : G ⊆ W.upto T := fun c hc => W.mem_upto.2 (hT c hc)
  refine ⟨one_pos, fun φ => ⟨?_, key v y hv T φ hsub⟩⟩
  rw [key u x hu T φ hsub]
  congr 1
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ => by
    split_ifs with h
    · rw [ho s b h]
    · rfl

theorem OnLots.of_common {x y : C.State → ℝ} (b₀ : W.Being) (hu : ∀ s b, u s b = x s) (hv : ∀ s b, v s b = y s) :
    OnLots C u v C.states C.prob x y := by
  refine ⟨fun T => ∑ b ∈ W.upto T, C.chance b, fun _ _ => 0, eventually_atTop.2 ⟨W.gen b₀, fun T hT => ⟨?_, fun φ => ?_⟩⟩⟩
  · exact Finset.sum_pos (fun b _ => C.chance_pos b) ⟨b₀, W.mem_upto.2 hT⟩
  · have key : ∀ (z : C.State → W.Being → ℝ) (m : C.State → ℝ), (∀ s b, z s b = m s) →
        valueP C T φ z = (∑ b ∈ W.upto T, C.chance b) * ∑ s ∈ C.states, C.prob s * φ (m s) + 0 := by
      intro z m hz
      unfold Contract.valueP
      rw [add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun b _ => by rw [hz]; ring
    exact ⟨key u x hu, key v y hv⟩

theorem not_prefers_of_cap {l l' : C.Law} (k : ℝ) (h : ∀ s b, min (C.welfare l' s b) k ≤ min (C.welfare l s b) k)
    (hlt : ∃ s b, min (C.welfare l' s b) k < min (C.welfare l s b) k) : ¬ C.Prefers l' l := by
  intro hp
  obtain ⟨s, b, hb⟩ := hlt
  obtain ⟨T, h1, h2⟩ := (hp.and (eventually_ge_atTop (W.gen b))).exists
  refine absurd (h1 _ (chooser_min k)) (not_le.2 (Finset.sum_lt_sum (fun s' _ => Finset.sum_le_sum fun c _ =>
    mul_le_mul_of_nonneg_left (h s' c) (C.weight_pos s' c).le) ⟨s, C.mem_states s, Finset.sum_lt_sum (fun c _ =>
      mul_le_mul_of_nonneg_left (h s c) (C.weight_pos s c).le) ⟨b, W.mem_upto.2 h2, ?_⟩⟩))
  exact mul_lt_mul_of_pos_left hb (C.weight_pos s b)

theorem within_pair {a b : C.Law} (ha : a ∈ C.feasible) (hb : b ∈ C.feasible) :
    C.JustifiedWithin {a, b} a ↔ ¬ C.Superior b a := by
  constructor
  · exact fun h => h.2.2 b hb (Or.inr rfl)
  · refine fun h => ⟨ha, Or.inl rfl, fun l' _ hl' => ?_⟩
    rcases hl' with e | e
    · rw [e]; exact superior_irrefl _
    · rw [Set.mem_singleton_iff.1 e]; exact h

theorem od_singleton {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ} {compt : C.State → W.Being → Prop} {t : ℝ}
    (a : C.Law) : OrderOfDecision C A {a} compt t = {a} := by
  ext l
  refine ⟨fun h => h.1, fun h => ⟨h, fun m hm hd => ?_⟩⟩
  rw [Set.mem_singleton_iff.1 h, Set.mem_singleton_iff.1 hm] at hd
  obtain ⟨-, P, -, h1, h2⟩ := hd
  exact h2 h1

end InContract

end Lex.FiniteLots
