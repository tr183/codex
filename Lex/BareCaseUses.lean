import Lex.BareAtLeast
import Lex.ThirdHarmed

namespace Lex.BareCaseUses

open Contract Finset Filter FiniteLots BareAtLeast

variable {W : World} {C : Contract W} {l l' : C.Law}

section Tables

variable {ι : Type} [Fintype ι] {f : ι → C.Law} {w : ι → C.State → W.Being → ℝ} {i j : ι}

theorem superior_of_table (h : (drawn C f w).Superior i j) (hu : ∀ s b, w i s b ≤ C.welfare l' s b)
    (hv : ∀ s b, C.welfare l s b ≤ w j s b) : C.Superior l' l :=
  superiorP_mono (C := C) (u := w i) (v := w j) h hu hv

theorem not_superior_of_table (h : ¬ (drawn C f w).Superior i j) (hu : ∀ s b, C.welfare l' s b ≤ w i s b)
    (hv : ∀ s b, w j s b ≤ C.welfare l s b) : ¬ C.Superior l' l :=
  fun hs => h (superiorP_mono (C := C) (u := C.welfare l') (v := C.welfare l) hs hu hv)

theorem prefers_of_table (h : (drawn C f w).Prefers i j) (hu : ∀ s b, w i s b ≤ C.welfare l' s b)
    (hv : ∀ s b, C.welfare l s b ≤ w j s b) : C.Prefers l' l :=
  prefersP_mono (C := C) (u := w i) (v := w j) h hu hv

end Tables

theorem excused_of_bounds {cap : W.Being → Prop} {u v : C.State → W.Being → ℝ}
    (h : PrefersP C (C.apgProfile cap u) (C.apgProfile cap v)) (hu : ∀ s b, u s b ≤ C.welfare l' s b)
    (hv : ∀ s b, C.welfare l s b ≤ v s b) : ExcusedV C (C.apgProfile cap) l' l :=
  prefersP_mono h (apgProfile_mono cap hu) (apgProfile_mono cap hv)

theorem not_kept_of_superior (h : C.Superior l' l) (hf : l' ∈ C.feasible) {S : Set C.Law} (hS : ∀ m ∈ S, C.Justified m)
    (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ) (compt : C.State → W.Being → Prop) (t : ℝ) :
    l ∉ OrderOfDecision C A S compt t :=
  fun hk => (hS l hk.1).2 l' hf h

theorem not_in_cascade_of_superior (h : C.Superior l' l) (hf : l' ∈ C.feasible) (I : Institutions C) (t : ℝ) :
    l ∉ Contract.Cascade C I t :=
  fun hk => (Contract.cascade_justified hk).2 l' hf h

open Classical in

theorem check_not_kept (hf : l' ∈ C.feasible) (P : Finset W.Being) (stops : C.State → Prop) (harm : W.Being → ℝ)
    (cost : C.State → W.Being → ℝ) (hh : ∀ b ∈ P, 0 ≤ harm b) (hc0 : ∀ b ∈ P, ∀ s, 0 ≤ cost s b)
    (hin : ∀ b ∈ P, ∀ s, C.welfare l s b + (if stops s then harm b else 0) - cost s b ≤ C.welfare l' s b)
    (hout : ∀ b, b ∉ P → ∀ s, C.welfare l s b ≤ C.welfare l' s b)
    (hprog : ∀ b ∈ P, ∀ b' ∈ P, ∀ s s', stops s → 0 < harm b → 0 < cost s' b' →
      C.welfare l s b ≤ C.welfare l s' b' + (if stops s' then harm b' else 0) - cost s' b' ∧
        C.welfare l s b + harm b ≤ C.welfare l s' b' + (if stops s' then harm b' else 0))
    (hworth : ∑ s ∈ C.states, ∑ b ∈ P, C.prob s * C.chance b * cost s b <
      ∑ s ∈ C.states, ∑ b ∈ P, C.prob s * C.chance b * (if stops s then harm b else 0))
    {S : Set C.Law} (hS : ∀ m ∈ S, C.Justified m) (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ)
    (compt : C.State → W.Being → Prop) (t : ℝ) : ¬ C.Justified l ∧ l ∉ OrderOfDecision C A S compt t :=
  have h := check_enough P stops harm cost hh hc0 hin hout hprog hworth
  ⟨not_justified_of_superior hf h, not_kept_of_superior h hf hS A compt t⟩

theorem superior_decided {K R : (D : Contract W) → D.Law → D.Law → Prop}
    (hK : ∀ D a b, K D a b → (D.Superior a b ↔ R D a b)) :
    (∀ u v : C.State → W.Being → ℝ, K (pair C l' l u v) (true : Bool) (false : Bool) →
      R (pair C l' l u v) (true : Bool) (false : Bool) → (∀ s b, u s b ≤ C.welfare l' s b) →
      (∀ s b, C.welfare l s b ≤ v s b) → C.Superior l' l) ∧
    ∀ u v : C.State → W.Being → ℝ, K (pair C l' l u v) (true : Bool) (false : Bool) →
      ¬ R (pair C l' l u v) (true : Bool) (false : Bool) → (∀ s b, C.welfare l' s b ≤ u s b) →
      (∀ s b, v s b ≤ C.welfare l s b) → ¬ C.Superior l' l :=
  ⟨fun _ _ hc hR hu hv => superior_of_case (K := fun D a b => K D a b ∧ R D a b) (fun D a b h => (hK D a b h.1).2 h.2) ⟨hc, hR⟩ hu hv,
    fun _ _ hc hR hu hv => not_superior_of_case (K := fun D a b => K D a b ∧ ¬ R D a b)
      (fun D a b h hs => h.2 ((hK D a b h.1).1 hs)) ⟨hc, hR⟩ hu hv⟩

theorem prefers_decided {K R : (D : Contract W) → D.Law → D.Law → Prop}
    (hK : ∀ D a b, K D a b → (D.Prefers a b ↔ R D a b)) :
    (∀ u v : C.State → W.Being → ℝ, K (pair C l' l u v) (true : Bool) (false : Bool) →
      R (pair C l' l u v) (true : Bool) (false : Bool) → (∀ s b, u s b ≤ C.welfare l' s b) →
      (∀ s b, C.welfare l s b ≤ v s b) → C.Prefers l' l) ∧
    ∀ u v : C.State → W.Being → ℝ, K (pair C l' l u v) (true : Bool) (false : Bool) →
      ¬ R (pair C l' l u v) (true : Bool) (false : Bool) → (∀ s b, C.welfare l' s b ≤ u s b) →
      (∀ s b, v s b ≤ C.welfare l s b) → ¬ C.Prefers l' l :=
  ⟨fun _ _ hc hR hu hv => prefers_of_case (K := fun D a b => K D a b ∧ R D a b) (fun D a b h => (hK D a b h.1).2 h.2) ⟨hc, hR⟩ hu hv,
    fun u v hc hR hu hv hs => hR ((hK _ _ _ hc).1
      (pair_prefers.2 (prefersP_mono (C := C) (u := C.welfare l') (v := C.welfare l) hs hu hv)))⟩

section Lots

variable {ι : Type*} [Fintype ι] {wt x y : ι → ℝ} {c : ℝ} {e : ι → W.Being}

theorem mass_pos [Nonempty C.State] : 0 < ∑ s ∈ C.states, C.prob s :=
  Finset.sum_pos (fun s _ => C.prob_pos s) ⟨Classical.arbitrary _, C.mem_states _⟩

theorem onLots_of_beings [Nonempty C.State] (he : Function.Injective e) (hc : 0 < c) (hw : ∀ i, C.chance (e i) = c * wt i)
    {u v : C.State → W.Being → ℝ} (hu : ∀ s i, u s (e i) = x i) (hv : ∀ s i, v s (e i) = y i)
    (ho : ∀ s b, (∀ i, e i ≠ b) → u s b = v s b) : OnLots C u v univ wt x y := by
  classical
  obtain ⟨k, r, h⟩ := BareAnyTwo.onLots (C := C) (u := u) (v := v) (univ.map ⟨e, he⟩) fun s b hb =>
    ho s b fun i hi => hb (mem_map.2 ⟨i, mem_univ _, hi⟩)
  have key : ∀ (φ : ℝ → ℝ) (z : C.State → W.Being → ℝ) (q : ι → ℝ), (∀ s i, z s (e i) = q i) →
      ∑ p ∈ C.states ×ˢ univ.map ⟨e, he⟩, C.prob p.1 * C.chance p.2 * φ (z p.1 p.2) =
        (∑ s ∈ C.states, C.prob s) * c * ∑ i, wt i * φ (q i) := by
    intro φ z q hz
    rw [Finset.sum_product, mul_assoc, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_map, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    show C.prob s * C.chance (e i) * φ (z s (e i)) = _
    rw [hz, hw]; ring
  refine ⟨fun T => k T * ((∑ s ∈ C.states, C.prob s) * c), r, h.mono fun T hT => ⟨mul_pos hT.1 (mul_pos mass_pos hc), fun φ => ?_⟩⟩
  have h1 := (hT.2 φ).1
  have h2 := (hT.2 φ).2
  rw [key φ u x hu] at h1
  rw [key φ v y hv] at h2
  constructor
  · rw [h1]; ring
  · rw [h2]; ring

theorem superior_of_beings [Nonempty C.State] (he : Function.Injective e) (hc : 0 < c) (hw : ∀ i, C.chance (e i) = c * wt i)
    (hx : ∀ s i, x i ≤ C.welfare l' s (e i)) (hy : ∀ s i, C.welfare l s (e i) ≤ y i)
    (ho : ∀ s b, (∀ i, e i ≠ b) → C.welfare l s b ≤ C.welfare l' s b) (h : Sup univ wt x y) : C.Superior l' l := by
  classical
  let u : C.State → W.Being → ℝ := fun s => Function.extend e x (C.welfare l s)
  let v : C.State → W.Being → ℝ := fun s => Function.extend e y (C.welfare l s)
  have hu : ∀ s i, u s (e i) = x i := fun s i => he.extend_apply x _ i
  have hv : ∀ s i, v s (e i) = y i := fun s i => he.extend_apply y _ i
  have hu' : ∀ s b, (∀ i, e i ≠ b) → u s b = C.welfare l s b := fun s b hb =>
    Function.extend_apply' _ _ _ fun ⟨i, hi⟩ => hb i hi
  have hv' : ∀ s b, (∀ i, e i ≠ b) → v s b = C.welfare l s b := fun s b hb =>
    Function.extend_apply' _ _ _ fun ⟨i, hi⟩ => hb i hi
  have hs : SuperiorP C u v :=
    (superiorP_iff (onLots_of_beings he hc hw hu hv fun s b hb => by rw [hu' s b hb, hv' s b hb])).2 h
  refine superiorP_mono (C := C) hs (fun s b => ?_) fun s b => ?_
  · by_cases hb : ∃ i, e i = b
    · obtain ⟨i, rfl⟩ := hb; rw [hu]; exact hx s i
    · have hb' : ∀ i, e i ≠ b := fun i hi => hb ⟨i, hi⟩
      rw [hu' s b hb']; exact ho s b hb'
  · by_cases hb : ∃ i, e i = b
    · obtain ⟨i, rfl⟩ := hb; rw [hv]; exact hy s i
    · rw [hv' s b fun i hi => hb ⟨i, hi⟩]

theorem ban_superior_facts [Nonempty C.State] {a b₁ b₂ : W.Being} (h1 : a ≠ b₁) (h2 : a ≠ b₂) (h3 : b₁ ≠ b₂)
    (hc1 : C.chance b₁ = C.chance a) (hc2 : C.chance b₂ = C.chance a) {x y z g d k : ℝ}
    (hx1 : y - d ≤ x) (hx2 : z - k ≤ x) (hd : 0 ≤ d) (hk : 0 ≤ k) (hg : g < d + k)
    (ha : ∀ s, x ≤ C.welfare l' s a) (hb : ∀ s, y ≤ C.welfare l' s b₁) (hz : ∀ s, z ≤ C.welfare l' s b₂)
    (ha' : ∀ s, C.welfare l s a ≤ x + g) (hb' : ∀ s, C.welfare l s b₁ ≤ y - d) (hz' : ∀ s, C.welfare l s b₂ ≤ z - k)
    (ho : ∀ s b, b ≠ a → b ≠ b₁ → b ≠ b₂ → C.welfare l s b ≤ C.welfare l' s b) : C.Superior l' l := by
  have he : Function.Injective ![a, b₁, b₂] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Ne, eq_comm]
  refine superior_of_beings (c := C.chance a) (wt := ![1, 1, 1]) (x := ![x, y, z]) (y := ![x + g, y - d, z - k]) he
    (C.chance_pos a) (fun i => by fin_cases i <;> simp [hc1, hc2]) (fun s i => ?_) (fun s i => ?_) (fun s b hb => ?_) ?_
  · fin_cases i
    · exact ha s
    · exact hb s
    · exact hz s
  · fin_cases i
    · exact ha' s
    · exact hb' s
    · exact hz' s
  · exact ho s b (fun h => hb 0 h.symm) (fun h => hb 1 h.symm) fun h => hb 2 h.symm
  ·
    let u : C.State → W.Being → ℝ := fun _ => Function.extend ![a, b₁, b₂] ![x, y, z] fun _ => 0
    let v : C.State → W.Being → ℝ := fun _ => Function.extend ![a, b₁, b₂] ![x + g, y - d, z - k] fun _ => 0
    have H : OnLots C u v univ ![1, 1, 1] ![x, y, z] ![x + g, y - d, z - k] :=
      onLots_of_beings he (C.chance_pos a) (fun i => by fin_cases i <;> simp [hc1, hc2])
        (fun _ i => he.extend_apply _ _ i) (fun _ i => he.extend_apply _ _ i) fun s b hb => by
          show Function.extend _ _ _ b = Function.extend _ _ _ b
          rw [Function.extend_apply' _ _ _ fun ⟨i, hi⟩ => hb i hi, Function.extend_apply' _ _ _ fun ⟨i, hi⟩ => hb i hi]
    exact (superiorP_iff H).1 (ThirdHarmed.ban_superior (C := pair C l' l u v) (m := (true : Bool)) (n := (false : Bool))
      one_pos hx1 hx2 hd hk hg H)

end Lots

end Lex.BareCaseUses

#print axioms Lex.BareCaseUses.superior_of_table
#print axioms Lex.BareCaseUses.not_superior_of_table
#print axioms Lex.BareCaseUses.prefers_of_table
#print axioms Lex.BareCaseUses.excused_of_bounds
#print axioms Lex.BareCaseUses.not_kept_of_superior
#print axioms Lex.BareCaseUses.not_in_cascade_of_superior
#print axioms Lex.BareCaseUses.check_not_kept
#print axioms Lex.BareCaseUses.superior_decided
#print axioms Lex.BareCaseUses.prefers_decided
#print axioms Lex.BareCaseUses.onLots_of_beings
#print axioms Lex.BareCaseUses.superior_of_beings
#print axioms Lex.BareCaseUses.ban_superior_facts
