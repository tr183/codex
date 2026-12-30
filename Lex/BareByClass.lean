import Lex.BareFacts
import Lex.BareCredit
import Lex.BareAnyStart

namespace Lex.BareByClass

open Finset Contract FiniteLots BareExchange
open Lex.SmallTable (mk)

variable {W : World} {C : Contract W} {G : Finset W.Being} {l l' : C.Law}

def Undone (C : Contract W) (G : Finset W.Being) (l l' : C.Law) (g c : C.State → W.Being → ℝ) : Prop :=
  (∀ s, ∀ b ∈ G, C.welfare l' s b = C.welfare l s b - g s b + c s b) ∧ ∀ s, ∀ b ∈ G, 0 ≤ g s b ∧ 0 ≤ c s b

theorem Undone.gains {g c : C.State → W.Being → ℝ} (h : Undone C G l l' g c) {s : C.State} {b : W.Being} (hb : b ∈ G) (hlt : C.welfare l s b < C.welfare l' s b) :
    0 < c s b := by have := h.1 s b hb; have := (h.2 s b hb).1; linarith

theorem Undone.pays {g c : C.State → W.Being → ℝ} (h : Undone C G l l' g c) {s : C.State} {b : W.Being} (hb : b ∈ G) (hlt : C.welfare l' s b < C.welfare l s b) :
    0 < g s b := by have := h.1 s b hb; have := (h.2 s b hb).2; linarith

theorem undone_by_sorts {K : Type*} [DecidableEq K] (κ : C.State × W.Being → K) {g c : C.State → W.Being → ℝ} (h : Undone C G l l' g c)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hord : ∀ s, ∀ a ∈ G, ∀ s', ∀ b ∈ G, κ (s, a) = κ (s', b) → C.welfare l s a < C.welfare l' s a → C.welfare l' s' b < C.welfare l s' b →
      C.welfare l s a ≤ C.welfare l' s' b ∧ C.welfare l' s a ≤ C.welfare l s' b)
    (hm : ∀ k, ∑ i ∈ posG C G with κ i = k, wtP C i * g i.1 i.2 ≤ ∑ i ∈ posG C G with κ i = k, wtP C i * c i.1 i.2)
    (hs : (∃ k, ∑ i ∈ posG C G with κ i = k, wtP C i * g i.1 i.2 < ∑ i ∈ posG C G with κ i = k, wtP C i * c i.1 i.2) ∨
      ∃ s, ∃ a ∈ G, C.welfare l s a < C.welfare l' s a ∧ ∀ s', ∀ b ∈ G, κ (s', b) = κ (s, a) → C.welfare l' s' b < C.welfare l s' b → C.welfare l s a < C.welfare l' s' b) :
    C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  have e : ∀ k, ∑ i ∈ posG C G with κ i = k, wtP C i * lev C l' i = ∑ i ∈ posG C G with κ i = k, wtP C i * lev C l i +
      (∑ i ∈ posG C G with κ i = k, wtP C i * c i.1 i.2 - ∑ i ∈ posG C G with κ i = k, wtP C i * g i.1 i.2) := fun k => by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    show wtP C i * C.welfare l' i.1 i.2 = wtP C i * C.welfare l i.1 i.2 + _
    rw [h.1 i.1 i.2 (Finset.mem_product.1 (Finset.mem_filter.1 hi).1).2]; ring
  refine superior_of_exchange κ (lev C l) hout (fun φ _ => le_rfl) (fun i hi j hj hij h1 h2 => ?_) (fun k => by rw [e]; linarith [hm k]) ?_
  · exact hord i.1 i.2 (Finset.mem_product.1 hi).2 j.1 j.2 (Finset.mem_product.1 hj).2 hij h1 h2
  · rcases hs with ⟨k, hk⟩ | ⟨s, a, ha, h1, h2⟩
    · exact Or.inl ⟨k, by rw [e]; linarith⟩
    · exact Or.inr ⟨(s, a), Finset.mem_product.2 ⟨C.mem_states s, ha⟩, h1, fun j hj hκ hj2 => h2 j.1 j.2 (Finset.mem_product.1 hj).2 hκ hj2⟩

theorem among_alike {g c : C.State → W.Being → ℝ} (h : Undone C G l l' g c) (hone : ∀ s, ∀ b ∈ G, g s b = 0 ∨ c s b = 0)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hm : ∀ k : ℝ, ∑ i ∈ posG C G with C.welfare l' i.1 i.2 = k, wtP C i * g i.1 i.2 ≤ ∑ i ∈ posG C G with C.welfare l' i.1 i.2 = k, wtP C i * c i.1 i.2)
    (hs : ∃ s, ∃ b ∈ G, 0 < c s b) : C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  classical
  have key : ∀ s, ∀ a ∈ G, ∀ s', ∀ b ∈ G, C.welfare l' s a = C.welfare l' s' b → C.welfare l s a < C.welfare l' s a → C.welfare l' s' b < C.welfare l s' b →
      C.welfare l s a < C.welfare l' s' b ∧ C.welfare l' s a < C.welfare l s' b := fun s a _ s' b _ e h1 h2 => ⟨e ▸ h1, e ▸ h2⟩
  refine undone_by_sorts (fun i => C.welfare l' i.1 i.2) h hout (fun s a ha s' b hb e h1 h2 => ⟨(key s a ha s' b hb e h1 h2).1.le, (key s a ha s' b hb e h1 h2).2.le⟩) hm (Or.inr ?_)
  obtain ⟨s, a, ha, hc⟩ := hs
  have h1 : C.welfare l s a < C.welfare l' s a := by
    rw [h.1 s a ha]; rcases hone s a ha with h0 | h0 <;> linarith
  exact ⟨s, a, ha, h1, fun s' b hb e h2 => (key s a ha s' b hb e.symm h1 h2).1⟩

theorem as_often [DecidableEq W.Being] {g c : C.State → W.Being → ℝ} (h : Undone C G l l' g c) (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hown : ∀ b ∈ G, ∀ s s', C.welfare l s b < C.welfare l' s b → C.welfare l' s' b < C.welfare l s' b →
      C.welfare l s b < C.welfare l' s' b ∧ C.welfare l' s b ≤ C.welfare l s' b)
    (hm : ∀ b ∈ G, ∑ s ∈ C.states, C.prob s * g s b ≤ ∑ s ∈ C.states, C.prob s * c s b)
    (hs : ∃ s, ∃ b ∈ G, C.welfare l s b < C.welfare l' s b) : C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  refine undone_by_sorts (fun i => i.2) h hout (fun s a ha s' b _ e h1 h2 => ?_) (fun b => ?_) (Or.inr ?_)
  · dsimp only at e; subst e; exact ⟨(hown a ha s s' h1 h2).1.le, (hown a ha s s' h1 h2).2⟩
  · by_cases hb : b ∈ G
    · rw [sum_being hb, sum_being hb]
      have e : ∀ f : C.State → W.Being → ℝ, ∑ s ∈ C.states, wtP C (s, b) * f s b = C.chance b * ∑ s ∈ C.states, C.prob s * f s b := fun f => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by simp only [wtP]; ring
      rw [e, e]; exact mul_le_mul_of_nonneg_left (hm b hb) (C.chance_pos b).le
    · have : (posG C G).filter (fun q => q.2 = b) = ∅ := Finset.filter_eq_empty_iff.2 fun q hq h => hb (h ▸ (Finset.mem_product.1 hq).2)
      simp [this]
  · obtain ⟨s, a, ha, h1⟩ := hs
    exact ⟨s, a, ha, h1, fun s' b _ e h2 => by dsimp only at e; subst e; exact (hown b ha s s' h1 h2).1⟩

theorem by_and_large (hout : ∀ s b, b ∉ G → C.welfare l' s b = C.welfare l s b) : C.Prefers l' l ↔
    ∀ k, ∑ i ∈ posG C G, wtP C i * max (min (C.welfare l i.1 i.2) k - min (C.welfare l' i.1 i.2) k) 0 ≤
      ∑ i ∈ posG C G, wtP C i * max (min (C.welfare l' i.1 i.2) k - min (C.welfare l i.1 i.2) k) 0 := by
  rw [BareCredit.test_iff hout]
  refine forall_congr' fun k => ?_
  have e : ∑ i ∈ posG C G, wtP C i * min (C.welfare l' i.1 i.2) k - ∑ i ∈ posG C G, wtP C i * min (C.welfare l i.1 i.2) k =
      ∑ i ∈ posG C G, wtP C i * max (min (C.welfare l' i.1 i.2) k - min (C.welfare l i.1 i.2) k) 0 -
        ∑ i ∈ posG C G, wtP C i * max (min (C.welfare l i.1 i.2) k - min (C.welfare l' i.1 i.2) k) 0 := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    generalize min (C.welfare l' i.1 i.2) k = p
    generalize min (C.welfare l i.1 i.2) k = q
    rcases le_total p q with h | h
    · rw [max_eq_right (by linarith : p - q ≤ 0), max_eq_left (by linarith : (0 : ℝ) ≤ q - p)]; ring
    · rw [max_eq_left (by linarith : (0 : ℝ) ≤ p - q), max_eq_right (by linarith : q - p ≤ 0)]; ring
  constructor <;> intro h
  · have h' : ∑ i ∈ posG C G, wtP C i * min (C.welfare l i.1 i.2) k ≤ ∑ i ∈ posG C G, wtP C i * min (C.welfare l' i.1 i.2) k := h
    linarith
  · show ∑ i ∈ posG C G, wtP C i * min (C.welfare l i.1 i.2) k ≤ ∑ i ∈ posG C G, wtP C i * min (C.welfare l' i.1 i.2) k
    linarith

theorem by_and_large_superior (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (h : ∀ k, ∑ i ∈ posG C G, wtP C i * max (min (C.welfare l i.1 i.2) k - min (C.welfare l' i.1 i.2) k) 0 ≤
      ∑ i ∈ posG C G, wtP C i * max (min (C.welfare l' i.1 i.2) k - min (C.welfare l i.1 i.2) k) 0)
    (hs : ∃ k, ∑ i ∈ posG C G, wtP C i * max (min (C.welfare l i.1 i.2) k - min (C.welfare l' i.1 i.2) k) 0 <
      ∑ i ∈ posG C G, wtP C i * max (min (C.welfare l' i.1 i.2) k - min (C.welfare l i.1 i.2) k) 0) :
    C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  have e : ∀ k, ∑ i ∈ posG C G, wtP C i * min (C.welfare l' i.1 i.2) k - ∑ i ∈ posG C G, wtP C i * min (C.welfare l i.1 i.2) k =
      ∑ i ∈ posG C G, wtP C i * max (min (C.welfare l' i.1 i.2) k - min (C.welfare l i.1 i.2) k) 0 -
        ∑ i ∈ posG C G, wtP C i * max (min (C.welfare l i.1 i.2) k - min (C.welfare l' i.1 i.2) k) 0 := fun k => by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    generalize min (C.welfare l' i.1 i.2) k = p
    generalize min (C.welfare l i.1 i.2) k = q
    rcases le_total p q with h | h
    · rw [max_eq_right (by linarith : p - q ≤ 0), max_eq_left (by linarith : (0 : ℝ) ≤ q - p)]; ring
    · rw [max_eq_left (by linarith : (0 : ℝ) ≤ p - q), max_eq_right (by linarith : q - p ≤ 0)]; ring
  have hS : C.Superior l' l := superior_of_table hout (sup_iff_caps.2 ⟨fun k => ?_, ?_⟩)
  · exact ⟨hS, fun hf => not_justified_of_superior hf hS⟩
  · show ∑ i ∈ posG C G, wtP C i * min (C.welfare l i.1 i.2) k ≤ ∑ i ∈ posG C G, wtP C i * min (C.welfare l' i.1 i.2) k
    linarith [e k, h k]
  · obtain ⟨k, hk⟩ := hs
    refine ⟨k, ?_⟩
    show ∑ i ∈ posG C G, wtP C i * min (C.welfare l i.1 i.2) k < ∑ i ∈ posG C G, wtP C i * min (C.welfare l' i.1 i.2) k
    linarith [e k]

theorem one_pair_case {x y : W.Being} (hxy : x ≠ y) (hch : C.chance x = C.chance y) (h : ∀ s, BareFacts.Facts C l l' x y s)
    (hrest : ∀ s b, b ≠ x → b ≠ y → C.welfare l s b ≤ C.welfare l' s b) (k : ℝ) [DecidableEq W.Being] :
    ∑ i ∈ posG C {x, y}, wtP C i * max (min (C.welfare l i.1 i.2) k - min (C.welfare l' i.1 i.2) k) 0 ≤
      ∑ i ∈ posG C {x, y}, wtP C i * max (min (C.welfare l' i.1 i.2) k - min (C.welfare l i.1 i.2) k) 0 := by
  rw [Finset.sum_product, Finset.sum_product]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [Finset.sum_pair hxy, Finset.sum_pair hxy]
  simp only [wtP, hch]
  obtain ⟨h1, h2, h3⟩ := h s
  have hw : 0 ≤ C.prob s * C.chance y := (C.weight_pos s y).le
  generalize C.welfare l s x = a at *
  generalize C.welfare l' s x = a' at *
  generalize C.welfare l s y = b at *
  generalize C.welfare l' s y = b' at *
  have key : max (min a k - min a' k) 0 + max (min b k - min b' k) 0 ≤ max (min a' k - min a k) 0 + max (min b' k - min b k) 0 := by
    rcases lt_or_ge a' a with ha | ha
    · have h4 := h3 ha
      simp only [min_def, max_def]; split_ifs <;> linarith
    · simp only [min_def, max_def]; split_ifs <;> linarith
  nlinarith [mul_le_mul_of_nonneg_left key hw]

noncomputable def wB : Bool → Fin 3 → Fin 5 → ℝ := fun l s b =>
  if l then (![4, 10, 6, 6, 0] : Fin 5 → ℝ) b
  else (![![6, 8, 6, 6, 0], ![2, 12, 6, 6, 0], ![4, 10, 7, 4, 0]] : Fin 3 → Fin 5 → ℝ) s b

noncomputable def gB : Fin 3 → Fin 5 → ℝ := ![![2, 0, 0, 0, 0], ![0, 2, 0, 0, 0], ![0, 0, 1, 0, 0]]
noncomputable def cB : Fin 3 → Fin 5 → ℝ := ![![0, 2, 0, 0, 0], ![2, 0, 0, 0, 0], ![0, 0, 0, 2, 0]]

theorem numbers_richer : (mk wB).Superior true false ∧ ¬ (mk wB).Justified false ∧ ¬ BareFacts.Facts (mk wB) false true (0 : Fin 5) 1 (0 : Fin 3) := by
  have h4 : ∀ (s : Fin 3) (b : Fin 5), b ∈ ({0, 1, 2, 3} : Finset (Fin 5)) → wB true s b = wB false s b - gB s b + cB s b := fun s b hb => by
    fin_cases s <;> fin_cases hb <;> norm_num [wB, gB, cB, Matrix.cons_val_two, Matrix.cons_val_three]
  have h5 : ∀ (s : Fin 3) (b : Fin 5), b ∈ ({0, 1, 2, 3} : Finset (Fin 5)) → 0 ≤ gB s b ∧ 0 ≤ cB s b := fun s b hb => by
    fin_cases s <;> fin_cases hb <;> norm_num [gB, cB, Matrix.cons_val_two, Matrix.cons_val_three]
  have h6 : ∀ (s : Fin 3) (b : Fin 5), b ∈ ({0, 1, 2, 3} : Finset (Fin 5)) → gB s b = 0 ∨ cB s b = 0 := fun s b hb => by
    fin_cases s <;> fin_cases hb <;> norm_num [gB, cB, Matrix.cons_val_two, Matrix.cons_val_three]
  have h7 : ∀ (s : Fin 3) (b : Fin 5), b ∉ ({0, 1, 2, 3} : Finset (Fin 5)) → wB false s b ≤ wB true s b := fun s b hb => by
    obtain rfl : b = 4 := by revert hb; revert b; decide
    fin_cases s <;> norm_num [wB, Matrix.cons_val_two, Matrix.cons_val_three]
  have hrow : ∀ (f : Fin 3 × Fin 5 → ℝ), ∑ i ∈ posG (mk wB) ({0, 1, 2, 3} : Finset (Fin 5)), f i =
      ∑ s : Fin 3, (f (s, 0) + f (s, 1) + f (s, 2) + f (s, 3)) := fun f => by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]; ring
  have h8 : ∀ k : ℝ, ∑ i ∈ posG (mk wB) ({0, 1, 2, 3} : Finset (Fin 5)) with (mk wB).welfare true i.1 i.2 = k, wtP (mk wB) i * gB i.1 i.2 ≤
      ∑ i ∈ posG (mk wB) ({0, 1, 2, 3} : Finset (Fin 5)) with (mk wB).welfare true i.1 i.2 = k, wtP (mk wB) i * cB i.1 i.2 := fun k => by
    rw [Finset.sum_filter, Finset.sum_filter, hrow, hrow, Fin.sum_univ_three, Fin.sum_univ_three]
    show (if wB true 0 0 = k then (1 : ℝ) * 1 * gB 0 0 else 0) + (if wB true 0 1 = k then (1 : ℝ) * 1 * gB 0 1 else 0) + (if wB true 0 2 = k then (1 : ℝ) * 1 * gB 0 2 else 0) +
        (if wB true 0 3 = k then (1 : ℝ) * 1 * gB 0 3 else 0) +
      ((if wB true 1 0 = k then (1 : ℝ) * 1 * gB 1 0 else 0) + (if wB true 1 1 = k then (1 : ℝ) * 1 * gB 1 1 else 0) + (if wB true 1 2 = k then (1 : ℝ) * 1 * gB 1 2 else 0) +
        (if wB true 1 3 = k then (1 : ℝ) * 1 * gB 1 3 else 0)) +
      ((if wB true 2 0 = k then (1 : ℝ) * 1 * gB 2 0 else 0) + (if wB true 2 1 = k then (1 : ℝ) * 1 * gB 2 1 else 0) + (if wB true 2 2 = k then (1 : ℝ) * 1 * gB 2 2 else 0) +
        (if wB true 2 3 = k then (1 : ℝ) * 1 * gB 2 3 else 0)) ≤
      (if wB true 0 0 = k then (1 : ℝ) * 1 * cB 0 0 else 0) + (if wB true 0 1 = k then (1 : ℝ) * 1 * cB 0 1 else 0) + (if wB true 0 2 = k then (1 : ℝ) * 1 * cB 0 2 else 0) +
        (if wB true 0 3 = k then (1 : ℝ) * 1 * cB 0 3 else 0) +
      ((if wB true 1 0 = k then (1 : ℝ) * 1 * cB 1 0 else 0) + (if wB true 1 1 = k then (1 : ℝ) * 1 * cB 1 1 else 0) + (if wB true 1 2 = k then (1 : ℝ) * 1 * cB 1 2 else 0) +
        (if wB true 1 3 = k then (1 : ℝ) * 1 * cB 1 3 else 0)) +
      ((if wB true 2 0 = k then (1 : ℝ) * 1 * cB 2 0 else 0) + (if wB true 2 1 = k then (1 : ℝ) * 1 * cB 2 1 else 0) + (if wB true 2 2 = k then (1 : ℝ) * 1 * cB 2 2 else 0) +
        (if wB true 2 3 = k then (1 : ℝ) * 1 * cB 2 3 else 0))
    norm_num [wB, gB, cB, Matrix.cons_val_two, Matrix.cons_val_three]
    split_ifs <;> norm_num
  have r := among_alike (C := mk wB) (G := ({0, 1, 2, 3} : Finset (Fin 5))) (l := false) (l' := true) (g := gB) (c := cB) ⟨h4, h5⟩ h6 h7 h8
    ⟨(0 : Fin 3), (1 : Fin 5), by decide, by norm_num [cB]⟩
  refine ⟨r.1, r.2 (Set.mem_univ _), fun h => ?_⟩
  have h1 := h.2.2 (by show wB true 0 0 < wB false 0 0; norm_num [wB])
  change wB false 0 1 ≤ wB true 0 0 at h1
  norm_num [wB] at h1

end Lex.BareByClass

#print axioms Lex.BareByClass.undone_by_sorts
#print axioms Lex.BareByClass.among_alike
#print axioms Lex.BareByClass.as_often
#print axioms Lex.BareByClass.by_and_large
#print axioms Lex.BareByClass.by_and_large_superior
#print axioms Lex.BareByClass.one_pair_case
#print axioms Lex.BareByClass.numbers_richer
