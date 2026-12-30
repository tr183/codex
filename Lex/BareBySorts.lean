import Lex.BareAtCost
import Lex.BareByClass

namespace Lex.BareBySorts

open Finset Contract FiniteLots BareExchange
open Lex.SmallTable (mk)

variable {W : World} {C : Contract W} {G : Finset W.Being} {l l' : C.Law}

noncomputable def part {K : Type*} (C : Contract W) (l l' : C.Law) (κ : C.State × W.Being → K) (top : K → ℝ) (i : C.State × W.Being) : ℝ :=
  if lev C l i < lev C l' i then max (lev C l i) (min (lev C l' i) (top (κ i))) else lev C l' i

variable {K : Type*} {κ : C.State × W.Being → K} {top : K → ℝ}

theorem part_le (i : C.State × W.Being) : part C l l' κ top i ≤ lev C l' i := by
  unfold part; split_ifs with h
  · exact max_le h.le (min_le_left _ _)
  · exact le_rfl

theorem part_eq (i : C.State × W.Being) : part C l l' κ top i =
    lev C l i + max (min (lev C l' i) (top (κ i)) - lev C l i) 0 - max (lev C l i - lev C l' i) 0 := by
  unfold part; split_ifs with h
  · rw [max_eq_right (by linarith : lev C l i - lev C l' i ≤ 0)]
    rcases le_total (lev C l i) (min (lev C l' i) (top (κ i))) with h1 | h1
    · rw [max_eq_right h1, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h1, max_eq_right (by linarith)]; ring
  · push Not at h
    have : min (lev C l' i) (top (κ i)) ≤ lev C l i := (min_le_left _ _).trans h
    rw [max_eq_right (by linarith : min (lev C l' i) (top (κ i)) - lev C l i ≤ 0), max_eq_left (by linarith)]; ring

theorem part_order (htop : ∀ s, ∀ b ∈ G, C.welfare l' s b < C.welfare l s b → top (κ (s, b)) ≤ C.welfare l s b)
    (hord : ∀ s, ∀ a ∈ G, ∀ s', ∀ b ∈ G, κ (s, a) = κ (s', b) → C.welfare l s a < C.welfare l' s a → C.welfare l' s' b < C.welfare l s' b → C.welfare l s a ≤ C.welfare l' s' b)
    (k : K) [DecidableEq K] : ∀ i ∈ (posG C G).filter (κ · = k), ∀ j ∈ (posG C G).filter (κ · = k), lev C l i < part C l l' κ top i → part C l l' κ top j < lev C l j →
      lev C l i ≤ part C l l' κ top j ∧ part C l l' κ top i ≤ lev C l j := fun i hi j hj h1 h2 => by
  obtain ⟨hi1, hi2⟩ := Finset.mem_filter.1 hi
  obtain ⟨hj1, hj2⟩ := Finset.mem_filter.1 hj
  have hi' := (Finset.mem_product.1 hi1).2
  have hj' := (Finset.mem_product.1 hj1).2
  have ha : lev C l i < lev C l' i := h1.trans_le (part_le i)
  have hb : lev C l' j < lev C l j := by
    by_contra hc
    push Not at hc
    rcases hc.lt_or_eq with h | h
    · have : lev C l j ≤ part C l l' κ top j := by unfold part; rw [ite_eq_left h]; exact le_max_left _ _
      linarith
    · have : part C l l' κ top j = lev C l' j := by unfold part; rw [ite_eq_right (by linarith)]
      linarith
  have ej : part C l l' κ top j = lev C l' j := by unfold part; rw [ite_eq_right (by linarith)]
  refine ⟨by rw [ej]; exact hord i.1 i.2 hi' j.1 j.2 hj' (hi2.trans hj2.symm) ha hb, ?_⟩
  have ht : top (κ i) ≤ lev C l j := by rw [hi2, ← hj2]; exact htop j.1 j.2 hj' hb
  have hlt : lev C l i ≤ lev C l j := (hord i.1 i.2 hi' j.1 j.2 hj' (hi2.trans hj2.symm) ha hb).trans hb.le
  unfold part; rw [ite_eq_left ha]
  exact max_le hlt ((min_le_right _ _).trans ht)

theorem part_sum [DecidableEq K] (hm : ∀ k, ∑ i ∈ posG C G with κ i = k, wtP C i * max (lev C l i - lev C l' i) 0 ≤ ∑ i ∈ posG C G with κ i = k, wtP C i * max (min (lev C l' i) (top k) - lev C l i) 0) (k : K) :
    ∑ i ∈ posG C G with κ i = k, wtP C i * lev C l i ≤ ∑ i ∈ posG C G with κ i = k, wtP C i * part C l l' κ top i := by
  have e : ∑ i ∈ posG C G with κ i = k, wtP C i * part C l l' κ top i = ∑ i ∈ posG C G with κ i = k, wtP C i * lev C l i +
      (∑ i ∈ posG C G with κ i = k, wtP C i * max (min (lev C l' i) (top k) - lev C l i) 0 - ∑ i ∈ posG C G with κ i = k, wtP C i * max (lev C l i - lev C l' i) 0) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [part_eq, (Finset.mem_filter.1 hi).2]; ring
  rw [e]; linarith [hm k]

theorem sorted_prefers [DecidableEq K] (κ : C.State × W.Being → K) (top : K → ℝ) (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (htop : ∀ s, ∀ b ∈ G, C.welfare l' s b < C.welfare l s b → top (κ (s, b)) ≤ C.welfare l s b)
    (hord : ∀ s, ∀ a ∈ G, ∀ s', ∀ b ∈ G, κ (s, a) = κ (s', b) → C.welfare l s a < C.welfare l' s a → C.welfare l' s' b < C.welfare l s' b → C.welfare l s a ≤ C.welfare l' s' b)
    (hm : ∀ k, ∑ i ∈ posG C G with κ i = k, wtP C i * max (lev C l i - lev C l' i) 0 ≤ ∑ i ∈ posG C G with κ i = k, wtP C i * max (min (lev C l' i) (top k) - lev C l i) 0) :
    C.Prefers l' l := by
  refine prefers_of_table hout (weak_trans (y := part C l l' κ top) (fun φ hφ => Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hφ.1 (part_le i)) (wtP_nonneg i)) ?_)
  exact weak_of_classes κ fun k => ExchangeMoves.exchange_weak (fun i _ => wtP_nonneg i) (part_order htop hord k) (part_sum hm k)

theorem sorted_superior [DecidableEq K] (κ : C.State × W.Being → K) (top : K → ℝ) (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (htop : ∀ s, ∀ b ∈ G, C.welfare l' s b < C.welfare l s b → top (κ (s, b)) ≤ C.welfare l s b)
    (hord : ∀ s, ∀ a ∈ G, ∀ s', ∀ b ∈ G, κ (s, a) = κ (s', b) → C.welfare l s a < C.welfare l' s a → C.welfare l' s' b < C.welfare l s' b → C.welfare l s a ≤ C.welfare l' s' b)
    (hm : ∀ k, ∑ i ∈ posG C G with κ i = k, wtP C i * max (lev C l i - lev C l' i) 0 ≤ ∑ i ∈ posG C G with κ i = k, wtP C i * max (min (lev C l' i) (top k) - lev C l i) 0)
    (hs : (∃ k, ∑ i ∈ posG C G with κ i = k, wtP C i * max (lev C l i - lev C l' i) 0 < ∑ i ∈ posG C G with κ i = k, wtP C i * max (min (lev C l' i) (top k) - lev C l i) 0) ∨
      ∃ s, ∃ a ∈ G, C.welfare l s a < C.welfare l' s a ∧ ∀ s', ∀ b ∈ G, κ (s', b) = κ (s, a) → C.welfare l' s' b < C.welfare l s' b → C.welfare l s a < C.welfare l' s' b) :
    C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  have h1 : Weak (posG C G) (wtP C) (lev C l') (part C l l' κ top) := fun φ hφ => Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hφ.1 (part_le i)) (wtP_nonneg i)
  have h2 : ∀ k, Weak ((posG C G).filter (κ · = k)) (wtP C) (part C l l' κ top) (lev C l) := fun k =>
    ExchangeMoves.exchange_weak (fun i _ => wtP_nonneg i) (part_order htop hord k) (part_sum hm k)
  have hS : Sup (posG C G) (wtP C) (lev C l') (lev C l) := by
    rcases hs with ⟨k, hk⟩ | ⟨s, a, ha, hlt, hlo⟩
    · refine sup_of_weak_sup h1 (sup_of_classes κ h2 ⟨k, ExchangeMoves.exchange_sup (fun i _ => wtP_nonneg i) (part_order htop hord k) (part_sum hm k) (Or.inl ?_)⟩)
      have e : ∑ i ∈ posG C G with κ i = k, wtP C i * part C l l' κ top i = ∑ i ∈ posG C G with κ i = k, wtP C i * lev C l i +
          (∑ i ∈ posG C G with κ i = k, wtP C i * max (min (lev C l' i) (top k) - lev C l i) 0 - ∑ i ∈ posG C G with κ i = k, wtP C i * max (lev C l i - lev C l' i) 0) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [part_eq, (Finset.mem_filter.1 hi).2]; ring
      rw [e]; linarith
    · have hmem : (s, a) ∈ posG C G := Finset.mem_product.2 ⟨C.mem_states s, ha⟩
      by_cases ht : lev C l (s, a) < part C l l' κ top (s, a)
      · refine sup_of_weak_sup h1 (sup_of_classes κ h2 ⟨κ (s, a), ExchangeMoves.exchange_sup (fun i _ => wtP_nonneg i) (part_order htop hord _) (part_sum hm _)
          (Or.inr ⟨(s, a), Finset.mem_filter.2 ⟨hmem, rfl⟩, C.weight_pos s a, ht, fun j hj hj2 => ?_⟩)⟩)
        obtain ⟨hj1, hjk⟩ := Finset.mem_filter.1 hj
        have hb : lev C l' j < lev C l j := by
          by_contra hc
          push Not at hc
          rcases hc.lt_or_eq with h | h
          · have : lev C l j ≤ part C l l' κ top j := by unfold part; rw [ite_eq_left h]; exact le_max_left _ _
            linarith
          · have : part C l l' κ top j = lev C l' j := by unfold part; rw [ite_eq_right (by linarith)]
            linarith
        have ej : part C l l' κ top j = lev C l' j := by unfold part; rw [ite_eq_right (by linarith)]
        rw [ej]; exact hlo j.1 j.2 (Finset.mem_product.1 hj1).2 hjk hb
      · refine sup_of_sup_weak (sup_of_le (fun i _ => wtP_nonneg i) (fun i _ => part_le i) hmem (C.weight_pos s a) ((not_lt.1 ht).trans_lt hlt)) (weak_of_classes κ h2)
  have := superior_of_table hout hS
  exact ⟨this, fun hf => not_justified_of_superior hf this⟩

theorem facts_case [DecidableEq W.Being] [DecidableEq C.State] {x y : W.Being} (hxy : x ≠ y) (hch : C.chance x = C.chance y) (h : ∀ s, BareFacts.Facts C l l' x y s) :
    (∀ s, ∀ b ∈ ({x, y} : Finset W.Being), C.welfare l' s b < C.welfare l s b → C.welfare l s x ≤ C.welfare l s b) ∧
    (∀ s, ∀ a ∈ ({x, y} : Finset W.Being), ∀ s', ∀ b ∈ ({x, y} : Finset W.Being), s = s' → C.welfare l s a < C.welfare l' s a → C.welfare l' s' b < C.welfare l s' b → C.welfare l s a ≤ C.welfare l' s' b) ∧
    ∀ k, ∑ i ∈ posG C {x, y} with i.1 = k, wtP C i * max (lev C l i - lev C l' i) 0 ≤ ∑ i ∈ posG C {x, y} with i.1 = k, wtP C i * max (min (lev C l' i) (C.welfare l k x) - lev C l i) 0 := by
  refine ⟨fun s b hb hlt => ?_, fun s a ha s' b hb e h1 h2 => ?_, fun k => ?_⟩
  · rcases Finset.mem_insert.1 hb with rfl | hb
    · exact le_rfl
    · rw [Finset.mem_singleton.1 hb] at hlt; exact absurd (h s).2.1 (not_le.2 hlt)
  · subst e
    rcases Finset.mem_insert.1 hb with rfl | hb
    · rcases Finset.mem_insert.1 ha with rfl | ha
      · exact absurd h1 (not_lt.2 h2.le)
      · rw [Finset.mem_singleton.1 ha]; exact (h s).2.2 h2
    · rw [Finset.mem_singleton.1 hb] at h2; exact absurd (h s).2.1 (not_le.2 h2)
  · have e : ∀ f : C.State × W.Being → ℝ, ∑ i ∈ posG C {x, y} with i.1 = k, f i = f (k, x) + f (k, y) := fun f => by
      rw [Finset.sum_filter, Finset.sum_product]
      rw [Finset.sum_eq_single k (fun s _ hs => Finset.sum_eq_zero fun b _ => ite_eq_right hs) (fun hk => absurd (C.mem_states k) hk)]
      rw [Finset.sum_pair hxy]; simp
    rw [e, e]
    obtain ⟨h1, h2, h3⟩ := h k
    have hw : 0 ≤ C.prob k * C.chance y := (C.weight_pos k y).le
    have key : max (C.welfare l k x - C.welfare l' k x) 0 + max (C.welfare l k y - C.welfare l' k y) 0 ≤
        max (min (C.welfare l' k x) (C.welfare l k x) - C.welfare l k x) 0 + max (min (C.welfare l' k y) (C.welfare l k x) - C.welfare l k y) 0 := by
      rw [max_eq_right (by linarith : C.welfare l k y - C.welfare l' k y ≤ 0), add_zero]
      rcases lt_or_ge (C.welfare l' k x) (C.welfare l k x) with ha | ha
      · have h4 := h3 ha
        rw [max_eq_left (by linarith : (0 : ℝ) ≤ C.welfare l k x - C.welfare l' k x)]
        refine le_trans ?_ (le_add_of_nonneg_left (le_max_right _ _))
        refine le_trans ?_ (le_max_left _ _)
        rcases le_total (C.welfare l' k y) (C.welfare l k x) with h5 | h5
        · rw [min_eq_left h5]; linarith
        · rw [min_eq_right h5]; linarith
      · rw [max_eq_right (by linarith : C.welfare l k x - C.welfare l' k x ≤ 0)]
        exact add_nonneg (le_max_right _ _) (le_max_right _ _)
    show C.prob k * C.chance x * _ + C.prob k * C.chance y * _ ≤ C.prob k * C.chance x * _ + C.prob k * C.chance y * _
    rw [hch]
    nlinarith [mul_le_mul_of_nonneg_left key hw]

theorem compensation_case [DecidableEq W.Being] {k : W.Being} {R : Finset W.Being} {y d : ℝ} (hC : Torts.Compensation C l l' k R y d)
    (hU : ∑ s ∈ C.states, C.prob s * C.chance k * d ≤ ∑ s ∈ C.states, ∑ v ∈ R, C.prob s * C.chance v * (C.welfare l' s v - C.welfare l s v)) : C.Prefers l' l := by
  have hk : ∀ s, ∀ b ∈ insert k R, C.welfare l' s b < C.welfare l s b → b = k := fun s b hb hlt => by
    rcases Finset.mem_insert.1 hb with rfl | hb
    · rfl
    · exact absurd (hC.gain s b hb) (not_le.2 hlt)
  refine sorted_prefers (G := insert k R) (fun _ => ()) (fun _ => y) (fun s b hb => (hC.outside s b (fun e => hb (e ▸ Finset.mem_insert_self _ _)) (fun e => hb (Finset.mem_insert_of_mem e))).ge)
    (fun s b hb hlt => by rw [hk s b hb hlt, hC.payer]) (fun s a ha s' b hb _ h1 h2 => ?_) (fun u => ?_)
  · rw [hk s' b hb h2, hC.payer']
    rcases Finset.mem_insert.1 ha with rfl | ha
    · rw [hC.payer, hC.payer'] at h1; linarith [hC.pays]
    · exact h1.le.trans (hC.order s a ha)
  · rw [Finset.filter_true_of_mem (fun _ _ => Subsingleton.elim _ _), Finset.sum_product, Finset.sum_product]
    have e1 : ∀ s, ∑ b ∈ insert k R, wtP C (s, b) * max (lev C l (s, b) - lev C l' (s, b)) 0 = C.prob s * C.chance k * d := fun s => by
      rw [Finset.sum_insert hC.notin, Finset.sum_eq_zero (fun v hv => ?_), add_zero]
      · show C.prob s * C.chance k * max (C.welfare l s k - C.welfare l' s k) 0 = _
        rw [hC.payer, hC.payer', sub_sub_cancel, max_eq_left hC.pays]
      · show C.prob s * C.chance v * max (C.welfare l s v - C.welfare l' s v) 0 = 0
        rw [max_eq_right (by linarith [hC.gain s v hv]), mul_zero]
    have e2 : ∀ s, ∑ v ∈ R, C.prob s * C.chance v * (C.welfare l' s v - C.welfare l s v) ≤ ∑ b ∈ insert k R, wtP C (s, b) * max (min (lev C l' (s, b)) y - lev C l (s, b)) 0 := fun s => by
      rw [Finset.sum_insert hC.notin]
      refine le_trans (Finset.sum_le_sum fun v hv => ?_) (le_add_of_nonneg_left (mul_nonneg (C.weight_pos s k).le (le_max_right _ _)))
      show C.prob s * C.chance v * _ ≤ C.prob s * C.chance v * max (min (C.welfare l' s v) y - C.welfare l s v) 0
      rw [min_eq_left (by linarith [hC.order s v hv, hC.pays])]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) (C.weight_pos s v).le
    rw [Finset.sum_congr rfl fun s _ => e1 s]
    exact hU.trans (Finset.sum_le_sum fun s _ => e2 s)

theorem regressive_case [DecidableEq C.State] {m : ℝ} (h : Contract.RegressiveTransfer C G l l' m) :
    (∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) ∧ (∀ s, ∀ b ∈ G, C.welfare l' s b < C.welfare l s b → m ≤ C.welfare l s b) ∧
    (∀ s, ∀ a ∈ G, ∀ s', ∀ b ∈ G, s = s' → C.welfare l s a < C.welfare l' s a → C.welfare l' s' b < C.welfare l s' b → C.welfare l s a ≤ C.welfare l' s' b) ∧
    ∀ k, ∑ i ∈ posG C G with i.1 = k, wtP C i * max (lev C l i - lev C l' i) 0 ≤ ∑ i ∈ posG C G with i.1 = k, wtP C i * max (min (lev C l' i) m - lev C l i) 0 := by
  have hs : ∀ s b, Sorted m (C.welfare l s b) (C.welfare l' s b) := h.regressive
  have hi : ∀ s b, C.welfare l' s b < C.welfare l s b → m ≤ C.welfare l' s b := fun s b => (hs s b).1
  have lo : ∀ s b, C.welfare l s b < C.welfare l' s b → C.welfare l' s b ≤ m := fun s b => (hs s b).2
  refine ⟨fun s b hb => (h.outside s b hb).le, fun s b _ hlt => (hi s b hlt).trans hlt.le, fun s a _ s' b _ _ h1 h2 => h1.le.trans ((lo s a h1).trans (hi s' b h2)), fun k => ?_⟩
  have e : ∀ f : C.State × W.Being → ℝ, ∑ i ∈ posG C G with i.1 = k, f i = ∑ b ∈ G, f (k, b) := fun f => by
    rw [Finset.sum_filter, Finset.sum_product, Finset.sum_eq_single k (fun s _ hs => Finset.sum_eq_zero fun b _ => ite_eq_right hs) (fun hk => absurd (C.mem_states k) hk)]
    exact Finset.sum_congr rfl fun b _ => ite_eq_left rfl
  rw [e, e]
  have h0 := mul_le_mul_of_nonneg_left (h.zeroSum k) (C.prob_pos k).le
  rw [mul_zero, Finset.mul_sum] at h0
  have e2 : ∑ b ∈ G, wtP C (k, b) * max (lev C l (k, b) - lev C l' (k, b)) 0 - ∑ b ∈ G, wtP C (k, b) * max (min (lev C l' (k, b)) m - lev C l (k, b)) 0 =
      ∑ b ∈ G, C.prob k * (C.chance b * (C.welfare l k b - C.welfare l' k b)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    show C.prob k * C.chance b * max (C.welfare l k b - C.welfare l' k b) 0 - C.prob k * C.chance b * max (min (C.welfare l' k b) m - C.welfare l k b) 0 = _
    rcases lt_trichotomy (C.welfare l k b) (C.welfare l' k b) with hlt | heq | hlt
    · rw [max_eq_right (by linarith), min_eq_left (lo k b hlt), max_eq_left (by linarith)]; ring
    · rw [heq, max_eq_left (by linarith), max_eq_right (by linarith [min_le_left (C.welfare l' k b) m])]; ring
    · rw [max_eq_left (by linarith), max_eq_right (by linarith [min_le_left (C.welfare l' k b) m])]; ring
  linarith

theorem at_cost_case {spared cost : C.State → W.Being → ℝ} (h : ∀ s, ∀ b ∈ G, C.welfare l' s b = C.welfare l s b + spared s b - cost s b)
    (hend : ∀ s, ∀ a ∈ G, cost s a < spared s a → ∀ s', ∀ b ∈ G, spared s' b < cost s' b → C.welfare l' s a ≤ C.welfare l' s' b) :
    ∀ s, ∀ a ∈ G, ∀ s', ∀ b ∈ G, C.welfare l s a < C.welfare l' s a → C.welfare l' s' b < C.welfare l s' b →
      C.welfare l s a ≤ C.welfare l' s' b ∧ min (C.welfare l' s a) (C.welfare l s' b) = C.welfare l' s a := fun s a ha s' b hb h1 h2 => by
  have := hend s a ha (by have := h s a ha; linarith) s' b hb (by have := h s' b hb; linarith)
  exact ⟨h1.le.trans this, min_eq_left (this.trans h2.le)⟩

noncomputable def wS : Bool → Fin 3 → Fin 5 → ℝ := fun l _ b =>
  if b = 0 then (if l then 8 else 10) else if b = 1 then (if l then 9 else 6) else if b = 2 then (if l then 3 else 4) else if b = 3 then (if l then 3 else 1) else 0

def kS : Fin 3 × Fin 5 → Bool := fun i => decide (i.2 = 0 ∨ i.2 = 1)

theorem numbers_sorts : (mk wS).Superior true false ∧ ¬ (mk wS).Justified false ∧ wS true 0 0 < wS true 0 1 ∧ wS true 0 2 < wS true 0 1 := by
  have hrow : ∀ (k : Bool) (f : Fin 3 × Fin 5 → ℝ), ∑ i ∈ posG (mk wS) ({0, 1, 2, 3} : Finset (Fin 5)) with kS i = k, f i =
      ∑ s : Fin 3, ((if kS (s, 0) = k then f (s, 0) else 0) + (if kS (s, 1) = k then f (s, 1) else 0) + (if kS (s, 2) = k then f (s, 2) else 0) + (if kS (s, 3) = k then f (s, 3) else 0)) := fun k f => by
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]; ring
  have e20 : (2 : Fin 5) ≠ 0 := by decide
  have e21 : (2 : Fin 5) ≠ 1 := by decide
  have e30 : (3 : Fin 5) ≠ 0 := by decide
  have e31 : (3 : Fin 5) ≠ 1 := by decide
  have e32 : (3 : Fin 5) ≠ 2 := by decide
  have r := sorted_superior (C := mk wS) (G := ({0, 1, 2, 3} : Finset (Fin 5))) (l := false) (l' := true) kS (fun k => if k then 10 else 4)
    (fun s b hb => by
      obtain rfl : b = 4 := by revert hb; revert b; decide
      show wS false s 4 ≤ wS true s 4
      norm_num [wS])
    (fun s b hb h => by
      show (if kS (s, b) then (10 : ℝ) else 4) ≤ wS false s b
      change wS true s b < wS false s b at h
      fin_cases hb <;> first
        | (exfalso; norm_num [wS, e20, e21, e30, e31, e32] at h; done)
        | norm_num [wS, kS, e20, e21, e30, e31, e32])
    (fun s a ha s' b hb hk h1 h2 => by
      show wS false s a ≤ wS true s' b
      change wS false s a < wS true s a at h1
      change wS true s' b < wS false s' b at h2
      fin_cases ha <;> fin_cases hb <;> first
        | (exfalso; norm_num [wS, e20, e21, e30, e31, e32] at h1; done)
        | (exfalso; norm_num [wS, e20, e21, e30, e31, e32] at h2; done)
        | (exfalso; norm_num [kS, e20, e21, e30, e31, e32] at hk; done)
        | norm_num [wS, e20, e21, e30, e31, e32])
    (fun k => by
      rw [hrow, hrow]
      refine Finset.sum_le_sum fun s _ => ?_
      show (if kS (s, 0) = k then (1 : ℝ) * 1 * max (wS false s 0 - wS true s 0) 0 else 0) + (if kS (s, 1) = k then (1 : ℝ) * 1 * max (wS false s 1 - wS true s 1) 0 else 0) +
          (if kS (s, 2) = k then (1 : ℝ) * 1 * max (wS false s 2 - wS true s 2) 0 else 0) + (if kS (s, 3) = k then (1 : ℝ) * 1 * max (wS false s 3 - wS true s 3) 0 else 0) ≤
        (if kS (s, 0) = k then (1 : ℝ) * 1 * max (min (wS true s 0) (if k then 10 else 4) - wS false s 0) 0 else 0) +
          (if kS (s, 1) = k then (1 : ℝ) * 1 * max (min (wS true s 1) (if k then 10 else 4) - wS false s 1) 0 else 0) +
          (if kS (s, 2) = k then (1 : ℝ) * 1 * max (min (wS true s 2) (if k then 10 else 4) - wS false s 2) 0 else 0) +
          (if kS (s, 3) = k then (1 : ℝ) * 1 * max (min (wS true s 3) (if k then 10 else 4) - wS false s 3) 0 else 0)
      cases k <;> norm_num [wS, kS, e20, e21, e30, e31, e32])
    (Or.inr ⟨(0 : Fin 3), (3 : Fin 5), by decide, by show wS false 0 3 < wS true 0 3; norm_num [wS, e30, e31, e32], fun s' b hb hk h2 => by
      show wS false 0 3 < wS true s' b
      change wS true s' b < wS false s' b at h2
      fin_cases hb <;> first
        | (exfalso; norm_num [wS, e20, e21, e30, e31, e32] at h2; done)
        | (exfalso; norm_num [kS, e20, e21, e30, e31, e32] at hk; done)
        | norm_num [wS, e20, e21, e30, e31, e32]⟩)
  exact ⟨r.1, r.2 (Set.mem_univ _), by norm_num [wS], by norm_num [wS, e20, e21]⟩

end Lex.BareBySorts

#print axioms Lex.BareBySorts.sorted_prefers
#print axioms Lex.BareBySorts.sorted_superior
#print axioms Lex.BareBySorts.facts_case
#print axioms Lex.BareBySorts.regressive_case
#print axioms Lex.BareBySorts.compensation_case
#print axioms Lex.BareBySorts.at_cost_case
#print axioms Lex.BareBySorts.numbers_sorts
