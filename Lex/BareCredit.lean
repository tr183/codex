import Lex.BareExchange
import Lex.BareAnyTwo
import Lex.SmallTable

namespace Lex.BareCredit

open Finset Contract FiniteLots BareExchange

variable {W : World} {C : Contract W} {G : Finset W.Being} {l l' : C.Law} {K : Type*} [DecidableEq K]

theorem floorP (grp : W.Being → K) (t : K → ℝ) {u v : C.State → W.Being → ℝ} (hout : ∀ s b, b ∉ G → v s b ≤ u s b)
    (hgain : ∀ s, ∀ b ∈ G, v s b < u s b → u s b ≤ t (grp b)) (hpay : ∀ s, ∀ b ∈ G, u s b < v s b → t (grp b) ≤ u s b)
    (hsum : ∀ k, ∑ q ∈ posG C G with grp q.2 = k, wtP C q * v q.1 q.2 ≤ ∑ q ∈ posG C G with grp q.2 = k, wtP C q * u q.1 q.2)
    (hs : ∃ s, ∃ b ∈ G, v s b < u s b) : SuperiorP C u v := by
  have hx : ∀ k, ∀ i ∈ (posG C G).filter (fun q => grp q.2 = k), ∀ j ∈ (posG C G).filter (fun q => grp q.2 = k),
      v i.1 i.2 < u i.1 i.2 → u j.1 j.2 < v j.1 j.2 → v i.1 i.2 ≤ u j.1 j.2 ∧ u i.1 i.2 ≤ v j.1 j.2 := fun k i hi j hj h1 h2 => by
    obtain ⟨hi, ei⟩ := Finset.mem_filter.1 hi
    obtain ⟨hj, ej⟩ := Finset.mem_filter.1 hj
    have a := hgain i.1 i.2 (Finset.mem_product.1 hi).2 h1
    have b := hpay j.1 j.2 (Finset.mem_product.1 hj).2 h2
    rw [ei] at a; rw [ej] at b
    exact ⟨h1.le.trans (a.trans b), a.trans (b.trans h2.le)⟩
  obtain ⟨s, b, hb, hlt⟩ := hs
  have hi : ((s, b) : C.State × W.Being) ∈ posG C G := Finset.mem_product.2 ⟨C.mem_states s, hb⟩
  refine superiorP_of_table hout (sup_of_classes (fun q => grp q.2)
    (fun k => ExchangeMoves.exchange_weak (fun i _ => wtP_nonneg i) (hx k) (hsum k)) ⟨grp b, ?_⟩)
  refine ExchangeMoves.exchange_sup (fun i _ => wtP_nonneg i) (hx _) (hsum _)
    (Or.inr ⟨(s, b), Finset.mem_filter.2 ⟨hi, rfl⟩, C.weight_pos s b, hlt, fun j hj h2 => ?_⟩)
  obtain ⟨hj, ej⟩ := Finset.mem_filter.1 hj
  have a := hgain s b hb hlt
  have b' := hpay j.1 j.2 (Finset.mem_product.1 hj).2 h2
  rw [ej] at b'
  exact hlt.trans_le (a.trans b')

theorem floor_superior (grp : W.Being → K) (t : K → ℝ) (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hgain : ∀ s, ∀ b ∈ G, C.welfare l s b < C.welfare l' s b → C.welfare l' s b ≤ t (grp b))
    (hpay : ∀ s, ∀ b ∈ G, C.welfare l' s b < C.welfare l s b → t (grp b) ≤ C.welfare l' s b)
    (hsum : ∀ k, ∑ q ∈ posG C G with grp q.2 = k, wtP C q * C.welfare l q.1 q.2 ≤
      ∑ q ∈ posG C G with grp q.2 = k, wtP C q * C.welfare l' q.1 q.2)
    (hs : ∃ s, ∃ b ∈ G, C.welfare l s b < C.welfare l' s b) : C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  have h : C.Superior l' l := floorP grp t hout hgain hpay hsum hs
  exact ⟨h, fun hf => not_justified_of_superior hf h⟩

theorem floor_superiorAPG {cap : W.Being → Prop} (grp : W.Being → K) (t : K → ℝ)
    (hout : ∀ s b, b ∉ G → C.apgProfile cap (C.welfare l) s b ≤ C.apgProfile cap (C.welfare l') s b)
    (hgain : ∀ s, ∀ b ∈ G, C.apgProfile cap (C.welfare l) s b < C.apgProfile cap (C.welfare l') s b →
      C.apgProfile cap (C.welfare l') s b ≤ t (grp b))
    (hpay : ∀ s, ∀ b ∈ G, C.apgProfile cap (C.welfare l') s b < C.apgProfile cap (C.welfare l) s b →
      t (grp b) ≤ C.apgProfile cap (C.welfare l') s b)
    (hsum : ∀ k, ∑ q ∈ posG C G with grp q.2 = k, wtP C q * C.apgProfile cap (C.welfare l) q.1 q.2 ≤
      ∑ q ∈ posG C G with grp q.2 = k, wtP C q * C.apgProfile cap (C.welfare l') q.1 q.2)
    (hs : ∃ s, ∃ b ∈ G, C.apgProfile cap (C.welfare l) s b < C.apgProfile cap (C.welfare l') s b) :
    C.SuperiorAPG cap l' l ∧ (l' ∈ C.feasible → ¬ C.JustifiedAPG cap l) := by
  have h : C.SuperiorAPG cap l' l := floorP grp t hout hgain hpay hsum hs
  exact ⟨h, fun hf hj => hj.2 l' hf h⟩

theorem cut_case [DecidableEq W.Being] {t : W.Being → ℝ} (h : Contract.Cut C G l l' t) {b₀ : W.Being} (hb₀ : b₀ ∈ G) {s₀ : C.State}
    (hs₀ : C.welfare l s₀ b₀ < t b₀) : C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  refine floor_superior (G := G) (fun b => b) t (fun s b hb => (h.others s b hb).ge)
    (fun s b hb hlt => (h.only_at_floor s b hb hlt).le) (fun s b hb _ => h.floor s b hb) (fun k => ?_)
    ⟨s₀, b₀, hb₀, hs₀.trans_le (h.floor s₀ b₀ hb₀)⟩
  by_cases hk : k ∈ G
  · rw [sum_being hk fun q => wtP C q * C.welfare l q.1 q.2, sum_being hk fun q => wtP C q * C.welfare l' q.1 q.2]
    have := mul_le_mul_of_nonneg_left (h.mean k hk) (C.chance_pos k).le
    rw [Finset.mul_sum, Finset.mul_sum] at this
    refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_)) <;>
      exact Finset.sum_congr rfl fun s _ => by dsimp only [wtP]; ring
  · have e : (posG C G).filter (fun q => q.2 = k) = ∅ := Finset.filter_eq_empty_iff.2 fun q hq e =>
      hk (e ▸ (Finset.mem_product.1 hq).2)
    rw [e]; simp

theorem regressive_case {m : ℝ} (h : Contract.RegressiveTransfer C G l l' m) : C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  obtain ⟨s₀, b₀, hlt⟩ := h.loses
  have hb₀ : b₀ ∈ G := by
    by_contra hb; exact hlt.ne (h.outside s₀ b₀ hb)
  refine floor_superior (G := G) (fun _ => ()) (fun _ => m) (fun s b hb => (h.outside s b hb).le) (fun s b _ hlt => ?_) (fun s b _ hlt => ?_)
    (fun _ => ?_) ⟨s₀, b₀, hb₀, hlt⟩
  · exact (h.regressive s b).2 hlt
  · exact (h.regressive s b).1 hlt
  · rw [Finset.filter_true_of_mem fun _ _ => rfl, Finset.sum_product, Finset.sum_product]
    refine Finset.sum_le_sum fun s _ => ?_
    have a := mul_le_mul_of_nonneg_left (h.zeroSum s) (C.prob_pos s).le
    rw [mul_zero, Finset.mul_sum] at a
    rw [← sub_nonpos, ← Finset.sum_sub_distrib]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun b _ => ?_)) a
    dsimp only [wtP]; ring

theorem test_iff (hout : ∀ s b, b ∉ G → C.welfare l' s b = C.welfare l s b) : C.Prefers l' l ↔
    ∀ k, ∑ i ∈ C.states ×ˢ G, C.prob i.1 * C.chance i.2 * min (C.welfare l i.1 i.2) k ≤
      ∑ i ∈ C.states ×ˢ G, C.prob i.1 * C.chance i.2 * min (C.welfare l' i.1 i.2) k := BareAnyTwo.prefers_iff_caps hout

section Numbers

open SmallTable

noncomputable def wC : Bool → Fin 3 → Fin 5 → ℝ := fun l s b =>
  if b = 0 then (if l then (if s = 0 then 5 else 9) else (if s = 0 then 2 else 10))
  else if b = 1 then (if l ∧ s = 0 then 7 else 8) else 0

theorem numbers : (mk wC).Superior true false ∧ ¬ (mk wC).Justified false ∧
    (∀ t, ¬ Contract.Cut (mk wC) {(0 : Fin 5)} false true t) ∧ ∀ t, ¬ Contract.Cut (mk wC) {(0 : Fin 5), 1} false true t := by
  have h := floor_superior (C := mk wC) (G := {(0 : Fin 5), 1}) (l := false) (l' := true) (fun _ => ()) (fun _ => (5 : ℝ))
    (fun s b hb => by
      show wC false s b ≤ wC true s b
      fin_cases b <;> simp_all [wC])
    (fun s b hb hlt => by
      change wC false s b < wC true s b at hlt
      show wC true s b ≤ 5
      fin_cases s <;> fin_cases b <;> simp_all [wC] <;> norm_num at hlt)
    (fun s b hb hlt => by
      show (5 : ℝ) ≤ wC true s b
      fin_cases s <;> fin_cases b <;> simp_all [wC] <;> norm_num)
    (fun _ => by
      rw [Finset.filter_true_of_mem fun _ _ => rfl, Finset.sum_product, Finset.sum_product]
      show ∑ s : Fin 3, ∑ b ∈ ({0, 1} : Finset (Fin 5)), 1 * 1 * wC false s b ≤ ∑ s : Fin 3, ∑ b ∈ ({0, 1} : Finset (Fin 5)), 1 * 1 * wC true s b
      simp only [Fin.sum_univ_three, Finset.sum_pair (show (0 : Fin 5) ≠ 1 by decide)]
      norm_num [wC])
    ⟨(0 : Fin 3), (0 : Fin 5), by decide, by show wC false 0 0 < wC true 0 0; norm_num [wC]⟩
  refine ⟨h.1, h.2 trivial, fun t ht => ?_, fun t ht => ?_⟩
  · have := ht.others (0 : Fin 3) (1 : Fin 5) (by decide)
    change wC true 0 1 = wC false 0 1 at this
    norm_num [wC] at this
  · have := ht.mean (1 : Fin 5) (by decide)
    change ∑ s : Fin 3, 1 * wC false s 1 ≤ ∑ s : Fin 3, 1 * wC true s 1 at this
    simp only [Fin.sum_univ_three] at this
    norm_num [wC] at this

noncomputable def wI : Bool → Fin 3 → Fin 5 → ℝ := fun l s b =>
  if b = 0 then (if l then (if s = 0 then 5 else 9) else (if s = 0 then 2 else 10))
  else if b = 1 then (if l then (if s = 0 then 6 else 9) else 8) else 0

theorem numbers_interest : (mk wI).Superior true false := by
  have hout : ∀ s b, b ∉ ({(0 : Fin 5), 1} : Finset (Fin 5)) → (mk wI).welfare true s b = (mk wI).welfare false s b := fun s b hb => by
    show wI true s b = wI false s b
    fin_cases b <;> simp_all [wI]
  have hsum : ∀ (l : Bool) (φ : ℝ → ℝ), ∑ i ∈ (mk wI).states ×ˢ ({(0 : Fin 5), 1} : Finset (Fin 5)),
      (mk wI).prob i.1 * (mk wI).chance i.2 * φ ((mk wI).welfare l i.1 i.2) =
        ∑ s : Fin 3, ∑ b ∈ ({0, 1} : Finset (Fin 5)), 1 * 1 * φ (wI l s b) := fun l φ => Finset.sum_product _ _ _
  refine superior_of_table (G := {(0 : Fin 5), 1}) (fun s b hb => (hout s b hb).ge) ⟨?_, id, chooser_id, ?_⟩
  · refine (BareAnyTwo.prefers_iff_caps hout |>.trans weak_iff_caps.symm).1 ((test_iff hout).2 fun k => ?_)
    rw [hsum false fun x => min x k, hsum true fun x => min x k]
    simp only [Fin.sum_univ_three, Finset.sum_pair (show (0 : Fin 5) ≠ 1 by decide)]
    simp only [wI, Bool.false_eq_true, ite_true, ite_false, one_ne_zero, one_mul, show (2 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 0 by decide]
    simp only [min_def]; split_ifs <;> linarith
  · have a := hsum false id
    have b := hsum true id
    simp only [Fin.sum_univ_three, Finset.sum_pair (show (0 : Fin 5) ≠ 1 by decide)] at a b
    refine lt_of_eq_of_lt a (lt_of_lt_of_eq ?_ b.symm)
    norm_num [wI]

end Numbers

end Lex.BareCredit
