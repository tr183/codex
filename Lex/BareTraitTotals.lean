import Lex.BareTraitSide
import Lex.BareAnyTwo

namespace Lex.BareTraitTotals

open Finset Contract Filter MinCascade BareTraitSide

variable {W : World} {C : Contract W} {G : Finset W.Being} {lT lL : C.Law} {A B : C.State → W.Being → Prop} {H c : ℝ}
  {compt : C.State → W.Being → Prop} {b : W.Being} {x : W.Liberty}

open Classical in

theorem total_le (hH : 0 ≤ H) (hgain : ∀ s, ∀ a ∈ G, C.welfare lL s a < C.welfare lT s a → A s a ∧ C.welfare lT s a ≤ C.welfare lL s a + H)
    (hB : ∀ s, ∀ a ∈ G, B s a → C.welfare lT s a + c ≤ C.welfare lL s a) :
    ∑ i ∈ C.states ×ˢ G, C.prob i.1 * C.chance i.2 * (C.welfare lT i.1 i.2 - C.welfare lL i.1 i.2) ≤ H * weightOf C G A - c * weightOf C G B := by
  unfold weightOf
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  have hiG := (Finset.mem_product.1 hi).2
  have hw : 0 < C.prob i.1 * C.chance i.2 := C.weight_pos i.1 i.2
  have h1 : C.welfare lT i.1 i.2 - C.welfare lL i.1 i.2 ≤ (if A i.1 i.2 then H else 0) - if B i.1 i.2 then c else 0 := by
    have h0 : 0 ≤ if A i.1 i.2 then H else 0 := by split_ifs <;> [exact hH; exact le_rfl]
    by_cases hb : B i.1 i.2
    · rw [ite_eq_left hb]; linarith [hB i.1 i.2 hiG hb]
    · rw [ite_eq_right hb, sub_zero]
      by_cases hg : C.welfare lL i.1 i.2 < C.welfare lT i.1 i.2
      · obtain ⟨ha, h2⟩ := hgain i.1 i.2 hiG hg
        rw [ite_eq_left ha]; linarith
      · linarith [not_lt.1 hg]
  calc C.prob i.1 * C.chance i.2 * (C.welfare lT i.1 i.2 - C.welfare lL i.1 i.2)
      ≤ C.prob i.1 * C.chance i.2 * ((if A i.1 i.2 then H else 0) - if B i.1 i.2 then c else 0) := mul_le_mul_of_nonneg_left h1 hw.le
    _ = _ := by split_ifs <;> ring

theorem fails_freedom_of_totals (hx : ¬ C.free lT b x) (hl : ExactLift C lT b x lL) (hf : lL ∈ C.feasible) (hH : 0 ≤ H)
    (hgain : ∀ s, ∀ a ∈ G, C.welfare lL s a < C.welfare lT s a → A s a ∧ C.welfare lT s a ≤ C.welfare lL s a + H)
    (hB : ∀ s, ∀ a ∈ G, B s a → C.welfare lT s a + c ≤ C.welfare lL s a) (hout : ∀ s a, a ∉ G → C.welfare lT s a ≤ C.welfare lL s a)
    (hcount : H * weightOf C G A ≤ c * weightOf C G B) : ¬ FreedomTest C compt lT := by
  classical
  refine PairModels.freedom_fail hx hl hf ?_
  filter_upwards [eventually_ge_atTop (G.sup W.gen)] with T hT
  have hsub : G ⊆ W.upto T := fun a ha => W.mem_upto.2 ((Finset.le_sup (f := W.gen) ha).trans hT)
  have key := total_le (C := C) hH hgain hB
  rw [Finset.sum_product] at key
  have h2 : C.value T id lT - C.value T id lL ≤ ∑ s ∈ C.states, ∑ a ∈ G, C.prob s * C.chance a * (C.welfare lT s a - C.welfare lL s a) := by
    unfold Contract.value
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sdiff hsub]
    have h3 : ∑ a ∈ W.upto T \ G, (C.prob s * C.chance a * id (C.welfare lT s a) - C.prob s * C.chance a * id (C.welfare lL s a)) ≤ 0 :=
      Finset.sum_nonpos fun a ha => sub_nonpos.2 (mul_le_mul_of_nonneg_left (hout s a (Finset.mem_sdiff.1 ha).2) (C.weight_pos s a).le)
    have h4 : ∑ a ∈ G, (C.prob s * C.chance a * id (C.welfare lT s a) - C.prob s * C.chance a * id (C.welfare lL s a)) =
        ∑ a ∈ G, C.prob s * C.chance a * (C.welfare lT s a - C.welfare lL s a) := Finset.sum_congr rfl fun a _ => by simp only [id]; ring
    linarith
  linarith

theorem totals_of_passes (hx : ¬ C.free lT b x) (hl : ExactLift C lT b x lL) (hf : lL ∈ C.feasible) (hH : 0 ≤ H)
    (hgain : ∀ s, ∀ a ∈ G, C.welfare lL s a < C.welfare lT s a → A s a ∧ C.welfare lT s a ≤ C.welfare lL s a + H)
    (hB : ∀ s, ∀ a ∈ G, B s a → C.welfare lT s a + c ≤ C.welfare lL s a) (hout : ∀ s a, a ∉ G → C.welfare lT s a ≤ C.welfare lL s a)
    (hF : FreedomTest C compt lT) : c * weightOf C G B < H * weightOf C G A :=
  not_le.1 fun h => fails_freedom_of_totals hx hl hf hH hgain hB hout h hF

theorem every_chooser_of_passes (hx : ¬ C.free lT b x) (hl : ExactLift C lT b x lL) (hf : lL ∈ C.feasible) (ho : ∀ s a, a ∉ G → C.welfare lT s a = C.welfare lL s a)
    (hb : BareAnyTwo.Borne (C := C) (C.welfare lT) (C.welfare lL)) (hF : FreedomTest C compt lT) : C.Superior lT lL := by
  refine BareAnyTwo.superior_of_net ho hb (not_le.1 fun h => PairModels.freedom_fail hx hl hf ?_ hF)
  exact (BareAnyTwo.value_id_sub ho).mono fun T hT => by linarith

open SmallTable

theorem numbers : ∑ i ∈ (mk stops).states ×ˢ (univ : Finset (Fin 5)), (mk stops).prob i.1 * (mk stops).chance i.2 * ((mk stops).welfare true i.1 i.2 - (mk stops).welfare false i.1 i.2) = -3 := by
  rw [Finset.sum_product]
  show ∑ s : Fin 3, ∑ a : Fin 5, (1 : ℝ) * 1 * (stops true s a - stops false s a) = -3
  simp only [Fin.sum_univ_three, Fin.sum_univ_five]
  norm_num [stops, Fin.ext_iff]

end Lex.BareTraitTotals

#print axioms Lex.BareTraitTotals.total_le
#print axioms Lex.BareTraitTotals.fails_freedom_of_totals
#print axioms Lex.BareTraitTotals.totals_of_passes
#print axioms Lex.BareTraitTotals.every_chooser_of_passes
#print axioms Lex.BareTraitTotals.numbers
