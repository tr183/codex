import Lex.BareAnyTwo
import Lex.Lineages
import Lex.SmallTable

namespace Lex.BarePaternal

open Finset Filter Contract BareAnyTwo

variable {W : World} {C : Contract W} {compt : C.State → W.Being → Prop}

theorem judged_out {l l' : C.Law} {b : W.Being} {S : Finset W.Being}
    (ho : ∀ s c, c ∉ S → C.welfare l' s c = C.welfare l s c) (s : C.State) (c : W.Being) (hc : c ∉ S) :
    C.judged compt l l' b s c = C.welfare l s c := by
  unfold Contract.judged
  split_ifs
  · rw [ho s c hc, max_self]
  · exact ho s c hc

theorem valueP_sub {u v : C.State → W.Being → ℝ} {S : Finset W.Being} (ho : ∀ s c, c ∉ S → u s c = v s c) :
    ∀ᶠ T in atTop, valueP C T id u - valueP C T id v = net C S u v := by
  classical
  filter_upwards [(Filter.eventually_all_finset S).2 fun c _ => eventually_ge_atTop (W.gen c)] with T hT
  have hsub : S ⊆ W.upto T := fun c hc => W.mem_upto.2 (hT c hc)
  unfold Contract.valueP net
  rw [← Finset.sum_sub_distrib, Finset.sum_product]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_subset hsub fun b _ hb => ?_]
  · exact Finset.sum_congr rfl fun b _ => by simp only [id_eq]; ring
  · simp only [ho s b hb, sub_self]

theorem passes_iff {l l' : C.Law} {b : W.Being} {S : Finset W.Being}
    (ho : ∀ s c, c ∉ S → C.welfare l' s c = C.welfare l s c) :
    (∀ᶠ T in atTop, valueP C T id (C.judged compt l l' b) < C.value T id l) ↔
      net C S (C.judged compt l l' b) (C.welfare l) < 0 := by
  have e := valueP_sub (C := C) (judged_out (compt := compt) (b := b) ho)
  constructor
  · intro h
    obtain ⟨T, h1, h2⟩ := (h.and e).exists
    have h1 : valueP C T id (C.judged compt l l' b) < valueP C T id (C.welfare l) := h1
    linarith
  · intro h
    filter_upwards [e] with T hT
    show valueP C T id (C.judged compt l l' b) < valueP C T id (C.welfare l)
    linarith

theorem fails_of_net {l l' : C.Law} {b : W.Being} {x : W.Liberty} {S : Finset W.Being} (hx : ¬ C.free l b x)
    (hf : l' ∈ C.feasible) (hL : ExactLift C l b x l') (ho : ∀ s c, c ∉ S → C.welfare l' s c = C.welfare l s c)
    (h : 0 ≤ net C S (C.judged compt l l' b) (C.welfare l)) : ¬ C.FreedomTest compt l :=
  fun ht => absurd ((passes_iff ho).1 (ht b x hx l' hf hL)) (not_lt.2 h)

theorem fails_weighed_of_net {lift : C.Law → W.Being → W.Liberty → C.Law} {l : C.Law} {b : W.Being} {x : W.Liberty}
    {S : Finset W.Being} (hx : ¬ C.free l b x) (hf : lift l b x ∈ C.feasible)
    (ho : ∀ s c, c ∉ S → C.welfare (lift l b x) s c = C.welfare l s c)
    (h : 0 ≤ net C S (C.judged compt l (lift l b x) b) (C.welfare l)) : ¬ C.WeighedFreedomStrict compt lift l :=
  fun ht => absurd ((passes_iff ho).1 (ht b x hx hf)) (not_lt.2 h)

theorem fails_every_chooser_iff {l l' : C.Law} {b : W.Being} {S : Finset W.Being}
    (ho : ∀ s c, c ∉ S → C.welfare l' s c = C.welfare l s c) :
    PrefersP C (C.judged compt l l' b) (C.welfare l) ↔
      ∀ k, ∑ i ∈ C.states ×ˢ S, C.prob i.1 * C.chance i.2 * min (C.welfare l i.1 i.2) k ≤
        ∑ i ∈ C.states ×ˢ S, C.prob i.1 * C.chance i.2 * min (C.judged compt l l' b i.1 i.2) k :=
  prefersP_iff_caps (judged_out ho)

theorem net_of_protectsNoOne {l l' : C.Law} {b : W.Being} (h : Lineages.ProtectsNoOne C compt l l' b)
    (S : Finset W.Being) : 0 ≤ net C S (C.judged compt l l' b) (C.welfare l) :=
  Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (C.prob_pos i.1).le (C.chance_pos i.2).le)
    (sub_nonneg.2 (Lineages.judged_ge h i.1 i.2))

theorem every_chooser_of_protectsNoOne {l l' : C.Law} {b : W.Being} (h : Lineages.ProtectsNoOne C compt l l' b) :
    PrefersP C (C.judged compt l l' b) (C.welfare l) :=
  Filter.Eventually.of_forall fun T φ hφ => by
    unfold Contract.valueP
    exact Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun c _ =>
      mul_le_mul_of_nonneg_left (hφ.1 (Lineages.judged_ge h s c)) (Contract.weight_pos s c).le

theorem not_in_order {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ} {S : Set C.Law} {t : ℝ} {l m : C.Law}
    (hl : ¬ C.FreedomTest compt l) (hm : m ∈ S) (hmf : C.FreedomTest compt m)
    (h1 : SufferingTest C A S l → SufferingTest C A S m) (h3 : RightsTestR C A l → RightsTestR C A m)
    (h4 : Floor C t l → Floor C t m) : l ∉ OrderOfDecision C A S compt t := by
  rintro ⟨-, h⟩
  refine h m hm ⟨fun P hP => ?_, C.FreedomTest compt, by simp [odTests], hmf, hl⟩
  simp only [odTests, List.mem_cons, List.mem_nil_iff, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl
  exacts [h1, fun h => (hl h).elim, h3, h4]

section Numbers

open SmallTable

def ban (l : Bool × Bool) (_ : Fin 3) (b : Fin 5) : ℝ :=
  if b = 0 then (if l.1 then 4 else 1) else if b = 2 then (if l.1 then 2 else 3) else 5

theorem loses_but_fails :
    ¬ Lineages.ProtectsNoOne (mk ban GroupLift.Example.freeE) (fun _ _ => True) (false, false) (true, false) (0 : Fin 5) ∧
      ¬ (mk ban GroupLift.Example.freeE).FreedomTest (fun _ _ => True) (false, false) := by
  constructor
  · intro h
    have : ban (false, false) 0 2 ≤ ban (true, false) 0 2 := h.1 (0 : Fin 3) (2 : Fin 5) (by decide)
    norm_num [ban] at this
  · refine fails_of_net (S := ({0, 2} : Finset (Fin 5))) (b := (0 : Fin 5)) (x := ()) (l' := (true, false)) ?_ trivial
      (lift_zero false) (fun s c hc => ?_) ?_
    · have := lift_zero (w := ban) false
      exact fun h => absurd (h.1 rfl) (by decide)
    · have h0 : ¬ c = (0 : Fin 5) := fun h => hc (h ▸ Finset.mem_insert_self _ _)
      have h2 : ¬ c = (2 : Fin 5) := fun h => hc (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      show ban (true, false) s c = ban (false, false) s c
      simp [ban, h0, h2]
    · unfold net
      rw [Finset.sum_product]
      refine Finset.sum_nonneg fun s _ => ?_
      rw [Finset.sum_pair (by decide)]
      show (0 : ℝ) ≤ 1 * 1 * ((mk ban GroupLift.Example.freeE).judged _ _ _ _ s 0 - ban (false, false) s 0) +
        1 * 1 * ((mk ban GroupLift.Example.freeE).judged _ _ _ _ s 2 - ban (false, false) s 2)
      have e0 : (mk ban GroupLift.Example.freeE).judged (fun _ _ => True) (false, false) (true, false) (0 : Fin 5) s
          (0 : Fin 5) = max (ban (true, false) s 0) (ban (false, false) s 0) := by
        unfold Contract.judged; exact ite_eq_left ⟨rfl, trivial⟩
      have e2 : (mk ban GroupLift.Example.freeE).judged (fun _ _ => True) (false, false) (true, false) (0 : Fin 5) s
          (2 : Fin 5) = ban (true, false) s 2 := by
        unfold Contract.judged; exact ite_eq_right (fun h => absurd h.1 (by decide))
      rw [e0, e2]
      norm_num [ban]

end Numbers

end Lex.BarePaternal
