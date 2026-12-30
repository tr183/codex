import Lex.BareStops
import Lex.BareBodies
import Lex.ConstPremises

namespace Lex.BareStops

open Finset Contract Filter Classical BareAnyTwo

variable {W : World} {C : Contract W} {l l' : C.Law}

noncomputable def measureTotal (C : Contract W) (F A : C.State → Finset W.Being) (g c : C.State → ℝ) (s : C.State) : ℝ :=
  (∑ b ∈ F s, C.chance b) * g s - (∑ b ∈ A s, C.chance b) * c s

theorem threshold_justified {u : C.State → W.Being → ℝ} {F A : C.State → Finset W.Being} {g c : C.State → ℝ}
    {dec : C.Law → C.State → Prop} (hd : ∀ s, Disjoint (F s) (A s))
    (hw : ∀ m ∈ C.feasible, ∀ s b, C.welfare m s b =
      u s b + if dec m s then (if b ∈ F s then g s else if b ∈ A s then -c s else 0) else 0)
    (hf : l ∈ C.feasible) (hrule : ∀ s, dec l s ↔ 0 < measureTotal C F A g c s)
    (hother : ∀ m ∈ C.feasible, m ≠ l → ∃ s, measureTotal C F A g c s ≠ 0 ∧ ¬ (dec m s ↔ dec l s)) : C.Justified l := by
  refine BareBodies.best_rule_justified hf fun m hm hne => ?_
  let S : Finset W.Being := C.states.biUnion fun s => F s ∪ A s
  have hin : ∀ s b, b ∉ S → b ∉ F s ∧ b ∉ A s := fun s b hb => by
    refine ⟨fun h => hb ?_, fun h => hb ?_⟩
    · exact Finset.mem_biUnion.2 ⟨s, C.mem_states s, Finset.mem_union_left _ h⟩
    · exact Finset.mem_biUnion.2 ⟨s, C.mem_states s, Finset.mem_union_right _ h⟩
  have htot : ∀ s, ∑ b ∈ S, C.chance b * (if b ∈ F s then g s else if b ∈ A s then -c s else 0) = measureTotal C F A g c s :=
    fun s => by
      have hsF : F s ⊆ S := fun b h => Finset.mem_biUnion.2 ⟨s, C.mem_states s, Finset.mem_union_left _ h⟩
      have hsA : A s ⊆ S := fun b h => Finset.mem_biUnion.2 ⟨s, C.mem_states s, Finset.mem_union_right _ h⟩
      have e : ∀ b ∈ S, C.chance b * (if b ∈ F s then g s else if b ∈ A s then -c s else 0) =
          (if b ∈ F s then C.chance b * g s else 0) + if b ∈ A s then -(C.chance b * c s) else 0 := fun b _ => by
        by_cases h1 : b ∈ F s
        · have h2 : b ∉ A s := fun h => Finset.disjoint_left.1 (hd s) h1 h
          simp [h1, h2]
        · by_cases h2 : b ∈ A s <;> simp [h1, h2]
      rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.sum_ite_mem,
        Finset.inter_eq_right.2 hsF, Finset.inter_eq_right.2 hsA]
      unfold measureTotal
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_neg_distrib, sub_eq_add_neg]
  have hdiff : ∀ s, ∑ b ∈ S, C.chance b * (C.welfare m s b - C.welfare l s b) =
      (if dec m s then measureTotal C F A g c s else 0) - if dec l s then measureTotal C F A g c s else 0 := fun s => by
    have e : ∀ b ∈ S, C.chance b * (C.welfare m s b - C.welfare l s b) =
        (if dec m s then C.chance b * (if b ∈ F s then g s else if b ∈ A s then -c s else 0) else 0) -
          if dec l s then C.chance b * (if b ∈ F s then g s else if b ∈ A s then -c s else 0) else 0 := fun b _ => by
      rw [hw m hm s b, hw l hf s b]
      by_cases h1 : dec m s <;> by_cases h2 : dec l s <;> simp only [h1, h2, ite_true, ite_false] <;> ring
    rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib]
    by_cases h1 : dec m s <;> by_cases h2 : dec l s <;> simp only [h1, h2, ite_true, ite_false, htot, Finset.sum_const_zero]
  refine ⟨S, fun s b hb => ?_, fun s => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := hin s b hb
    rw [hw m hm s b, hw l hf s b]
    simp [h1, h2]
  · rw [hdiff s]
    by_cases h2 : dec l s
    · have hp := (hrule s).1 h2
      by_cases h1 : dec m s <;> simp only [h1, h2, ite_true, ite_false] <;> linarith
    · have hp := not_lt.1 fun h => h2 ((hrule s).2 h)
      by_cases h1 : dec m s <;> simp only [h1, h2, ite_true, ite_false] <;> linarith
  · obtain ⟨s, h0, hne'⟩ := hother m hm hne
    refine ⟨s, ?_⟩
    rw [hdiff s]
    by_cases h2 : dec l s
    · have h1 : ¬ dec m s := fun h => hne' ⟨fun _ => h2, fun _ => h⟩
      have hp := (hrule s).1 h2
      simp only [h1, h2, ite_true, ite_false]
      linarith
    · have h1 : dec m s := by
        by_contra h
        exact hne' ⟨fun h' => absurd h' h, fun h' => absurd h' h2⟩
      have hp := lt_of_le_of_ne (not_lt.1 fun h => h2 ((hrule s).2 h)) h0
      simp only [h1, h2, ite_true, ite_false]
      linarith

theorem blocked_not_justified {V Q : Finset W.Being} {s₀ : C.State} {g c : ℝ} (hc : 0 ≤ c)
    (hV : ∀ b ∈ V, C.welfare l s₀ b + g ≤ C.welfare l' s₀ b) (hQ : ∀ b ∈ Q, C.welfare l s₀ b ≤ C.welfare l' s₀ b + c)
    (ho : ∀ b, b ∉ Q → C.welfare l s₀ b ≤ C.welfare l' s₀ b) (hs : ∀ s, s ≠ s₀ → ∀ b, C.welfare l s b ≤ C.welfare l' s b)
    (hlev : Borne (C := C) (C.welfare l') (C.welfare l)) (hf : l' ∈ C.feasible)
    (hlt : (∑ b ∈ Q, C.chance b) * c < (∑ b ∈ V, C.chance b) * g) : ¬ C.Justified l := by
  refine stops_not_justified (E := (· = s₀)) (V := V) (Q := Q) (h := fun _ => g) (m := fun s _ => if s = s₀ then c else 0) hf
    ⟨fun s e b hb => ?_, fun s b hb => ?_, fun s b hb => ?_, fun s b s' b' _ => hlev s b s' b'⟩ ?_
  · have e' : s = s₀ := e
    rw [e']
    exact hV b (Finset.mem_coe.1 hb)
  · by_cases e : s = s₀
    · rw [e]
      exact ho b fun h => hb (Finset.mem_coe.2 h)
    · exact hs s e b
  · by_cases e : s = s₀
    · subst e
      simp only [ite_true]
      exact ⟨hc, hQ b (Finset.mem_coe.1 hb)⟩
    · simp only [e, ite_false, add_zero]
      exact ⟨le_rfl, hs s e b⟩
  · have e1 : cost C Q (fun s _ => if s = s₀ then c else 0) = C.prob s₀ * ((∑ b ∈ Q, C.chance b) * c) := by
      unfold cost
      rw [Finset.sum_eq_single s₀ (fun s _ hne => by simp [hne]) fun hn => absurd (C.mem_states s₀) hn]
      simp only [ite_true]
      rw [Finset.sum_mul]
    have e2 : Checks.mass C (· = s₀) = C.prob s₀ := by
      unfold Checks.mass
      rw [Finset.sum_filter, Finset.sum_eq_single s₀ (fun s _ hne => by simp [hne]) fun hn => absurd (C.mem_states s₀) hn]
      simp
    rw [e1, e2]
    unfold BareChecks.harmAt
    rw [← Finset.sum_mul]
    exact mul_lt_mul_of_pos_left hlt (C.prob_pos s₀)

theorem voteMarket_back {lB lM : C.Law} (M : ConstPremises.VoteMarket C lB lM)
    (hlev : Borne (C := C) (C.welfare lB) (C.welfare lM)) (hloss : M.G < M.voters.card * M.h) (hbuy : ∃ s, M.buys s) :
    C.Superior lB lM := superior_of_util hlev (M.util_prefers_ban hloss hbuy)

end Lex.BareStops
