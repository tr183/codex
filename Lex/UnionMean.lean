import Lex.TradeII

namespace Lex.TradeII

variable {W : World} {C : Contract W}

theorem Union.separate_justified_of_mean_neg {G : Finset W.Being} {lS lU : C.Law} {net : C.State → ℝ}
    (h : Union C G lS lU net) (hG : G.Nonempty) (hfeas : C.feasible = {lS, lU})
    (hmean : ∑ s ∈ C.states, C.prob s * net s < 0) : C.Justified lS := by
  have hexp : ∀ b, b ∈ G →
      Contract.expect C id lU b = Contract.expect C id lS b + ∑ s ∈ C.states, C.prob s * net s := by
    intro b hb
    unfold Contract.expect
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by simp only [id]; rw [h.members s b hb]; ring
  have hout : ∀ b, b ∉ G → Contract.expect C id lU b = Contract.expect C id lS b := by
    intro b hb
    unfold Contract.expect
    exact Finset.sum_congr rfl fun s _ => by simp only [id]; rw [h.outside s b hb]
  refine ⟨by rw [hfeas]; simp, fun l hl => ?_⟩
  rw [hfeas] at hl
  rcases hl with rfl | hl
  · exact Contract.superior_irrefl _
  · rw [Set.mem_singleton_iff] at hl
    subst hl
    refine Contract.not_superior_of_util (fun b => ?_) ?_
    · by_cases hb : b ∈ G
      · rw [hexp b hb]; linarith
      · rw [hout b hb]
    · obtain ⟨b₀, hb₀⟩ := hG
      exact ⟨b₀, by rw [hexp b₀ hb₀]; linarith⟩

theorem Union.union_justified_of_floor {G : Finset W.Being} {lS lU : C.Law} {net : C.State → ℝ}
    (_h : Union C G lS lU net) (hfeas : C.feasible = {lS, lU}) {t : ℝ}
    (hU : ∀ s b, t ≤ C.welfare lU s b) (hS : ∃ s b, C.welfare lS s b < t) : C.Justified lU := by
  refine ⟨by rw [hfeas]; simp, fun l hl => ?_⟩
  rw [hfeas] at hl
  rcases hl with rfl | hl
  · exact Contract.not_superior_of_floor hU hS
  · rw [Set.mem_singleton_iff] at hl
    subst hl
    exact Contract.superior_irrefl _

end Lex.TradeII
