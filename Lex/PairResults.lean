import Lex.MenuModels

namespace Lex.PairResults

open Contract MinCascade MenuModels

variable {W : World} {C : Contract W}
variable {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ}
  {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law} {t : ℝ} {a b : C.Law}

def PassesMore (C : Contract W) (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ) (S : Set C.Law)
    (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law) (t : ℝ) (a b : C.Law) : Prop :=
  (SufferingTest C A S a ∧ ¬ SufferingTest C A S b) ∨
    (WeighedFreedomStrict C compt lift a ∧ ¬ WeighedFreedomStrict C compt lift b) ∨
    (RightsTest C a ∧ ¬ RightsTest C b) ∨ (Floor C t a ∧ ¬ Floor C t b)

theorem kept_of_passesMore (h : PassesMore C A {a, b} compt lift t a b) :
    a ∈ OrderOfDecision C A {a, b} compt lift t := by
  rw [od_eq_of_results (SufferingTest C A {a, b}) (WeighedFreedomStrict C compt lift) (RightsTest C) (Floor C t)
    (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)]
  refine ⟨Or.inl rfl, fun c hc hout => ?_⟩
  rcases hc with rfl | rfl
  · rcases hout.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1
  · obtain ⟨⟨hs, hf, hr, hfl⟩, -⟩ := hout
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h2 (hs h1)
    · exact h2 (hf h1)
    · exact h2 (hr h1)
    · exact h2 (hfl h1)

theorem both_of_cross (hab : PassesMore C A {a, b} compt lift t a b)
    (hba : PassesMore C A {a, b} compt lift t b a) :
    OrderOfDecision C A {a, b} compt lift t = {a, b} := by
  apply Set.Subset.antisymm
  · intro x hx
    simp only [OrderOfDecision, undom, Set.mem_ofPred_eq] at hx
    exact hx.1
  · intro x hx
    rcases hx with hx | hx
    · rw [hx]; exact kept_of_passesMore hab
    · rw [Set.mem_singleton_iff] at hx
      have e := Set.pair_comm a b
      rw [hx, e]
      rw [e] at hba
      exact kept_of_passesMore hba

end Lex.PairResults
