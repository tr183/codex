import Lex.VeilAnimals

open Filter
namespace Lex.AWLSpread

variable {W : World} {C : Contract W}

structure RegressiveSpread (C : Contract W) (lBan lPerm : C.Law) : Prop where
  aggregate : ∀ᶠ T in atTop, ∑ s ∈ C.states, ∑ b ∈ W.upto T,
    C.prob s * C.chance b * (C.welfare lBan s b - C.welfare lPerm s b) ≤ 0
  bottom : ∀ s b s' b', C.welfare lPerm s b < C.welfare lBan s b →
    C.welfare lBan s' b' < C.welfare lPerm s' b' → C.welfare lPerm s' b' ≤ C.welfare lPerm s b
  loser : ∃ s ∈ C.states, ∃ b, C.welfare lBan s b < C.welfare lPerm s b

theorem awl_iff_spread {lBan lPerm : C.Law} :
    (∃ cost concern : C.State → W.Being → ℝ, VeilAnimals.AWL C lBan lPerm cost concern) ↔
      RegressiveSpread C lBan lPerm := by
  constructor
  · rintro ⟨cost, concern, h⟩
    have e : ∀ s b, C.welfare lBan s b - C.welfare lPerm s b = concern s b - cost s b := fun s b => by
      rw [h.aw.welfare_eq]; ring
    refine ⟨?_, ?_, ?_⟩
    · simpa only [e] using h.aggregate
    · intro s b s' b' h1 h2
      exact h.bottom s b s' b' (by linarith [e s b]) (by linarith [e s' b'])
    · obtain ⟨s, hs, b, hb⟩ := h.loser
      exact ⟨s, hs, b, by linarith [e s b]⟩
  · intro h
    refine ⟨fun _ _ => 0, fun s b => C.welfare lBan s b - C.welfare lPerm s b, ⟨⟨fun s b => by ring⟩, ?_, ?_, ?_⟩⟩
    · simpa only [sub_zero] using h.aggregate
    · intro s b s' b' h1 h2; exact h.bottom s b s' b' (by linarith) (by linarith)
    · obtain ⟨s, hs, b, hb⟩ := h.loser; exact ⟨s, hs, b, by linarith⟩

end Lex.AWLSpread
