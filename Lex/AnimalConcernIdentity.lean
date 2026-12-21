import Lex.VeilAnimals
import Lex.ConstGaps

open Finset Filter
namespace Lex.AnimalConcernIdentity

variable {W : World} {C : Contract W}

theorem animalConcern_residual (lP lN : C.Law) (cost : C.State → W.Being → ℝ) :
    HumansOnly.AnimalConcern C lP lN cost (fun s b => C.welfare lP s b - C.welfare lN s b + cost s b) :=
  ⟨fun s b => by
    show C.welfare lP s b = C.welfare lN s b - cost s b + (C.welfare lP s b - C.welfare lN s b + cost s b)
    ring⟩

theorem animalConcern_iff {lP lN : C.Law} {cost concern : C.State → W.Being → ℝ} :
    HumansOnly.AnimalConcern C lP lN cost concern ↔
      ∀ s b, concern s b = C.welfare lP s b - C.welfare lN s b + cost s b :=
  ⟨fun h s b => by rw [h.welfare_eq]; ring, fun h => ⟨fun s b => by rw [h s b]; ring⟩⟩

theorem aw_conditions_iff_pareto {lP lN : C.Law} :
    (∃ cost concern : C.State → W.Being → ℝ, HumansOnly.AnimalConcern C lP lN cost concern ∧
      (∀ s b, cost s b ≤ concern s b) ∧ ∃ s b, cost s b < concern s b) ↔ C.ParetoBetter lP lN := by
  constructor
  · rintro ⟨cost, concern, h, hle, s₀, b₀, hlt⟩
    exact ⟨fun s b => by rw [h.welfare_eq]; linarith [hle s b], s₀, b₀, by rw [h.welfare_eq]; linarith⟩
  · rintro ⟨hle, s₀, b₀, hlt⟩
    refine ⟨fun _ _ => 0, fun s b => C.welfare lP s b - C.welfare lN s b, ⟨fun s b => ?_⟩, fun s b => ?_, s₀, b₀, ?_⟩
    · show C.welfare lP s b = C.welfare lN s b - 0 + (C.welfare lP s b - C.welfare lN s b); ring
    · show (0 : ℝ) ≤ C.welfare lP s b - C.welfare lN s b; linarith [hle s b]
    · show (0 : ℝ) < C.welfare lP s₀ b₀ - C.welfare lN s₀ b₀; linarith

theorem protection_verdict_of_progressive {lP lN : C.Law} {cost concern : C.State → W.Being → ℝ}
    (h : HumansOnly.AnimalConcern C lP lN cost concern)
    (hagg : ∀ᶠ T in atTop, ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * (cost s b - concern s b) ≤ 0)
    (hbot : ∀ s b s' b', concern s b < cost s b → cost s' b' < concern s' b' →
      C.welfare lP s' b' ≤ C.welfare lP s b)
    (hgain : ∃ s ∈ C.states, ∃ b, cost s b < concern s b) : RankedRules.Verdict C lP lN :=
  VeilAnimals.total_ban_rejected (lBan := lN) (lPerm := lP) (cost := concern) (concern := cost)
    { aw := ⟨fun s b => by rw [h.welfare_eq]; ring⟩
      aggregate := hagg
      bottom := hbot
      loser := hgain }

theorem progressive_of_per_being {lP lN : C.Law} {cost concern : C.State → W.Being → ℝ}
    (h : HumansOnly.AnimalConcern C lP lN cost concern) (hle : ∀ s b, cost s b ≤ concern s b)
    (hlt : ∃ s ∈ C.states, ∃ b, cost s b < concern s b) : RankedRules.Verdict C lP lN :=
  protection_verdict_of_progressive h
    (Eventually.of_forall fun T => Finset.sum_nonpos fun s _ => Finset.sum_nonpos fun b _ =>
      mul_nonpos_of_nonneg_of_nonpos (mul_pos (C.prob_pos s) (C.chance_pos b)).le (by linarith [hle s b]))
    (fun s b _ _ h1 _ => absurd (hle s b) (not_le.2 h1)) hlt

end Lex.AnimalConcernIdentity
