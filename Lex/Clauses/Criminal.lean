import Lex.BandsPeriods

open Finset

namespace Lex
namespace Clauses

section R21

open BandsPeriods

variable {Θ : Type*}

def R21_2p (d : ℕ) : Prop := d = 2

def R21_2_derived (f : Θ → ℕ → ℝ) (A : Set Θ) (d : ℕ) : Prop :=
  (∀ θ ∈ A, ∀ N ≤ d, V (f θ) N ≤ V (f θ) d) ∧ ∀ N, d < N → ∃ θ ∈ A, V (f θ) N < V (f θ) d

def R21_2p_fix (T : Θ → ℕ) (A : Set Θ) (d : ℕ) : Prop := (∀ θ ∈ A, d ≤ T θ) ∧ ∃ θ ∈ A, T θ = d

theorem R21_2p_fix_iff (f : Θ → ℕ → ℝ) (T : Θ → ℕ) (A : Set Θ) (hs : ∀ θ ∈ A, StrictCrossing (f θ) (T θ))
    (d : ℕ) : R21_2p_fix T A d ↔ R21_2_derived f A d := by
  constructor
  · rintro ⟨hd, θ, hθ, hT⟩
    exact edge_lower f T A (fun θ hθ => (hs θ hθ).crossing) hd ⟨θ, hθ, hT, hT ▸ hs θ hθ⟩
  · rintro ⟨h1, h2⟩
    have hle : ∀ θ ∈ A, d ≤ T θ := by
      intro θ hθ
      by_contra hlt
      push Not at hlt
      have a1 := h1 θ hθ (T θ) hlt.le
      have a2 := V_strictAnti_above (hs θ hθ) le_rfl hlt
      linarith
    refine ⟨hle, ?_⟩
    by_contra hne
    push Not at hne
    obtain ⟨θ, hθ, hlt⟩ := h2 (d + 1) (Nat.lt_succ_self d)
    have hd1 : d + 1 ≤ T θ := by
      have := hle θ hθ
      have := hne θ hθ
      omega
    have := V_strictMono_below (hs θ hθ) (Nat.lt_succ_self d) hd1
    linarith

theorem R21_2p_gap (f : Θ → ℕ → ℝ) (T : Θ → ℕ) (A : Set Θ) (hs : ∀ θ ∈ A, StrictCrossing (f θ) (T θ))
    (hdata : ∀ θ ∈ A, 3 ≤ T θ) (d : ℕ) (hd : R21_2p d) : ¬ R21_2_derived f A d := by
  rw [← R21_2p_fix_iff f T A hs]
  rintro ⟨-, θ, hθ, hT⟩
  have := hdata θ hθ
  rw [R21_2p] at hd
  omega

end R21

end Clauses
end Lex
