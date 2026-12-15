import Lex.Immigration
import Lex.Step1DefaultsB

namespace Lex
namespace Clauses

section I84

def I84_2n (π : ℝ) : Prop := 1 / 2 < π

def I84_2n_fix (g k π : ℝ) : Prop := g / (g + k) < π

theorem I84_2n_fix_iff {g k π : ℝ} (hgk : 0 < g + k) :
    I84_2n_fix g k π ↔ 0 < CriminalProcedure.detainGain π k g :=
  (Immigration.removal_iff hgk).symm

theorem I84_2n_gap {g k : ℝ} (hg : 0 < g) (hk : 0 < k) :
    (∀ π, I84_2n π ↔ 0 < CriminalProcedure.detainGain π k g) ↔ g = k := by
  have hgk : 0 < g + k := by linarith
  constructor
  · intro h
    have e : ∀ π, 1 / 2 < π ↔ g / (g + k) < π := fun π => (h π).trans (I84_2n_fix_iff hgk).symm
    have h1 : g / (g + k) ≤ 1 / 2 := by
      by_contra hc; push Not at hc
      have := (e (g / (g + k))).1 hc
      exact lt_irrefl _ this
    have h2 : 1 / 2 ≤ g / (g + k) := by
      by_contra hc; push Not at hc
      have := (e (1 / 2)).2 hc
      exact lt_irrefl _ this
    have := le_antisymm h1 h2
    rw [div_eq_iff hgk.ne'] at this
    linarith
  · rintro rfl π
    rw [← I84_2n_fix_iff hgk, I84_2n, I84_2n_fix]
    have : g / (g + g) = 1 / 2 := by field_simp; ring
    rw [this]

end I84

section I17

variable {W : World} {C : Contract W}

def I17_6 (q D H : ℝ) : Prop := D / (D + H) < q

theorem I17_6_iff {force noAct : C.Law} {a v : W.Being} {q D H : ℝ}
    (P : Step1DefaultsB.PosteriorCase C force noAct a v q D H) (hJ : {l | C.Justified l} = {force, noAct})
    (hne : q ≠ D / (D + H)) : I17_6 q D H ↔ SettledFamilies.stepP5 C = {force} := by
  have ht := Step1DefaultsB.I17_6_test P hJ
  have hfn : force ≠ noAct := fun h => by
    have := P.goodA; rw [h] at this; exact lt_irrefl _ this
  constructor
  · exact ht.1
  · intro h
    by_contra hc
    have hlt : q < D / (D + H) := lt_of_le_of_ne (not_lt.1 hc) hne
    have h2 := ht.2 hlt
    rw [h] at h2
    exact hfn (Set.singleton_eq_singleton_iff.1 h2)

end I17

end Clauses
end Lex
