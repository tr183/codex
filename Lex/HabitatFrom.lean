import Lex.Axioms

namespace Lex.HabitatFrom

variable {W : World} {C : Contract W} {l : C.Law} {p : Place} {h : ℝ → ℝ} {P : W.Being → Prop} {t e₀ : ℝ}

theorem dependent_earth (hD : Contract.Dependent C l p h P) : p = .earth := by
  obtain ⟨a, -, hp, hn, -⟩ := hD 0
  rw [← hp]
  exact W.earth_now a hn

def DependentAt (C : Contract W) (l : C.Law) (p : Place) (h : ℝ → ℝ) (P : W.Being → Prop) (n : ℕ) : Prop :=
  ∃ a, P a ∧ W.place a = p ∧ W.gen a = n ∧ ∀ s, C.good a (C.share l s a) (C.env l s p n) ≤ h (C.env l s p n)

theorem floor_protects_habitat_at (hF : Contract.Floor C t l) {n : ℕ} (hD : DependentAt C l p h P n)
    (hlow : ∀ e, e < e₀ → h e < t) (s : C.State) : e₀ ≤ C.env l s p n := by
  obtain ⟨a, -, hp, hn, hb⟩ := hD
  have := Contract.floor_habitat_level hF (a := a) (h := h) (by rw [hp, hn]; exact hb) hlow s
  rwa [hp, hn] at this

theorem floor_protects_habitat_from (hF : Contract.Floor C t l) {n₀ : ℕ}
    (hD : ∀ n, n₀ ≤ n → DependentAt C l p h P n) (hlow : ∀ e, e < e₀ → h e < t) (s : C.State) (n : ℕ) (hn : n₀ ≤ n) :
    e₀ ≤ C.env l s p n := floor_protects_habitat_at hF (hD n hn) hlow s

theorem dependent_iff : Contract.Dependent C l p h P ↔ ∀ n, 0 ≤ n → DependentAt C l p h P n :=
  ⟨fun hD n _ => hD n, fun hD n => hD n (Nat.zero_le n)⟩

end Lex.HabitatFrom
