import Lex.Courts
import Lex.EqualRights

namespace Lex
namespace Clauses
namespace Qual
namespace Courts

variable {W : World} {C : Contract W}

def Insulated (C : Contract W) (l : C.Law) (s : C.State) (j : W.Being) (merits : C.Action) : Prop :=
  ∀ a, a ≠ merits → C.payoffIf l s j a < C.payoffIf l s j merits

def WeaklyInsulated (C : Contract W) (l : C.Law) (s : C.State) (j : W.Being) (merits : C.Action) : Prop :=
  ∀ a, C.payoffIf l s j a ≤ C.payoffIf l s j merits

theorem Insulated.weakly {l : C.Law} {s : C.State} {j : W.Being} {m : C.Action} (h : Insulated C l s j m) :
    WeaklyInsulated C l s j m := fun a => by
  by_cases ha : a = m
  · rw [ha]
  · exact (h a ha).le

def SameTerms (C : Contract W) (b b' : W.Being) : Prop :=
  ∀ l m : C.Law, EqualRights.Mirrors C b b' l m →
    (∀ l', C.Superior l' l ↔ C.Superior l' m) ∧ (C.Justified l → m ∈ C.feasible → C.Justified m)

def ChargedToProtected (C : Contract W) (l l' : C.Law) (w L : ℝ) : Prop :=
  (∀ s b, w - L ≤ C.welfare l s b) ∧ ∃ s₀ b₀ fee, 0 < fee ∧ C.welfare l' s₀ b₀ = w - L - fee

def HasStake (C : Contract W) (l : C.Law) (s : C.State) (j : W.Being) (merits : C.Action) : Prop :=
  ∃ a, C.payoffIf l s j merits < C.payoffIf l s j a

theorem HasStake.not_merits {l : C.Law} {s : C.State} {j : W.Being} {m : C.Action} (hj : W.actor j)
    (hs : C.selfish s j) (h : HasStake C l s j m) : C.act l s j ≠ m := by
  obtain ⟨a, ha⟩ := h
  exact C.act_ne_of_lt hj hs ha

theorem not_hasStake_iff {l : C.Law} {s : C.State} {j : W.Being} {m : C.Action} :
    ¬ HasStake C l s j m ↔ WeaklyInsulated C l s j m := by
  unfold HasStake WeaklyInsulated; push Not; rfl

theorem reformRates_iff {l l' : C.Law} (R : Lex.Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {E E' : ℝ}
    (h : ∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = E * case b ∧ Lex.Courts.mass C R.wrong' b = E' * case b)
    (hE : E' ≤ E) (hpos : 0 < (E - E') * R.stake case) :
    C.Superior l' l ↔ R.burden ≤ (E - E') * R.stake case :=
  ⟨fun hs => le_of_not_gt fun hn => R.not_superior_rates h hn hs,
    fun hle => R.superior_rates_le hp h hE hc hle hpos⟩

theorem reformRates_iff' {l l' : C.Law} (R : Lex.Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {E E' X : ℝ}
    (h : ∀ b ∈ R.parties, Lex.Courts.mass C R.wrong b = E * case b ∧ Lex.Courts.mass C R.wrong' b = E' * case b)
    (hE : E' ≤ E) (hX : (E - E') * R.stake case = X) (hpos : 0 < X) :
    C.Superior l' l ↔ R.burden ≤ X := by
  subst hX; exact reformRates_iff R hp hc h hE hpos

end Courts
end Qual
end Clauses
end Lex
