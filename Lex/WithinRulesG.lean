import Lex.APGRowsII
import Lex.CivilGaps
import Lex.EqualRights
import Lex.WithinRules

open Finset Filter

namespace Lex
namespace WithinRulesG

open Classical APCommonFactor APGRows APGRowsII

variable {W : World} {C : Contract W} {cap : W.Being → Prop} {S : Set C.Law}

theorem not_superiorG_of_le {l l' : C.Law} (h : ∀ s b, C.welfare l s b ≤ C.welfare l' s b) :
    ¬ SuperiorFL C cap (kG C) l l' := fun hs =>
  superiorFL_irrefl l (superiorFL_of_superiorFL_of_prefersFL hs
    (prefersFL_of_beingDom fun b => beingDom_of_le fun s => h s b))

theorem within_of_withinG {l : C.Law} (h : JustifiedWithinG C cap S l)
    (hco : ∀ l' ∈ C.feasible, l' ∈ S → CO C cap l') : C.JustifiedWithin S l :=
  (justifiedWithinG_iff_of_co hco fun hl => hco l h.1 hl).1 h

theorem efficient_within_G {l : C.Law} (h : JustifiedWithinG C cap S l) :
    ¬ ∃ l' ∈ C.feasible, l' ∈ S ∧ C.ParetoBetter l' l :=
  fun ⟨l', hl', hS, hpb⟩ => h.2.2 l' hl' hS (superiorG_of_paretoBetter cap hpb)

section SortingRule

open CivilGaps

variable {G : Finset W.Being} {ι : Type*} {I : Finset ι} {base : C.State → W.Being → ℝ} {θ : W.Being → ℝ}
  {v : C.State → ι → ℝ} {ok : C.State → ι → Prop}

theorem sorting_justifiedWithin_G {lE : C.Law} (hS : Contract.Sorting v ok) (hθ : ∀ b ∈ G, 0 ≤ θ b)
    (hE : SharedAlloc C G lE I base θ v ok) (hf : lE ∈ C.feasible) :
    JustifiedWithinG C cap (AllocFamily C G I base θ v lE) lE := by
  refine ⟨hf, ⟨⟨ok, hE⟩, fun _ _ _ => le_rfl⟩, fun l _ hl => not_superiorG_of_le fun s b => ?_⟩
  obtain ⟨⟨go, hX⟩, hout⟩ := hl
  by_cases hb : b ∈ G
  · rw [hX.welfare_eq s b hb, hE.welfare_eq s b hb]
    have hsum : ∑ i ∈ I, Contract.gated (go s i) (v s i) ≤ ∑ i ∈ I, Contract.gated (ok s i) (v s i) :=
      Finset.sum_le_sum fun i _ => Contract.gated_le (fun _ hn => hS.fail s i hn) (fun hp _ => hS.pass s i hp)
    have := mul_le_mul_of_nonneg_left hsum (hθ b hb)
    linarith
  · exact hout s b hb

theorem nonprofitRule_justifiedWithin_G {lE : C.Law} {unver : C.State → ι → Prop} (hS : Contract.Sorting v unver)
    (hθ : ∀ b ∈ G, 0 ≤ θ b) (hE : SharedAlloc C G lE I base θ v unver) (hf : lE ∈ C.feasible) :
    JustifiedWithinG C cap (AllocFamily C G I base θ v lE) lE :=
  sorting_justifiedWithin_G hS hθ hE hf

end SortingRule

namespace Indivisible

open EqualRights.Worlds EqualRights.Worlds.Indivisible

theorem co_of_ne_lot (cp : B → Prop) (l : Law) (hl : l ≠ .lot) : CO EqualRights.Worlds.Indivisible.C cp l := by
  intro b _ s s' _
  cases l with
  | lot => exact absurd rfl hl
  | u => simp only [w]
  | u' => simp only [w]
  | n => simp only [w]

theorem justifiedWithin_lot_G (cp : B → Prop) :
    JustifiedWithinG EqualRights.Worlds.Indivisible.C cp {l | EqualRights.Worlds.Indivisible.C.EqualRights l} .lot := by
  refine ⟨Set.mem_univ _, equalRights_lot, fun l' hl' _ => ?_⟩
  by_cases h : l' = .lot
  · rw [h]; exact superiorFL_irrefl _
  · exact not_superiorG_of_co cp (justified_lot.2 l' hl') (co_of_ne_lot cp l' h)

example : EqualRights.Worlds.Indivisible.C.JustifiedWithin {Law.u} Law.u :=
  within_of_withinG (cap := fun _ => True)
    ⟨Set.mem_univ _, rfl, fun l' _ h => by rw [Set.mem_singleton_iff.1 h]; exact superiorFL_irrefl _⟩
    fun l' _ h => co_of_ne_lot _ l' (by rw [Set.mem_singleton_iff.1 h]; exact fun h => Law.noConfusion h)

end Indivisible

end WithinRulesG
end Lex
