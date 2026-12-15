import Lex.SettledFamilies

open Finset Filter

namespace Lex
namespace Clauses
namespace Qual

variable {W : World} {C : Contract W}

def Picks (a c : C.Law) : Prop := c = a

def Kept (a : C.Law) : Prop := C.Justified a

structure IdleBurden (L : Contract.Ledger C) (l l' : C.Law) : Prop where
  act : C.act l = C.act l'
  burden : ∀ s b, L.burden l s b ≤ L.burden l' s b
  receipt : ∀ s b, L.receipt l' s b ≤ L.receipt l s b
  strict : ∃ s b, L.burden l s b < L.burden l' s b ∨ L.receipt l' s b < L.receipt l s b

theorem IdleBurden.superior {L : Contract.Ledger C} {l l' : C.Law} (h : IdleBurden L l l') : C.Superior l l' :=
  L.superior_of_same_conduct h.act h.burden h.receipt h.strict

theorem pick2 {a b : C.Law} (hm : C.feasible = {a, b}) (hn : ¬ C.Justified b) (c : C.Law) :
    C.Justified c ↔ c = a := by
  have hb : b ∈ C.feasible := by rw [hm]; simp
  have ha : a ∈ C.feasible := by rw [hm]; simp
  have hsup : C.Superior a b := by
    by_contra h
    apply hn
    refine ⟨hb, fun l hl => ?_⟩
    rw [hm] at hl
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hl
    rcases hl with rfl | rfl
    · exact h
    · exact fun hs => Contract.superior_asymm hs hs
  constructor
  · rintro ⟨hc, hc'⟩
    rw [hm] at hc
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
    rcases hc with rfl | rfl
    · rfl
    · exact absurd hsup (hc' _ ha)
  · rintro rfl
    refine ⟨ha, fun l hl => ?_⟩
    rw [hm] at hl
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hl
    rcases hl with rfl | rfl
    · exact fun hs => Contract.superior_asymm hs hs
    · exact Contract.superior_asymm hsup

theorem pick2_sup {a b : C.Law} (hm : C.feasible = {a, b}) (h : C.Superior a b) (c : C.Law) :
    C.Justified c ↔ c = a :=
  pick2 hm (fun hj => hj.2 a (by rw [hm]; simp) h) c

theorem picks_iff_of_not_justified {a b : C.Law} (hm : C.feasible = {a, b}) (hn : ¬ C.Justified b) (c : C.Law) :
    Picks a c ↔ C.Justified c :=
  (pick2 hm hn c).symm

theorem picks_iff_of_superior {a b : C.Law} (hm : C.feasible = {a, b}) (h : C.Superior a b) (c : C.Law) :
    Picks a c ↔ C.Justified c :=
  (pick2_sup hm h c).symm

theorem picks_iff_of_idle {L : Contract.Ledger C} {a b : C.Law} (hm : C.feasible = {a, b}) (h : IdleBurden L a b)
    (c : C.Law) : Picks a c ↔ C.Justified c :=
  picks_iff_of_superior hm h.superior c

theorem picks_iff_cascade {I : Institutions C} {t : ℝ} {a : C.Law} (h : C.Cascade I t = {a}) (c : C.Law) :
    Picks a c ↔ c ∈ C.Cascade I t := by
  rw [h]; exact Iff.rfl

theorem picks_iff_stepP5 {a : C.Law} (h : SettledFamilies.stepP5 C = {a}) (c : C.Law) :
    Picks a c ↔ c ∈ SettledFamilies.stepP5 C := by
  rw [h]; exact Iff.rfl

theorem kept_iff_not_superior {a b : C.Law} (hm : C.feasible = {a, b}) : Kept a ↔ ¬ C.Superior b a := by
  have ha : a ∈ C.feasible := by rw [hm]; simp
  constructor
  · intro h; exact h.2 b (by rw [hm]; simp)
  · intro h
    refine ⟨ha, fun l hl => ?_⟩
    rw [hm] at hl
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hl
    rcases hl with rfl | rfl
    · exact fun hs => Contract.superior_asymm hs hs
    · exact h

end Qual
end Clauses
end Lex
