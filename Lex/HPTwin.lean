import Lex.Axioms

namespace Lex.HPTwin

open Contract

variable {W : World} {C : Contract W}

def Twin (C : Contract W) (l l' : C.Law) : Prop := ∀ s b, C.welfare l s b = C.welfare l' s b

theorem Twin.prefers {l l' : C.Law} (h : Twin C l l') : C.Prefers l l' ∧ C.Prefers l' l :=
  ⟨prefers_of_le fun s b => (h s b).ge, prefers_of_le fun s b => (h s b).le⟩

theorem Twin.superior_left {l l' l'' : C.Law} (h : Twin C l l') : C.Superior l'' l ↔ C.Superior l'' l' :=
  ⟨fun hs => superior_of_superior_of_prefers hs h.prefers.1,
   fun hs => superior_of_superior_of_prefers hs h.prefers.2⟩

theorem Twin.superior_right {l l' l'' : C.Law} (h : Twin C l l') : C.Superior l l'' ↔ C.Superior l' l'' :=
  ⟨fun hs => superior_of_prefers_of_superior h.prefers.2 hs,
   fun hs => superior_of_prefers_of_superior h.prefers.1 hs⟩

theorem Twin.justified_iff {l t : C.Law} (h : Twin C l t) (hl : l ∈ C.feasible) (ht : t ∈ C.feasible) :
    C.Justified l ↔ C.Justified t :=
  ⟨fun ⟨_, hno⟩ => ⟨ht, fun l'' hl'' hs => hno l'' hl'' (h.superior_left.2 hs)⟩,
   fun ⟨_, hno⟩ => ⟨hl, fun l'' hl'' hs => hno l'' hl'' (h.superior_left.1 hs)⟩⟩

theorem limit_idle_of_twins {S : Set C.Law}
    (htwin : ∀ l ∈ C.feasible, l ∉ S → ∃ t ∈ C.feasible, t ∈ S ∧ Twin C l t) {l : C.Law} (hS : l ∈ S) :
    C.JustifiedWithin S l ↔ C.Justified l := by
  constructor
  · rintro ⟨hf, -, hno⟩
    refine ⟨hf, fun l'' hl'' hsup => ?_⟩
    by_cases h'' : l'' ∈ S
    · exact hno l'' hl'' h'' hsup
    · obtain ⟨t, ht, htS, htw⟩ := htwin l'' hl'' h''
      exact hno t ht htS (htw.superior_right.1 hsup)
  · rintro ⟨hf, hno⟩
    exact ⟨hf, hS, fun l'' hl'' _ => hno l'' hl''⟩

end Lex.HPTwin
