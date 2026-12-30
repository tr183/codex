import Lex.ChecksTogether

namespace Lex.DeeperHarm

open Contract ChecksTogether

variable {W : World} {C : Contract W} {a b : C.Law} {P : Finset (C.State × W.Being)} {compt : C.State → W.Being →
    Prop} {t : ℝ}
  {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ}

theorem newLowAt_of_deeper {u : C.Law → C.State → W.Being → ℝ} (same : ∀ s x, (s, x) ∉ P → u b s x = u a s x)
    (low : ∃ p ∈ P, ∀ q ∈ P, u b p.1 p.2 < u a q.1 q.2) : NewLowAt u b a := by
  classical
  obtain ⟨p, hp, hlt⟩ := low
  obtain ⟨q, hq, hmin⟩ := P.exists_min_image (fun q => u a q.1 q.2) ⟨p, hp⟩
  refine ⟨u a q.1 q.2, fun s x => ?_, p.1, p.2, hlt q hq, hmin p hp⟩
  by_cases h : (s, x) ∈ P
  · exact Or.inr (hmin _ h)
  · exact Or.inl (same s x h)

theorem kept_of_deeper (same : ∀ s x, (s, x) ∉ P → C.welfare b s x = C.welfare a s x)
    (sameS : ∀ s x, (s, x) ∉ P → A (negS C b) s x = A (negS C a) s x)
    (low : ∃ p ∈ P, ∀ q ∈ P, C.welfare b p.1 p.2 < C.welfare a q.1 q.2)
    (deep : ∃ p ∈ P, ∀ q ∈ P, A (negS C b) p.1 p.2 < A (negS C a) q.1 q.2) (free : ∀ x z, C.free a x z)
    (rights : AlikeReading.RightsTestR C A b → AlikeReading.RightsTestR C A a) : a ∈ OrderOfDecision C A {a,
      b} compt t := by
  refine kept_on_menu (l₀ := a) (Set.mem_insert _ _) free ?_ ?_ ?_ <;> rintro m (rfl | rfl) hne
  · exact id
  · exact rights
  · exact absurd rfl hne
  · exact newLowAt_of_deeper same low
  · exact absurd rfl hne
  · exact newLowAt_of_deeper (u := fun l => A (negS C l)) sameS deep

theorem alone_of_deeper (same : ∀ s x, (s, x) ∉ P → C.welfare b s x = C.welfare a s x)
    (sameS : ∀ s x, (s, x) ∉ P → A (negS C b) s x = A (negS C a) s x)
    (low : ∃ p ∈ P, ∀ q ∈ P, C.welfare b p.1 p.2 < C.welfare a q.1 q.2)
    (deep : ∃ p ∈ P, ∀ q ∈ P, A (negS C b) p.1 p.2 < A (negS C a) q.1 q.2) (free : ∀ x z, C.free a x z)
    (rights : AlikeReading.RightsTestR C A b → AlikeReading.RightsTestR C A a) (floor : Floor C t a)
    (below : ∃ s x, C.welfare b s x < t) : OrderOfDecision C A {a, b} compt t = {a} := by
  refine alone_on_menu (l₀ := a) (Set.mem_insert _ _) free ?_ ?_ ?_ floor ?_ <;> rintro m (rfl | rfl) hne
  · exact id
  · exact rights
  · exact absurd rfl hne
  · exact newLowAt_of_deeper same low
  · exact absurd rfl hne
  · exact newLowAt_of_deeper (u := fun l => A (negS C l)) sameS deep
  · exact absurd rfl hne
  · exact below

def exTab (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ :=
  if b = 4 then 5 else if b = 0 then (if l then -2 else if s = 0 then -6 else -2) else (if l then -1 else 9)

def exP : Finset (Fin 3 × Fin 5) := Finset.univ.filter fun q => q.2 ≠ 4

theorem exTab_same (s : Fin 3) (b : Fin 5) (h : (s, b) ∉ exP) : exTab false s b = exTab true s b := by
  have hb : b = 4 := by simpa [exP] using h
  subst hb; norm_num [exTab]

theorem exTab_low : ∀ q ∈ exP, exTab false 0 0 < exTab true q.1 q.2 ∧
    min (exTab false 0 0) 0 < min (exTab true q.1 q.2) 0 := by
  rintro ⟨s, b⟩ hq
  have hb : b ≠ 4 := (Finset.mem_filter.1 hq).2
  by_cases h0 : b = 0
  · subst h0; norm_num [exTab]
  · norm_num [exTab, hb, h0]

theorem exTab_sameS (s : Fin 3) (b : Fin 5) (h : (s, b) ∉ exP) :
    negS (SmallTable.mk exTab) false s b = negS (SmallTable.mk exTab) true s b := by
  rw [SmallTable.negS_eq, SmallTable.negS_eq]
  show min (exTab false s b) 0 = min (exTab true s b) 0
  rw [exTab_same s b h]

theorem exTab_deep (q : Fin 3 × Fin 5) (hq : q ∈ exP) :
    negS (SmallTable.mk exTab) false (0 : Fin 3) (0 : Fin 5) < negS (SmallTable.mk exTab) true q.1 q.2 := by
  rw [SmallTable.negS_eq, SmallTable.negS_eq]
  exact (exTab_low q hq).2

example (compt : Fin 3 → Fin 5 → Prop) (t : ℝ) : true ∈ OrderOfDecision (SmallTable.mk exTab) id {true,
    false} compt t :=
  kept_of_deeper (C := SmallTable.mk exTab) (P := exP) (A := id) exTab_same exTab_sameS
    ⟨(0, 0), by simp [exP], fun q hq => (exTab_low q hq).1⟩ ⟨(0, 0), by simp [exP], exTab_deep⟩ (fun _ _ => trivial)
    fun _ => SmallTable.rights _

example (compt : Fin 3 → Fin 5 → Prop) : OrderOfDecision (SmallTable.mk exTab) id {true, false} compt (-2) = {true} :=
  alone_of_deeper (C := SmallTable.mk exTab) (P := exP) (A := id) exTab_same exTab_sameS
    ⟨(0, 0), by simp [exP], fun q hq => (exTab_low q hq).1⟩ ⟨(0, 0), by simp [exP], exTab_deep⟩ (fun _ _ => trivial)
    (fun _ => SmallTable.rights _)
    (fun s b => by show -2 ≤ exTab true s b; unfold exTab; split_ifs <;> first | (norm_num; done) | simp_all)
    ⟨(0 : Fin 3), (0 : Fin 5), by show exTab false 0 0 < -2; norm_num [exTab]⟩

end Lex.DeeperHarm
