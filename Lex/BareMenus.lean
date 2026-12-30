import Lex.BareAnyTwo
import Lex.TransferFamilies
import Lex.SmallTable

namespace Lex.BareMenus

open Contract BareAnyTwo

variable {W : World} {C : Contract W} {S : Set C.Law} {compt : C.State → W.Being → Prop} {t : ℝ}
  {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ}

private theorem two_free {s s' f f' r r' l l' : Prop} (h1 : s) (h2 : s') (h3 : r ↔ r') :
    ¬(((s → s') ∧ (f → f') ∧ (r → r') ∧ (l → l')) ∧ (s' ∧ ¬s ∨ f' ∧ ¬f ∨ r' ∧ ¬r ∨ l' ∧ ¬l)) ↔
      ((f → f') → (l → l') → (f' → f) ∧ (l' → l)) := by tauto

private theorem two_floor {s s' f f' r r' l l' : Prop} (h1 : s ↔ s') (h2 : f' ↔ f) (h3 : r' ↔ r) :
    (((s → s') ∧ (f → f') ∧ (r → r') ∧ (l → l')) ∧ (s' ∧ ¬s ∨ f' ∧ ¬f ∨ r' ∧ ¬r ∨ l' ∧ ¬l)) ↔ l' ∧ ¬l := by tauto

theorem kept_iff (hneg : ∀ a ∈ S, ∀ b ∈ S, negS C a = negS C b)
    (hr : ∀ a ∈ S, ∀ b ∈ S, (AlikeReading.RightsTestR C A a ↔ AlikeReading.RightsTestR C A b))
    (hf : ∀ a ∈ S, ∀ b ∈ S, (FreedomTest C compt a ↔ FreedomTest C compt b)) (a : C.Law) :
    a ∈ OrderOfDecision C A S compt t ↔ a ∈ S ∧ (Floor C t a ∨ ∀ b ∈ S, ¬ Floor C t b) := by
  have hsuf : ∀ a ∈ S, SufferingTest C A S a := fun a ha l hl hsup => by
    rw [hneg l hl a ha] at hsup
    exact absurd hsup (OrdinalSuffering.not_superiorP_self _)
  unfold OrderOfDecision MinCascade.undom MinCascade.Dom odTests
  simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, exists_eq_or_imp,
    exists_eq_left]
  constructor
  · rintro ⟨ha, h⟩
    refine ⟨ha, or_iff_not_imp_left.2 fun hfl b hb hbf => h b hb ⟨⟨fun _ => hsuf b hb, (hf a ha b hb).1,
      (hr a ha b hb).1, fun h' => absurd h' hfl⟩, Or.inr (Or.inr (Or.inr ⟨hbf, hfl⟩))⟩⟩
  · rintro ⟨ha, h⟩
    refine ⟨ha, fun b hb hd => ?_⟩
    rcases hd.2 with h1 | h1 | h1 | h1
    · exact h1.2 (hsuf a ha)
    · exact h1.2 ((hf a ha b hb).2 h1.1)
    · exact h1.2 ((hr a ha b hb).2 h1.1)
    · exact h.elim h1.2 fun h => h b hb h1.1

theorem kept_floor (hneg : ∀ a ∈ S, ∀ b ∈ S, negS C a = negS C b)
    (hr : ∀ a ∈ S, ∀ b ∈ S, (AlikeReading.RightsTestR C A a ↔ AlikeReading.RightsTestR C A b))
    (hf : ∀ a ∈ S, ∀ b ∈ S, (FreedomTest C compt a ↔ FreedomTest C compt b)) (hex : ∃ b ∈ S, Floor C t b) :
    OrderOfDecision C A S compt t = {a | a ∈ S ∧ ∀ s b, t ≤ C.welfare a s b} := by
  ext a
  rw [kept_iff hneg hr hf]
  obtain ⟨b, hb, hbf⟩ := hex
  exact and_congr_right fun _ => ⟨fun h => h.resolve_right fun h' => h' b hb hbf, Or.inl⟩

theorem kept_free (hneg : ∀ a ∈ S, ∀ b ∈ S, negS C a = negS C b)
    (hr : ∀ a ∈ S, ∀ b ∈ S, (AlikeReading.RightsTestR C A a ↔ AlikeReading.RightsTestR C A b)) (a : C.Law) :
    a ∈ OrderOfDecision C A S compt t ↔ a ∈ S ∧ ∀ b ∈ S, (FreedomTest C compt a → FreedomTest C compt b) →
      (Floor C t a → Floor C t b) → (FreedomTest C compt b → FreedomTest C compt a) ∧ (Floor C t b → Floor C t a) := by
  have hsuf : ∀ a ∈ S, SufferingTest C A S a := fun a ha l hl hsup => by
    rw [hneg l hl a ha] at hsup
    exact absurd hsup (OrdinalSuffering.not_superiorP_self _)
  unfold OrderOfDecision MinCascade.undom MinCascade.Dom odTests
  simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, exists_eq_or_imp,
    exists_eq_left]
  refine and_congr_right fun ha => forall_congr' fun b => forall_congr' fun hb => ?_
  exact two_free (hsuf a ha) (hsuf b hb) (hr a ha b hb)

theorem kept_both (hneg : ∀ a ∈ S, ∀ b ∈ S, negS C a = negS C b)
    (hr : ∀ a ∈ S, ∀ b ∈ S, (AlikeReading.RightsTestR C A a ↔ AlikeReading.RightsTestR C A b))
    (hex : ∃ b ∈ S, FreedomTest C compt b ∧ Floor C t b) (a : C.Law) :
    a ∈ OrderOfDecision C A S compt t ↔ a ∈ S ∧ FreedomTest C compt a ∧ Floor C t a := by
  rw [kept_free hneg hr]
  obtain ⟨b, hb, h1, h2⟩ := hex
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h c _ _ _ => ⟨fun _ => h.1, fun _ => h.2⟩⟩
  have := h b hb (fun _ => h1) fun _ => h2
  exact ⟨this.1 h1, this.2 h2⟩

theorem no_excuse_iff {a b : C.Law} {G : Finset W.Being} (ho : ∀ s x, x ∉ G → C.welfare a s x = C.welfare b s x)
    (ha : a ∈ C.feasible) (hb : C.Justified b) : ExcusedV C id a b ↔ C.Prefers a b ∧ C.Prefers b a := by
  refine ⟨fun h => ⟨h, ?_⟩, fun h => h.1⟩
  have hw := (FiniteLots.prefersP_iff (onLots G ho)).1 h
  refine (FiniteLots.prefersP_iff (onLots G fun s x hx => (ho s x hx).symm)).2 fun φ hφ => not_lt.1 fun hlt => ?_
  exact hb.2 a ha ((FiniteLots.superiorP_iff (onLots G ho)).2 ⟨hw, φ, hφ, hlt⟩)

theorem kept_families {κ : Type*} (f : C.Law → κ) (hneg : ∀ a ∈ S, ∀ b ∈ S, f a = f b → negS C a = negS C b)
    (hx : ∀ a ∈ S, ∀ b ∈ S, f a ≠ f b → ¬ ExcusedV C id a b)
    (hf : ∀ a ∈ S, ∀ b ∈ S, f a = f b → (FreedomTest C compt a ↔ FreedomTest C compt b))
    (hr : ∀ a ∈ S, ∀ b ∈ S, f a = f b → (RightsTest C a ↔ RightsTest C b)) (a : C.Law) :
    a ∈ OrderOfDecision C id S compt t ↔ a ∈ S ∧ (Floor C t a ∨ ∀ b ∈ S, f b = f a → ¬ Floor C t b) ∧
      ∀ b ∈ S, f b ≠ f a → ¬ MinCascade.Dom (odTests C id S compt t) a b := by
  have hsuf : ∀ a ∈ S, ∀ b ∈ S, f a = f b → SufferingTest C id S a → SufferingTest C id S b := by
    intro a ha b hb hab h l hl hsup
    by_cases hlb : f l = f b
    · rw [hneg l hl b hb hlb] at hsup
      exact absurd hsup (OrdinalSuffering.not_superiorP_self _)
    · rw [← hneg a ha b hb hab] at hsup
      exact absurd (h l hl hsup) (hx a ha l hl fun e => hlb (e.symm.trans hab))
  have hsame : ∀ a ∈ S, ∀ b ∈ S, f b = f a →
      (MinCascade.Dom (odTests C id S compt t) a b ↔ Floor C t b ∧ ¬ Floor C t a) := by
    intro a ha b hb hab
    have h1 : SufferingTest C id S a ↔ SufferingTest C id S b := ⟨hsuf a ha b hb hab.symm, hsuf b hb a ha hab⟩
    have h2 := hf b hb a ha hab
    have h3 : AlikeReading.RightsTestR C id b ↔ AlikeReading.RightsTestR C id a := hr b hb a ha hab
    unfold MinCascade.Dom odTests
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, exists_eq_or_imp, exists_eq_left]
    exact two_floor h1 h2 h3
  constructor
  · rintro ⟨ha, h⟩
    exact ⟨ha, or_iff_not_imp_left.2 fun hfl b hb hab hbf => h b hb ((hsame a ha b hb hab).2 ⟨hbf, hfl⟩),
      fun b hb _ => h b hb⟩
  · rintro ⟨ha, h1, h2⟩
    refine ⟨ha, fun b hb hd => ?_⟩
    by_cases hab : f b = f a
    · have := (hsame a ha b hb hab).1 hd
      exact h1.elim this.2 fun h => h b hb hab this.1
    · exact h2 b hb hab hd

section Example

open SmallTable

noncomputable def tb (l : Fin 3) (_ : Fin 3) (b : Fin 5) : ℝ :=
  ![![2, 9, 9, 9, 9], ![4, 5, 6, 7, 8], ![4, 4, 7, 7, 5]] l b

example : OrderOfDecision (mk tb) id Set.univ (fun _ _ => True) 4 = {l | l ∈ Set.univ ∧ ∀ s b, 4 ≤ (mk tb).welfare l s b} ∧
    (1 : Fin 3) ∈ OrderOfDecision (mk tb) id Set.univ (fun _ _ => True) 4 ∧
      (0 : Fin 3) ∉ OrderOfDecision (mk tb) id Set.univ (fun _ _ => True) 4 := by
  have h0 : ∀ l (s : Fin 3) b, 0 ≤ tb l s b := fun l s b => by fin_cases l <;> fin_cases b <;> norm_num [tb]
  have h1 : ∀ b : Fin 5, 4 ≤ tb 1 0 b := fun b => by fin_cases b <;> norm_num [tb]
  have e := kept_floor (C := mk tb) (A := id) (S := Set.univ) (compt := fun _ _ => True) (t := 4)
    (fun a _ b _ => (negS_zero (h0 a)).trans (negS_zero (h0 b)).symm) (fun a _ b _ => iff_of_true (rights a) (rights b))
    (fun a _ b _ => iff_of_true (freedomTest_of_free _ fun _ _ => trivial) (freedomTest_of_free _ fun _ _ => trivial))
    ⟨(1 : Fin 3), trivial, fun _ b => h1 b⟩
  refine ⟨e, ?_, ?_⟩
  · rw [e]
    exact ⟨trivial, fun _ b => h1 b⟩
  · rw [e]
    rintro ⟨-, h⟩
    have h2 : (4 : ℝ) ≤ tb 0 0 0 := h (0 : Fin 3) (0 : Fin 5)
    norm_num [tb] at h2

end Example

end Lex.BareMenus

#print axioms Lex.BareMenus.kept_iff
#print axioms Lex.BareMenus.kept_floor
#print axioms Lex.BareMenus.kept_free
#print axioms Lex.BareMenus.kept_both
#print axioms Lex.BareMenus.no_excuse_iff
#print axioms Lex.BareMenus.kept_families
