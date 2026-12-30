import Lex.BareRelieved
import Lex.BareStepOneModels

open Filter

namespace Lex.BareFreedPass

open Contract BareStepOne BareRelieved BareStepOneModels SmallTable StruckLift
open Lex.Checks.TwoOffices (world)

section General

variable {W : World} {C : Contract W} {a b : C.Law} {compt : C.State → W.Being → Prop} {t : ℝ}

noncomputable def brings (C : Contract W) (a l : C.Law) (T : ℕ) : ℝ :=
  valueP C T id fun s c => max (C.welfare l s c - C.welfare a s c) 0

open Classical in

noncomputable def costs (C : Contract W) (compt : C.State → W.Being → Prop) (a l : C.Law) (p : W.Being) (T : ℕ) : ℝ :=
  valueP C T id fun s c => if c = p ∧ compt s p then 0 else max (C.welfare a s c - C.welfare l s c) 0

theorem judged_lt_iff (a l : C.Law) (p : W.Being) (T : ℕ) :
    valueP C T id (judged C compt a l p) < C.value T id a ↔ brings C a l T < costs C compt a l p T := by
  have h : valueP C T id (judged C compt a l p) - C.value T id a = brings C a l T - costs C compt a l p T := by
    rw [PairModels.value_eq_valueP]
    unfold brings costs valueP
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [id]
    rw [← mul_sub, ← mul_sub]
    congr 1
    unfold judged
    by_cases e : c = p ∧ compt s p
    · rw [if_pos e, if_pos e]
      rcases le_total (C.welfare l s c) (C.welfare a s c) with h | h
      · rw [max_eq_right h, max_eq_right (by linarith)]; ring
      · rw [max_eq_left h, max_eq_left (by linarith)]; ring
    · rw [if_neg e, if_neg e]
      rcases le_total (C.welfare l s c) (C.welfare a s c) with h | h
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  constructor <;> intro h' <;> linarith

theorem passes_iff : FreedomTest C compt a ↔ ∀ p x, ¬ C.free a p x → ∀ l ∈ C.feasible, ExactLift C a p x l →
    ∀ᶠ T in atTop, brings C a l T < costs C compt a l p T :=
  forall_congr' fun p => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun l => forall_congr' fun _ =>
    forall_congr' fun _ => eventually_congr (Eventually.of_forall fun T => judged_lt_iff a l p T)

theorem fails_iff : ¬ FreedomTest C compt a ↔ ∃ p x, ¬ C.free a p x ∧ ∃ l ∈ C.feasible, ExactLift C a p x l ∧
    ∃ᶠ T in atTop, costs C compt a l p T ≤ brings C a l T := by
  rw [passes_iff]
  simp only [not_forall, exists_prop, Filter.not_eventually, not_lt]

theorem passes_none (h : ∀ p x, ¬ C.free a p x → ∀ l ∈ C.feasible, ¬ ExactLift C a p x l) : FreedomTest C compt a :=
  passes_iff.2 fun p x hx l hl he => absurd he (h p x hx l hl)

theorem struck_passes_iff : FreedomTestS C compt a ↔ ∀ p x, ¬ C.free a p x → ∀ l ∈ C.feasible, LiftS C a p x l →
    ∀ᶠ T in atTop, brings C a l T < costs C compt a l p T :=
  forall_congr' fun p => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun l => forall_congr' fun _ =>
    forall_congr' fun _ => eventually_congr (Eventually.of_forall fun T => judged_lt_iff a l p T)

theorem forbids_first_iff (hl : Raised C a b) (hs : Relieved C a b) (hFa : ¬ FreedomTest C compt a)
    (hFb : FreedomTest C compt b) (hR : RightsTest C a ↔ RightsTest C b) :
    a ∈ OrderOfDecision C id {a, b} compt t ↔
      SuperiorP C (negS C a) (negS C b) ∨ (Floor C t a ∧ ¬ Floor C t b) := by
  have sa : SufferingTest C id {a, b} a := OrdinalSuffering.suff_pass_not hs.not_superior
  constructor
  · intro h
    rcases WithheldPower.mem_od_pair_four.1 h with (h | h | h | h) | h
    · left
      by_contra hn
      refine h.2 ?_
      rw [Set.pair_comm]; exact OrdinalSuffering.suff_pass_not hn
    · exact absurd h.1 hFa
    · exact absurd (hR.1 h.1) h.2
    · exact Or.inr h
    · exact absurd (h.2.1 hFb) hFa
  · rintro (h | h)
    · exact WithheldPower.mem_od_pair_four.2 (Or.inl (Or.inl ⟨sa, OrdinalSuffering.suff_fail_sup h hl.not_prefers⟩))
    · exact WithheldPower.mem_od_pair_four.2 (Or.inl (Or.inr (Or.inr (Or.inr h))))

theorem forbids_second_never (hl : Raised C a b) (hs : Relieved C a b) (hFa : FreedomTest C compt a)
    (hFb : ¬ FreedomTest C compt b) (hR : RightsTest C a ↔ RightsTest C b) :
    b ∉ OrderOfDecision C id {a, b} compt t := by
  have sa : SufferingTest C id {a, b} a := OrdinalSuffering.suff_pass_not hs.not_superior
  intro h
  rcases WithheldPower.mem_od_pair_four'.1 h with (h | h | h | h) | h
  · exact absurd sa h.2
  · exact absurd h.1 hFb
  · exact absurd (hR.2 h.1) h.2
  · exact absurd (hl.floor_up h.1) h.2
  · exact absurd (h.2.1 hFa) hFb

end General

theorem pass_though_worse :
    FreedomTest (mk (two 0 0 1 3) fr) (fun _ _ => True) false ∧
      ¬ FreeingLowers (mk (two 0 0 1 3) fr) (fun _ _ => True) false := by
  constructor
  · intro c y hc l _ he
    rw [only hc he.frees, holder hc]
    have hj : ∀ s b, judged (mk (two 0 0 1 3) fr) (fun _ _ => True) false true (0 : Fin 5) s b = lev 1 0 s b := by
      intro s b
      unfold judged
      by_cases hb : b = 0
      · subst hb; norm_num [two, lev]
      · simp [hb, two, lev]
    refine Eventually.of_forall fun T => ?_
    rw [SmallTable.valueP_eq, SmallTable.value_eq]
    simp only [hj]
    show ∑ s : Fin 3, ∑ b : Fin 5, id (lev 1 0 s b) < ∑ s : Fin 3, ∑ b : Fin 5, id (lev 1 3 s b)
    rw [lev_sum, lev_sum]; simp only [id]; norm_num
  · intro h
    have := (h (0 : Fin 5) () bound true (Set.mem_univ _) lift).1 (0 : Fin 3) trivial
    change two 0 0 1 3 false 0 0 ≤ two 0 0 1 3 true 0 0 at this
    norm_num [two, lev] at this

example (p : Fin 5) (x : Unit) (hx : ¬ (mk (two 0 0 1 3) fr).free false p x) (l : Bool)
    (he : ExactLift (mk (two 0 0 1 3) fr) false p x l) :
    ∀ᶠ T in atTop, brings (mk (two 0 0 1 3) fr) false l T < costs (mk (two 0 0 1 3) fr) (fun _ _ => True) false l p T :=
  passes_iff.1 pass_though_worse.1 p x hx l (Set.mem_univ _) he

end Lex.BareFreedPass

#print axioms Lex.BareFreedPass.judged_lt_iff
#print axioms Lex.BareFreedPass.passes_iff
#print axioms Lex.BareFreedPass.fails_iff
#print axioms Lex.BareFreedPass.passes_none
#print axioms Lex.BareFreedPass.struck_passes_iff
#print axioms Lex.BareFreedPass.forbids_first_iff
#print axioms Lex.BareFreedPass.forbids_second_never
#print axioms Lex.BareFreedPass.pass_though_worse
