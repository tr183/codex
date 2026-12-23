import Lex.FiniteLots
import Lex.CrossingLottery
import Lex.SmallTable
import Lex.GroupLift
import Lex.TwoPositions

namespace Lex.PassingBan

open Contract FiniteLots

section Ban

variable {W : World} {C : Contract W} {ban per : C.Law} {compt : C.State → W.Being → Prop} {t : ℝ}

theorem not_prefers_permission (ha : Floor C t ban) (hb : ¬ Floor C t per) :
    ¬ PrefersP C (C.welfare per) (C.welfare ban) := by
  simp only [Floor, not_forall, not_le] at hb
  obtain ⟨s, b, h⟩ := hb
  refine not_prefers_of_cap (l := ban) (l' := per) t (fun s b => ?_) ⟨s, b, ?_⟩
  · rw [min_eq_right (ha s b)]; exact min_le_right _ _
  · rw [min_eq_right (ha s b), min_eq_left h.le]; exact h

theorem both_justified (hf : ban ∈ C.feasible) (hf' : per ∈ C.feasible) (ha : Floor C t ban) (hb : ¬ Floor C t per)
    (hnet : ¬ PrefersP C (C.welfare ban) (C.welfare per)) :
    C.JustifiedWithin {ban, per} ban ∧ C.JustifiedWithin {ban, per} per :=
  ⟨(FiniteLots.within_pair hf hf').2 fun h => not_prefers_permission ha hb h.1,
    by rw [Set.pair_comm]; exact (FiniteLots.within_pair hf' hf).2 fun h => hnet h.1⟩

theorem ban_verdict (hF : FreedomTest C compt ban) (hfree : ∀ x y, C.free per x y)
    (hR : RightsTest C ban ↔ RightsTest C per) (ha : Floor C t ban) (hb : ¬ Floor C t per)
    (hnet : ¬ PrefersP C (C.welfare ban) (C.welfare per)) :
    (¬ SuperiorP C (negS C per) (negS C ban) → OrderOfDecision C id {ban, per} compt t = {ban}) ∧
      (SuperiorP C (negS C per) (negS C ban) → OrderOfDecision C id {ban, per} compt t = {ban, per}) := by
  obtain ⟨h1, h2, h3⟩ := CrossingLottery.curb_freedom_passes (t := t) hF hfree hR
  refine ⟨fun hp => ?_, fun hp => (h2 hp hnet).2 ha hb⟩
  by_cases hs : SuperiorP C (negS C ban) (negS C per)
  · exact (h1 hs (not_prefers_permission ha hb)).1 (Or.inl ha)
  · exact (h3 hs hp).2.1 ha hb

theorem ban_verdict_of_no_lift (hn : ∀ b x, ¬ C.free ban b x → ∀ l' ∈ C.feasible, ¬ ExactLift C ban b x l')
    (hfree : ∀ x y, C.free per x y) (hR : RightsTest C ban ↔ RightsTest C per) (ha : Floor C t ban)
    (hb : ¬ Floor C t per) (hnet : ¬ PrefersP C (C.welfare ban) (C.welfare per)) :
    (¬ SuperiorP C (negS C per) (negS C ban) → OrderOfDecision C id {ban, per} compt t = {ban}) ∧
      (SuperiorP C (negS C per) (negS C ban) → OrderOfDecision C id {ban, per} compt t = {ban, per}) :=
  ban_verdict (GroupLift.passes_of_no_lift hn) hfree hR ha hb hnet

theorem ban_verdict_of_group (hF : ∀ k ∈ C.feasible, k = ban ∨ k = per) {b c : W.Being} {x y : W.Liberty}
    (hne : (b, x) ≠ (c, y)) (hbb : ¬ C.free ban b x) (hbc : ¬ C.free ban c y) (hfree : ∀ x y, C.free per x y)
    (hR : RightsTest C ban ↔ RightsTest C per) (ha : Floor C t ban) (hb : ¬ Floor C t per)
    (hnet : ¬ PrefersP C (C.welfare ban) (C.welfare per)) :
    (¬ SuperiorP C (negS C per) (negS C ban) → OrderOfDecision C id {ban, per} compt t = {ban}) ∧
      (SuperiorP C (negS C per) (negS C ban) → OrderOfDecision C id {ban, per} compt t = {ban, per}) :=
  ban_verdict (GroupLift.passes_of_two_laws hF hne hbb hbc (hfree b x) (hfree c y)) hfree hR ha hb hnet

end Ban

section Coverage

open TwoPositions

variable {W : World} {C : Contract W} {lC lW : C.Law} {x y c w : ℝ}

theorem equal_totals_rejected (h : OnPositions C lC lW (x, y - c) (x - c, y)) (hf : lC ∈ C.feasible)
    (hf' : lW ∈ C.feasible) (hlow : min (x - c) y < min x (y - c)) : ¬ C.JustifiedWithin {lC, lW} lW :=
  fun hJ => absurd ((equal_justified_iff h hf hf').1.1 hJ) (not_le.2 hlow)

theorem smaller_total_rejected (h : OnPositions C lC lW (x, y - c) (x - w, y)) (hf : lC ∈ C.feasible)
    (hf' : lW ∈ C.feasible) (hc : 0 < c) (hcw : c < w) (hlow : x - w ≤ y - c) : ¬ C.JustifiedWithin {lC, lW} lW :=
  fun hJ => absurd ((costlier_justified_iff h hf hf' hc hcw).1 hJ) (not_lt.2 hlow)

end Coverage

namespace Example

open Checks.TwoOffices (world)

noncomputable def wT (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ :=
  if l then (if s = 0 ∧ b = 2 then -2 else if s = 0 ∧ b = 3 then 5 else 0) else 0

def freeT (l : Bool) (b : Fin 5) : Prop := l = true ∨ (b ≠ 0 ∧ b ≠ 1)

noncomputable abbrev cT : Contract world := SmallTable.mk wT freeT

theorem torture_ban_alone : cT.JustifiedWithin {false, true} false ∧ cT.JustifiedWithin {false, true} true ∧
    OrderOfDecision cT id {false, true} (fun _ _ => True) (-1) = {false} := by
  have ha : Floor cT (-1) false := fun s b => by show (-1 : ℝ) ≤ wT false s b; simp [wT]
  have hb : ¬ Floor cT (-1) true := fun h => by
    have := h (0 : Fin 3) (2 : Fin 5)
    have : (-1 : ℝ) ≤ wT true 0 2 := this
    simp [wT] at this
  have hnet : ¬ PrefersP cT (cT.welfare false) (cT.welfare true) := fun h => by
    obtain ⟨T, hT⟩ := (h.apply id chooser_id).exists
    have hT' : cT.value T id true ≤ cT.value T id false := hT
    rw [SmallTable.value_eq, SmallTable.value_eq] at hT'
    simp [Fin.sum_univ_five, Fin.sum_univ_three, wT] at hT'
    norm_num at hT'
  have hs : ¬ SuperiorP cT (negS cT true) (negS cT false) := fun h => by
    refine CrossingLottery.superiorP_asymm h (superiorP_of_le (fun s b => ?_) ⟨(0 : Fin 3), (2 : Fin 5), ?_⟩)
    · rw [SmallTable.negS_eq, SmallTable.negS_eq]
      show min (wT true s b) 0 ≤ min (wT false s b) 0
      simp [wT]
    · rw [SmallTable.negS_eq, SmallTable.negS_eq]
      show min (wT true 0 2) 0 < min (wT false 0 2) 0
      simp [wT]
  obtain ⟨j1, j2⟩ := both_justified (Set.mem_univ _) (Set.mem_univ _) ha hb hnet
  refine ⟨j1, j2, (ban_verdict_of_group (b := (0 : Fin 5)) (c := (1 : Fin 5)) (x := ()) (y := ()) ?_ ?_ ?_ ?_ ?_ ?_ ha
    hb hnet).1 hs⟩
  · intro k _; exact Bool.eq_false_or_eq_true k |>.symm
  · intro h; exact absurd (congrArg Prod.fst h) (by decide)
  · show ¬ freeT false 0; simp [freeT]
  · show ¬ freeT false 1; simp [freeT]
  · intro x _; show freeT true x; exact Or.inl rfl
  · exact iff_of_true (SmallTable.rights _) (SmallTable.rights _)

open TwoPositions TwoPositions.Example

theorem no_immunity_equal {lam : ℝ} (h : 1 ≤ lam) : (1 : ℝ) ≤ lam * 1 ∧ OnPositions (cP 5 6 1 1) true false (5, 6 - 1) (5 - 1, 6) ∧
    ¬ (cP 5 6 1 1).JustifiedWithin {true, false} false :=
  ⟨by linarith, positions 5 6 1 1,
    equal_totals_rejected (positions 5 6 1 1) (Set.mem_univ _) (Set.mem_univ _) (by norm_num)⟩

theorem no_immunity_unequal {lam : ℝ} (h : 1 < lam) : ∃ w : ℝ, 1 < w ∧ w ≤ lam * 1 ∧
    OnPositions (cP 4 5 1 w) true false (4, 5 - 1) (4 - w, 5) ∧
      ¬ (cP 4 5 1 w).JustifiedWithin {true, false} false :=
  ⟨lam, h, by linarith, positions 4 5 1 lam,
    smaller_total_rejected (positions 4 5 1 lam) (Set.mem_univ _) (Set.mem_univ _) one_pos h (by linarith)⟩

end Example

end Lex.PassingBan
