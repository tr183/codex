import Lex.BareLifeFacts
import Lex.RulesAbove

namespace Lex.BareAcrossModels

open Finset Filter Contract BareLifeFacts
open BareLifeBans (massOf massOf_nonneg)

variable {W : World} {C : Contract W}

theorem ban_prefers {G : Finset W.Being} {lB lP : C.Law} {victim left : C.State → W.Being → Prop} {lo h D k b : ℝ} (hh : 0 < h)
    (hD : 0 ≤ D) (hb : 0 ≤ b) (hV : ∀ s x, victim s x → C.welfare lP s x ≤ lo ∧ C.welfare lP s x + h ≤ C.welfare lB s x)
    (hE : ∀ s x, C.welfare lB s x < C.welfare lP s x →
      left s x ∧ x ∈ G ∧ lo ≤ C.welfare lB s x ∧ C.welfare lP s x ≤ C.welfare lB s x + D ∧ lo + h ≤ C.welfare lB s x + D)
    (hk : (1 + b) * massOf C G left ≤ k * massOf C G victim) (stake : k * D ≤ (1 + b) * h) : C.Prefers lB lP := by
  refine facts_prefers (G := G) (P := victim) (g := fun _ _ => h) (c := fun _ _ => D) (lo := lo) (hi := lo + h) (by linarith)
    (fun _ _ _ => hh.le) (fun s x hx => ⟨(hV s x hx).1, (hV s x hx).2, by linarith [(hV s x hx).1]⟩) (fun s x hx => (hE s x hx).2)
    ((paid_le hD fun s x hx => (hE s x hx).1).trans ?_)
  show _ ≤ sparedSum C G victim fun _ _ => h
  unfold sparedSum
  rw [sum_const]
  have hm : 0 ≤ massOf C G victim := massOf_nonneg _ _
  have e1 := mul_le_mul_of_nonneg_right hk hD
  have e2 := mul_le_mul_of_nonneg_right stake hm
  have h1 : 0 < 1 + b := by linarith
  refine le_of_mul_le_mul_left (a := 1 + b) ?_ h1
  calc (1 + b) * (massOf C G left * D) = (1 + b) * massOf C G left * D := by ring
    _ ≤ k * massOf C G victim * D := e1
    _ = k * D * massOf C G victim := by ring
    _ ≤ (1 + b) * h * massOf C G victim := e2
    _ = _ := by ring

open RulesAbove in

theorem permRejected_of_facts {S : Set PairModel} (G : ∀ M : PairModel, Finset M.W.Being)
    (P : ∀ M : PairModel, M.C.State → M.W.Being → Prop) (g c : ∀ M : PairModel, M.C.State → M.W.Being → ℝ) (lo hi : PairModel → ℝ)
    (h : ∀ M ∈ S, lo M < hi M) (hg : ∀ M ∈ S, ∀ s b, P M s b → 0 ≤ g M s b)
    (hP : ∀ M ∈ S, ∀ s b, P M s b → M.C.welfare M.lP s b ≤ lo M ∧
      M.C.welfare M.lP s b + g M s b ≤ M.C.welfare M.lB s b ∧ M.C.welfare M.lP s b + g M s b ≤ hi M)
    (hL : ∀ M ∈ S, ∀ s b, M.C.welfare M.lB s b < M.C.welfare M.lP s b → b ∈ G M ∧ lo M ≤ M.C.welfare M.lB s b ∧
      M.C.welfare M.lP s b ≤ M.C.welfare M.lB s b + c M s b ∧ hi M ≤ M.C.welfare M.lB s b + c M s b)
    (total : ∀ M ∈ S, paid M.C (G M) (M.C.welfare M.lB) (M.C.welfare M.lP) (c M) ≤ sparedSum M.C (G M) (P M) (g M))
    (one : ∃ M ∈ S, paid M.C (G M) (M.C.welfare M.lB) (M.C.welfare M.lP) (c M) < sparedSum M.C (G M) (P M) (g M)) :
    PairModel.PermRejected S := by
  refine ⟨fun M hM => facts_prefers (h M hM) (hg M hM) (hP M hM) (hL M hM) (total M hM), ?_⟩
  obtain ⟨M, hM, hlt⟩ := one
  exact ⟨M, hM, (facts_superior (h M hM) (hg M hM) (hP M hM) (hL M hM) hlt).2⟩

def ActFacts (C : Contract W) (lB lP : C.Law) (r : ℝ → ℝ → Prop) : Prop :=
  ∃ (G : Finset W.Being) (victim left : C.State → W.Being → Prop) (lo h D k b : ℝ), 0 < h ∧ 0 ≤ D ∧ 0 ≤ b ∧
    (∀ s x, victim s x → x ∈ G ∧ C.welfare lP s x ≤ lo ∧ C.welfare lP s x + h ≤ C.welfare lB s x) ∧
    (∀ s x, C.welfare lB s x < C.welfare lP s x →
      left s x ∧ x ∈ G ∧ lo ≤ C.welfare lB s x ∧ C.welfare lP s x ≤ C.welfare lB s x + D ∧ lo + h ≤ C.welfare lB s x + D) ∧
    (∃ s x, victim s x) ∧ (1 + b) * massOf C G left ≤ k * massOf C G victim ∧ r (k * D) ((1 + b) * h)

theorem ActFacts.superior {lB lP : C.Law} (F : ActFacts C lB lP (· < ·)) : C.Superior lB lP := by
  obtain ⟨G, victim, left, lo, h, D, k, b, hh, hD, hb, hV, hE, hs, hk, hlt⟩ := F
  exact (ban_facts hh hD hb hV hE hs hk hlt).1

theorem ActFacts.prefers {lB lP : C.Law} (F : ActFacts C lB lP (· ≤ ·)) : C.Prefers lB lP := by
  obtain ⟨G, victim, left, lo, h, D, k, b, hh, hD, hb, hV, hE, hs, hk, hle⟩ := F
  exact ban_prefers hh hD hb (fun s x hx => (hV s x hx).2) hE hk hle

open RulesAbove in

theorem permRejected_of_ban {S : Set PairModel} (each : ∀ M ∈ S, ActFacts M.C M.lB M.lP (· ≤ ·))
    (one : ∃ M ∈ S, ActFacts M.C M.lB M.lP (· < ·)) : PairModel.PermRejected S ∧ ¬ PairModel.BanRejected S := by
  have hr : PairModel.PermRejected S := by
    obtain ⟨M, hM, F⟩ := one
    exact ⟨fun M hM => (each M hM).prefers, M, hM, F.superior.2⟩
  exact ⟨hr, PairModel.ban_only hr⟩

theorem idle_of_superior {l l' : C.Law} (hf : l' ∈ C.feasible) (hs : C.Superior l' l) :
    ¬ C.Justified l ∧ (∀ (I : Institutions C) (t : ℝ), l ∉ C.Cascade I t) ∧
      (∀ (I : Institutions C) (t : ℝ) (permits : C.Law → Prop), l ∉ OrderL C I t (TRules C permits)) ∧
      ∀ m, C.Superior l m → C.Superior l' m :=
  ⟨fun hj => hj.2 l' hf hs, fun _ _ h => (cascade_justified h).2 l' hf hs,
    fun _ _ _ => not_mem_orderL_tRules_of_superior hf hs, fun _ hm => superior_trans hs hm⟩

theorem idle_law_by_law {lB lP : C.Law} (hf : lB ∈ C.feasible) (F : ActFacts C lB lP (· < ·)) :
    ¬ C.Justified lP ∧ (∀ (I : Institutions C) (t : ℝ), lP ∉ C.Cascade I t) ∧
      (∀ (I : Institutions C) (t : ℝ) (permits : C.Law → Prop), lP ∉ OrderL C I t (TRules C permits)) ∧
      ∀ m, C.Superior lP m → C.Superior lB m := idle_of_superior hf F.superior

theorem rule_idle_of_each {permits : C.Law → Prop}
    (h : ∀ l ∈ C.feasible, permits l → ∃ l' ∈ C.feasible, ¬ permits l' ∧ C.Superior l' l) {l : C.Law} :
    C.JustifiedWithin {l | ¬ permits l} l ↔ C.Justified l ∧ ¬ permits l :=
  justifiedWithin_iff_of_dominated fun l hl hS => let ⟨l', hl', hn, hs⟩ := h l hl (not_not.1 hS); ⟨l', hl', hn, hs⟩

section Example

open SmallTable

theorem bomb_facts : ActFacts (mk bomb) true false (· < ·) := by
  classical
  refine ⟨Finset.univ, fun (s : Fin 3) (b : Fin 5) => (s = 0 ∨ s = 1) ∧ b = 1, fun (s : Fin 3) (b : Fin 5) => s = 0 ∧ b = 2, 0, 5, 6, 1, 1,
    by norm_num, by norm_num, by norm_num, fun s x h => ?_, fun s x h => ?_, ⟨(0 : Fin 3), (1 : Fin 5), by decide⟩, ?_, by norm_num⟩
  · obtain ⟨hs, rfl⟩ := h
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · show bomb false s 1 ≤ 0
      rcases hs with rfl | rfl <;> norm_num [bomb]
    · show bomb false s 1 + 5 ≤ bomb true s 1
      rcases hs with rfl | rfl <;> norm_num [bomb]
  · have h' : bomb true s x < bomb false s x := h
    show (s = 0 ∧ x = 2) ∧ x ∈ Finset.univ ∧ 0 ≤ bomb true s x ∧ bomb false s x ≤ bomb true s x + 6 ∧ 0 + 5 ≤ bomb true s x + 6
    fin_cases s <;> fin_cases x <;>
      first | (exfalso; revert h'; norm_num [bomb]; done) | norm_num [bomb]
  · rw [mass_eq, mass_eq]
    simp only [Fin.sum_univ_three, Fin.sum_univ_five]
    norm_num

example : RulesAbove.PairModel.PermRejected {⟨_, mk bomb, false, true⟩} ∧ ¬ RulesAbove.PairModel.BanRejected {⟨_, mk bomb, false, true⟩} := by
  refine permRejected_of_ban (fun M hM => ?_) ⟨_, rfl, bomb_facts⟩
  subst hM
  obtain ⟨G, v, l, lo, h, D, k, b, h1, h2, h3, h4, h5, h6, h7, h8⟩ := bomb_facts
  exact ⟨G, v, l, lo, h, D, k, b, h1, h2, h3, h4, h5, h6, h7, le_of_lt h8⟩

end Example

end Lex.BareAcrossModels

#print axioms Lex.BareAcrossModels.ban_prefers
#print axioms Lex.BareAcrossModels.permRejected_of_facts
#print axioms Lex.BareAcrossModels.permRejected_of_ban
#print axioms Lex.BareAcrossModels.bomb_facts
#print axioms Lex.BareAcrossModels.idle_of_superior
#print axioms Lex.BareAcrossModels.idle_law_by_law
#print axioms Lex.BareAcrossModels.rule_idle_of_each
