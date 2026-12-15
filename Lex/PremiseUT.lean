import Lex.RulesAbove
import Lex.AdmissionPremises
import Lex.EvidenceBreakpoint

open Finset Filter Set

namespace Lex.PremiseUT

open Contract RulesAbove RulesAbove.PairModel

def Unreliable (M : PairModel) : Prop :=
  (∃ T : RankedRules.Torture M.C M.lP M.lB, T.Unreliable) ∨ M.InRegion ∨
    ∃ lo hi : ℝ, Banded M.C M.lP M.lB lo hi ∧ lo < hi ∧ ∀ᶠ T in atTop, netGain M.C M.lP M.lB T < 0

def UT (S : Set PairModel) : Prop := ∀ M ∈ S, Unreliable M

theorem Unreliable.superior {M : PairModel} (h : Unreliable M) : M.C.Superior M.lB M.lP := by
  rcases h with ⟨T, hU⟩ | hr | ⟨lo, hi, hB, hlh, hnet⟩
  · exact (T.ban_verdict hU).superior
  · exact hr.superior
  · exact (RankedRules.torture_ban_of_deep hB hlh hnet).superior

theorem Unreliable.verdict {M : PairModel} (h : Unreliable M) : RankedRules.Verdict M.C M.lB M.lP :=
  RankedRules.verdict_of_superior h.superior

theorem ban_derived {S : Set PairModel} (hne : S.Nonempty) (hUT : UT S) :
    PermRejected S ∧ ¬ BanRejected S ∧ (∀ M ∈ S, M.C.Superior M.lB M.lP) ∧
      ∀ M ∈ S, RankedRules.Verdict M.C M.lB M.lP := by
  have hr := permRejected_of_superior hne fun M hM => (hUT M hM).superior
  exact ⟨hr, ban_only hr, fun M hM => (hUT M hM).superior, fun M hM => (hUT M hM).verdict⟩

theorem every_chooser {S : Set PairModel} (hUT : UT S) {M : PairModel} (hM : M ∈ S) {φ : ℝ → ℝ}
    (hφ : Chooser φ) : ∀ᶠ T in atTop, M.C.value T φ M.lP ≤ M.C.value T φ M.lB :=
  (hUT M hM).superior.1.apply φ hφ

theorem rule_idle_of_UT {W : World} {C : Contract W} {permits : C.Law → Prop}
    (h : ∀ l ∈ C.feasible, permits l →
      ∃ l' ∈ C.feasible, ¬ permits l' ∧ Unreliable ⟨W, C, l, l'⟩) {l : C.Law} :
    C.JustifiedWithin (TortureRule C permits) l ↔ C.Justified l ∧ ¬ permits l :=
  RankedRules.rule_idle fun l hl hS => by
    obtain ⟨l', hl', hn, hU⟩ := h l hl (not_not.1 hS)
    exact ⟨l', hl', hn, hU.verdict⟩

theorem not_unreliable_of_superior {M : PairModel} (h : M.C.Superior M.lP M.lB) : ¬ Unreliable M :=
  fun hu => Contract.superior_asymm hu.superior h

theorem bomb_excluded (kd : Fin 3 → Kind) (hna : ∀ b, kd b ≠ .animal) :
    ∃ M : PairModel, M.C.Superior M.lP M.lB ∧ ¬ Unreliable M ∧ ∀ S, UT S → M ∉ S := by
  obtain ⟨M, hsup, -⟩ := bomb_blocks kd hna
  exact ⟨M, hsup, not_unreliable_of_superior hsup, fun S hUT hM => not_unreliable_of_superior hsup (hUT M hM)⟩

theorem ut_consistent (kd : Fin 3 → Kind) (hna : ∀ b, kd b ≠ .animal) :
    ∃ M : PairModel, Unreliable M ∧ UT {M} ∧ PermRejected {M} := by
  obtain ⟨C, lT, lB, T, -, hU, -⟩ := RankedRules.Models.unreliable_model (kd := kd) (hna := hna)
  let M : PairModel := ⟨_, C, lT, lB⟩
  have hM : Unreliable M := Or.inl ⟨T, hU⟩
  have hS : UT {M} := fun M' hM' => by rw [Set.mem_singleton_iff] at hM'; exact hM' ▸ hM
  exact ⟨M, hM, hS, (ban_derived (Set.singleton_nonempty M) hS).1⟩

theorem deepSplit_not_unreliable {M : PairModel} (h : M.DeepSplit) : ¬ Unreliable M := by
  obtain ⟨-, -, -, -, -, hnet⟩ := h
  exact fun hu => not_prefers_of_net hnet hu.superior.1

theorem no_deepSplit {S : Set PairModel} (hUT : UT S) : ∀ M ∈ S, ¬ M.DeepSplit :=
  fun M hM hd => deepSplit_not_unreliable hd (hUT M hM)

theorem residue_of_UT {S : Set PairModel} (hne : S.Nonempty) (h : ∀ M ∈ S, M.InRegion ∨ M.DeepSplit)
    (hUT : UT S) : (∀ M ∈ S, M.InRegion) ∧ PermRejected S := by
  have hall : ∀ M ∈ S, M.InRegion := fun M hM => (h M hM).resolve_right (no_deepSplit hUT M hM)
  exact ⟨hall, ((torture_residue hne h).2.2.2).2 hall⟩

theorem justified_pair_fails {W : World} {C : Contract W} {lP lB : C.Law} (hB : lB ∈ C.feasible)
    (hsup : C.Superior lB lP) : {l | C.Justified l} ≠ {lP, lB} := by
  intro hJ
  have : lP ∈ {l | C.Justified l} := by rw [hJ]; exact Set.mem_insert _ _
  exact (RankedRules.verdict_of_superior hsup).not_justified hB this

theorem perm_not_in_cascade {M : PairModel} (hu : Unreliable M) (hB : M.lB ∈ M.C.feasible)
    (I : Institutions M.C) (t : ℝ) : M.lP ∉ M.C.Cascade I t ∧ {l | M.C.Justified l} ≠ {M.lP, M.lB} :=
  ⟨fun h => hu.verdict.not_justified hB (cascade_justified h), justified_pair_fails hB hu.superior⟩

section Range

open Admission AdmissionPremises

alias permit_id := EvidenceBreakpoint.permit_id

alias ban_id := EvidenceBreakpoint.ban_id

alias cautious_strict := EvidenceBreakpoint.cautious_strict

alias weak_of_le_two := EvidenceBreakpoint.weak_of_le_two

theorem ban_beats_iff {A : Set ℝ} (hne : A.Nonempty) : Admission.Beats A ban permit ↔ A ⊆ Iic 2 :=
  EvidenceBreakpoint.ban_beats_iff hne

theorem ban_beats_policy_range : Admission.Beats (Set.Icc (-1/2) (3/2)) ban permit :=
  (ban_beats_iff (A := Set.Icc (-1/2) (3/2)) ⟨0, by norm_num, by norm_num⟩).2 fun θ hθ =>
    show θ ≤ 2 by linarith [hθ.2]

theorem split_needs_reliable_state {A : Set ℝ} {θ : ℝ} (hθ : θ ∈ A) (h2 : 2 < θ) : ¬ Admission.Beats A ban permit :=
  fun hb => absurd ((ban_beats_iff ⟨θ, hθ⟩).1 hb hθ) (not_le.2 h2)

end Range

section Verification

variable {W : World} {C : Contract W}

structure Verification (C : Contract W) (lT lV : C.Law) where
  info : C.Law → C.State → ℝ
  base : C.State → W.Being → ℝ
  avert : C.State → W.Being → ℝ → ℝ
  avert_mono : ∀ s b, Monotone (avert s b)
  pain : C.State → W.Being → ℝ
  cost : C.State → W.Being → ℝ
  cost_le : ∀ s b, cost s b ≤ pain s b
  cost_lt : ∃ s b, cost s b < pain s b
  reveals : ∀ s, info lT s ≤ info lV s
  welfare_T : ∀ s b, C.welfare lT s b = base s b + avert s b (info lT s) - pain s b
  welfare_V : ∀ s b, C.welfare lV s b = base s b + avert s b (info lV s) - cost s b

theorem Verification.verdict {lT lV : C.Law} (M : Verification C lT lV) : RankedRules.Verdict C lV lT := by
  refine RankedRules.verdict_of_pareto (fun s b => ?_) ?_
  · rw [M.welfare_T, M.welfare_V]
    linarith [M.avert_mono s b (M.reveals s), M.cost_le s b]
  · obtain ⟨s, b, h⟩ := M.cost_lt
    refine ⟨s, b, ?_⟩
    rw [M.welfare_T, M.welfare_V]
    linarith [M.avert_mono s b (M.reveals s)]

def Verification.ofUnreliable {lT lB : C.Law} (M : RankedRules.Torture C lT lB) (hU : M.Unreliable) :
    Verification C lT lB where
  info := M.info
  base := M.base
  avert := M.avert
  avert_mono := M.avert_mono
  pain := M.pain
  cost := fun _ _ => 0
  cost_le := M.pain_nonneg
  cost_lt := M.pain_some
  reveals := hU
  welfare_T := M.welfare_T
  welfare_V := fun s b => by rw [M.welfare_B]; ring

end Verification

theorem ban_derived_with_verification {S : Set PairModel} (hne : S.Nonempty)
    (h : ∀ M ∈ S, Unreliable M ∨ Nonempty (Verification M.C M.lP M.lB)) : PermRejected S ∧ ¬ BanRejected S := by
  have hsup : ∀ M ∈ S, M.C.Superior M.lB M.lP := fun M hM => by
    rcases h M hM with hu | hV
    · exact hu.superior
    · obtain ⟨V⟩ := hV
      exact V.verdict.superior
  have hr := permRejected_of_superior hne hsup
  exact ⟨hr, ban_only hr⟩

theorem search_recovers {α : Type*} [DecidableEq α] (cands : Finset α) (knows : α → Prop) [DecidablePred knows]
    {k : α} (hk : k ∈ cands) (hknows : knows k) (huniq : ∀ a ∈ cands, knows a → a = k) :
    cands.filter knows = {k} := by
  ext a
  simp only [Finset.mem_filter, Finset.mem_singleton]
  exact ⟨fun ⟨ha, hka⟩ => huniq a ha hka, fun h => h ▸ ⟨hk, hknows⟩⟩

theorem no_verification_in_bomb (kd : Fin 3 → Kind) (hna : ∀ b, kd b ≠ .animal) :
    ∃ M : PairModel, M.C.Superior M.lP M.lB ∧ IsEmpty (Verification M.C M.lP M.lB) := by
  obtain ⟨M, hsup, -⟩ := bomb_excluded kd hna
  exact ⟨M, hsup, ⟨fun V => Contract.superior_asymm V.verdict.superior hsup⟩⟩

end Lex.PremiseUT
