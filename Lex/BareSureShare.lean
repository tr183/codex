import Lex.BareEnds
import Lex.International
import Lex.SmallTable

namespace Lex.BareSureShare

open Finset Contract Filter BareAnyTwo BareEnds

variable {W : World} {C : Contract W} {l l' : C.Law}

theorem share_superior {r x c : C.State → W.Being → ℝ} (first : ∀ s b, C.welfare l s b = r s b - x s b) (second : ∀ s b, C.welfare l' s b = r s b - c s b)
    (hx : ∀ s b, 0 ≤ x s b)
    (each : ∀ b, (∀ s, c s b ≤ 0) ∨ (∀ s, 0 ≤ c s b) ∧ (∀ s s', 0 < x s b → c s' b ≤ x s b) ∧ ∀ s s', 0 < x s b → x s' b = 0 → r s b ≤ r s' b)
    (fair : ∀ b, ∑ s ∈ C.states, C.prob s * c s b ≤ ∑ s ∈ C.states, C.prob s * x s b) :
    C.Prefers l' l ∧ ((∃ b, ∑ s ∈ C.states, C.prob s * c s b < ∑ s ∈ C.states, C.prob s * x s b) →
      C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l)) := by
  have hv : ∀ b, ∑ s ∈ C.states, C.prob s * C.welfare l s b = ∑ s ∈ C.states, C.prob s * r s b - ∑ s ∈ C.states, C.prob s * x s b := fun b => by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun s _ => by rw [first]; ring
  have hu : ∀ b, ∑ s ∈ C.states, C.prob s * C.welfare l' s b = ∑ s ∈ C.states, C.prob s * r s b - ∑ s ∈ C.states, C.prob s * c s b := fun b => by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun s _ => by rw [second]; ring
  have H := each_borne_superiorP (C := C) (u := C.welfare l') (v := C.welfare l) (fun b s s' h1 h2 => by
    rw [first, second] at h1 h2
    rw [first, second, first, second]
    rcases each b with h | ⟨h0, h3, h4⟩
    · exact absurd h2 (not_lt.2 (by linarith [h s', hx s' b]))
    · have hs : 0 < x s b := by linarith [h0 s]
      have hs' : x s' b = 0 := by
        rcases (hx s' b).lt_or_eq with h | h
        · exact absurd h2 (not_lt.2 (by linarith [h3 s' s' h]))
        · exact h.symm
      exact ⟨by linarith [h4 s s' hs hs', h3 s s' hs], by linarith [h4 s s' hs hs', h0 s]⟩)
    (fun b => by rw [hv, hu]; linarith [fair b])
  refine ⟨H.1, fun ⟨b, hb⟩ => ?_⟩
  have hS : C.Superior l' l := H.2 ⟨b, by rw [hv, hu]; linarith⟩
  exact ⟨hS, fun hf hj => hj.2 l' hf hS⟩

theorem sureLoss_case {w V c : W.Being → ℝ} (h : International.SureLoss C l l' w V c) :
    C.Prefers l' l ∧ ((∃ b, ∑ s ∈ C.states, C.prob s * C.welfare l s b < ∑ s ∈ C.states, C.prob s * (w b - c b)) →
      C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l)) := by
  have hsum : ∀ b, ∑ s ∈ C.states, C.prob s * (w b - C.welfare l s b) - ∑ s ∈ C.states, C.prob s * c b =
      ∑ s ∈ C.states, C.prob s * (w b - c b) - ∑ s ∈ C.states, C.prob s * C.welfare l s b := fun b => by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun s _ => by ring
  have H := share_superior (C := C) (l := l) (l' := l') (r := fun _ b => w b) (x := fun s b => w b - C.welfare l s b) (c := fun _ b => c b)
    (fun s b => by ring) h.paid (fun s b => by rcases h.drafted s b with e | e <;> rw [e] <;> linarith [h.V_nonneg b])
    (fun b => (le_total (c b) 0).imp (fun hc _ => hc) fun hc => ⟨fun _ => hc, fun s _ hs => by
      rcases h.drafted s b with e | e
      · rw [e, sub_self] at hs; exact absurd hs (lt_irrefl _)
      · rw [e]; linarith [h.cost_le b], fun _ _ _ _ => le_rfl⟩)
    (fun b => by linarith [hsum b, h.fair b])
  exact ⟨H.1, fun ⟨b, hb⟩ => H.2 ⟨b, by linarith [hsum b]⟩⟩

theorem security_case {w V c : W.Being → ℝ} (h : International.Security C l l' w V c) :
    C.Prefers l' l ∧ ((∃ b, ∑ s ∈ C.states, C.prob s * C.welfare l s b < ∑ s ∈ C.states, C.prob s * (w b - c b)) →
      C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l)) := sureLoss_case h.toSureLoss

open SmallTable

noncomputable def warTab (l : Bool) (s : Fin 3) (_ : Fin 5) : ℝ := (if s = 0 then 10 else 20) - if l then (if s = 0 then 3 else 2) else (if s = 0 then 9 else 0)

example : ¬ (mk warTab).Justified false := by
  refine ((share_superior (C := mk warTab) (l := false) (l' := true) (r := fun s _ => if s = (0 : Fin 3) then 10 else 20)
    (x := fun s _ => if s = (0 : Fin 3) then 9 else 0) (c := fun s _ => if s = (0 : Fin 3) then 3 else 2) (fun s b => ?_) (fun s b => ?_) (fun s b => ?_)
    (fun b => Or.inr ⟨fun s => ?_, fun s s' h => ?_, fun s s' h h' => ?_⟩) (fun b => ?_)).2 ⟨(0 : Fin 5), ?_⟩).2 trivial
  · show warTab false s b = _
    simp [warTab]
  · show warTab true s b = _
    simp [warTab]
  · dsimp only; split_ifs <;> norm_num
  · dsimp only; split_ifs <;> norm_num
  · revert h; dsimp only
    fin_cases s <;> fin_cases s' <;> norm_num
  · revert h h'; dsimp only
    fin_cases s <;> fin_cases s' <;> norm_num
  · show ∑ s : Fin 3, (1 : ℝ) * (if s = (0 : Fin 3) then 3 else 2) ≤ ∑ s : Fin 3, (1 : ℝ) * (if s = (0 : Fin 3) then 9 else 0)
    simp [Fin.sum_univ_three]; norm_num
  · show ∑ s : Fin 3, (1 : ℝ) * (if s = (0 : Fin 3) then 3 else 2) < ∑ s : Fin 3, (1 : ℝ) * (if s = (0 : Fin 3) then 9 else 0)
    simp [Fin.sum_univ_three]; norm_num

noncomputable def shieldTab (l : Bool) (s : Fin 3) (_ : Fin 5) : ℝ :=
  (if s = 2 then 18 else 15) - if l then (if s = 1 then 6 else 1) else (if s = 0 then 12 else if s = 1 then 8 else 0)

example : (mk shieldTab).Superior true false := by
  refine ((share_superior (C := mk shieldTab) (l := false) (l' := true) (r := fun s _ => if s = (2 : Fin 3) then 18 else 15)
    (x := fun s _ => if s = (0 : Fin 3) then 12 else if s = (1 : Fin 3) then 8 else 0) (c := fun s _ => if s = (1 : Fin 3) then 6 else 1) (fun s b => ?_) (fun s b => ?_)
    (fun s b => ?_) (fun b => Or.inr ⟨fun s => ?_, fun s s' h => ?_, fun s s' h h' => ?_⟩) (fun b => ?_)).2 ⟨(0 : Fin 5), ?_⟩).1
  · show shieldTab false s b = _
    simp [shieldTab]
  · show shieldTab true s b = _
    simp [shieldTab]
  · dsimp only; split_ifs <;> norm_num
  · dsimp only; split_ifs <;> norm_num
  · revert h; dsimp only; split_ifs <;> norm_num
  · revert h h'; dsimp only
    fin_cases s <;> fin_cases s' <;> norm_num
  · show ∑ s : Fin 3, (1 : ℝ) * (if s = (1 : Fin 3) then 6 else 1) ≤ ∑ s : Fin 3, (1 : ℝ) * (if s = (0 : Fin 3) then 12 else if s = (1 : Fin 3) then 8 else 0)
    simp [Fin.sum_univ_three]; norm_num
  · show ∑ s : Fin 3, (1 : ℝ) * (if s = (1 : Fin 3) then 6 else 1) < ∑ s : Fin 3, (1 : ℝ) * (if s = (0 : Fin 3) then 12 else if s = (1 : Fin 3) then 8 else 0)
    simp [Fin.sum_univ_three]; norm_num

#print axioms share_superior
#print axioms sureLoss_case
#print axioms security_case

end Lex.BareSureShare
