import Lex.BareEnds
import Lex.TradeII
import Lex.SmallTable

namespace Lex.BareUnionFacts

open Finset Contract Filter BareAnyTwo BareEnds

variable {W : World} {C : Contract W} {lS lU : C.Law}

theorem union_by_amounts {σ z : C.State → W.Being → ℝ} (h : ∀ s b, C.welfare lU s b = C.welfare lS s b + σ s b - z s b)
    (levels : ∀ b s s', z s b < σ s b → σ s' b < z s' b →
      C.welfare lS s b ≤ C.welfare lS s' b + σ s' b - z s' b ∧ C.welfare lS s b + σ s b - z s b ≤ C.welfare lS s' b)
    (mean : ∀ b, ∑ s ∈ C.states, C.prob s * z s b ≤ ∑ s ∈ C.states, C.prob s * σ s b)
    (some : ∃ b, ∑ s ∈ C.states, C.prob s * z s b < ∑ s ∈ C.states, C.prob s * σ s b) :
    C.Superior lU lS ∧ (lU ∈ C.feasible → ¬ C.Justified lS) := by
  have hu : ∀ b, ∑ s ∈ C.states, C.prob s * C.welfare lU s b =
      ∑ s ∈ C.states, C.prob s * C.welfare lS s b + ∑ s ∈ C.states, C.prob s * σ s b - ∑ s ∈ C.states, C.prob s * z s b := fun b => by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun s _ => by rw [h]; ring
  have hS : C.Superior lU lS := (each_borne_superiorP (C := C) (u := C.welfare lU) (v := C.welfare lS)
    (fun b s s' h1 h2 => by rw [h] at h1 h2 ⊢; rw [h]; exact levels b s s' (by linarith) (by linarith))
    (fun b => by rw [hu]; linarith [mean b])).2 (some.imp fun b hb => by rw [hu]; linarith)
  exact ⟨hS, fun hf hj => hj.2 lU hf hS⟩

theorem union_case {G : Finset W.Being} {net : C.State → ℝ} (h : TradeII.Union C G lS lU net) (hG : G.Nonempty) (hn : ∀ s, 0 ≤ net s) (hp : ∃ s, 0 < net s) :
    C.Superior lU lS ∧ (lU ∈ C.feasible → ¬ C.Justified lS) := by
  classical
  refine union_by_amounts (σ := fun s b => if b ∈ G then net s else 0) (z := fun _ _ => 0) (fun s b => ?_) (fun b s s' _ h2 => ?_) (fun b => ?_) ?_
  · by_cases hb : b ∈ G
    · rw [h.members s b hb, ite_eq_left hb]; ring
    · rw [h.outside s b hb, ite_eq_right hb]; ring
  · split_ifs at h2 with hb
    · exact absurd h2 (not_lt.2 (hn s'))
    · exact absurd h2 (lt_irrefl _)
  · refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (C.prob_pos s).le
    split_ifs; exacts [hn s, le_rfl]
  · obtain ⟨b, hb⟩ := hG
    obtain ⟨s₀, hs⟩ := hp
    refine ⟨b, Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left ?_ (C.prob_pos s).le) ⟨s₀, C.mem_states s₀, mul_lt_mul_of_pos_left ?_ (C.prob_pos s₀)⟩⟩
    · rw [ite_eq_left hb]; exact hn s
    · rw [ite_eq_left hb]; exact hs

open SmallTable

noncomputable def coinTab (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ :=
  (if s = 0 then 16 else 10) + if l = true ∧ b.val < 2 then 2 - (if s = 0 then 4 else 0) else 0

example : (mk coinTab).Superior true false := by
  refine (union_by_amounts (C := mk coinTab) (lS := false) (lU := true) (σ := fun _ (b : Fin 5) => if b.val < 2 then 2 else 0)
    (z := fun (s : Fin 3) (b : Fin 5) => if b.val < 2 then (if s = 0 then 4 else 0) else 0) (fun s b => ?_) (fun b s s' h1 h2 => ?_) (fun b => ?_) ⟨(0 : Fin 5), ?_⟩).1
  · show coinTab true s b = coinTab false s b + _ - _
    by_cases h : b.val < 2 <;> by_cases h' : s = (0 : Fin 3) <;> simp [coinTab, h, h'] <;> norm_num
  · revert h1 h2
    show _ → _ → coinTab false s b ≤ coinTab false s' b + _ - _ ∧ coinTab false s b + _ - _ ≤ coinTab false s' b
    by_cases h : b.val < 2 <;> by_cases h3 : s = (0 : Fin 3) <;> by_cases h4 : s' = (0 : Fin 3) <;> simp [coinTab, h, h3, h4] <;> norm_num
  · show ∑ s : Fin 3, (1 : ℝ) * (if b.val < 2 then (if s = 0 then 4 else 0) else 0) ≤ ∑ _s : Fin 3, (1 : ℝ) * (if b.val < 2 then 2 else 0)
    by_cases h : b.val < 2 <;> simp [h]; norm_num
  · show ∑ s : Fin 3, (1 : ℝ) * (if (0 : Fin 5).val < 2 then (if s = 0 then 4 else 0) else 0) < ∑ _s : Fin 3, (1 : ℝ) * (if (0 : Fin 5).val < 2 then 2 else 0)
    simp; norm_num

#print axioms union_by_amounts
#print axioms union_case

end Lex.BareUnionFacts
