import Lex.BareStops
import Lex.BareMinority
import Lex.BareBodies
import Lex.DueProcess

namespace Lex.BareStops

open Finset Contract Filter Classical BareAnyTwo

variable {W : World} {C : Contract W} {l l' : C.Law}

variable {E : Type} [DecidableEq E] [Fintype E]

theorem sum_pG_eq (T : DueProcess.Trial C E) : ∑ e, T.pG e = C.pBad T.accused := by
  unfold DueProcess.Trial.pG Contract.pBad
  rw [Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_eq_single (T.ev s) (fun e _ hne => by simp [Ne.symm hne]) fun hn => absurd (Finset.mem_univ _) hn]
  simp

theorem sum_pI_eq (T : DueProcess.Trial C E) : ∑ e, T.pI e = Contract.mass C - C.pBad T.accused := by
  unfold DueProcess.Trial.pI Contract.pBad Contract.mass
  rw [Finset.sum_comm, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_eq_single (T.ev s) (fun e _ hne => by simp [Ne.symm hne]) fun hn => absurd (Finset.mem_univ _) hn]
  by_cases h : C.bad s T.accused <;> simp [h]

theorem prior_of_count (T : DueProcess.Trial C E) {S : Finset W.Being} {k : ℕ} (hk : ∀ s, (S.filter (C.bad s ·)).card ≤ k)
    (hn : 2 * k < S.card) (hav : C.pBad T.accused * S.card ≤ ∑ b ∈ S, C.pBad b) : ∑ e, T.pG e < ∑ e, T.pI e := by
  rw [sum_pG_eq, sum_pI_eq]
  have hm : 0 < Contract.mass C := by
    obtain ⟨s, -⟩ := (C.bad_possible T.accused T.accused_actor).1
    exact Finset.sum_pos (fun s _ => C.prob_pos s) ⟨s, C.mem_states s⟩
  have h1 : ∑ b ∈ S, C.pBad b ≤ k * Contract.mass C := BareMinority.deed_sum_le (C := C) (fun s b => C.bad s b) S k hk
  have h2 : (2 * k : ℝ) < S.card := by exact_mod_cast hn
  have h3 : (0 : ℝ) < S.card := lt_of_le_of_lt (by positivity) h2
  have h4 : 2 * C.pBad T.accused * S.card < S.card * Contract.mass C := by
    nlinarith [mul_lt_mul_of_pos_right h2 hm]
  have h5 : 2 * C.pBad T.accused < Contract.mass C := lt_of_mul_lt_mul_right (by linarith [mul_comm (S.card : ℝ) (Contract.mass C)]) h3.le
  linarith

theorem needs_evidence_of_count (T : DueProcess.Trial C E) (hS : T.Severe) (h₂ : 0 < T.cost₂ id) (hc : T.cost₂ id ≤ T.cost₁ id)
    {S : Finset W.Being} {k : ℕ} (hk : ∀ s, (S.filter (C.bad s ·)).card ≤ k) (hn : 2 * k < S.card)
    (hav : C.pBad T.accused * S.card ≤ ∑ b ∈ S, C.pBad b) {r : Finset E} (hj : C.Justified (T.law r)) {e : E} (he : e ∈ r)
    (hposs : 0 < T.pG e + T.pI e) : T.pI e * ∑ e', T.pG e' < T.pG e * ∑ e', T.pI e' := by
  have hp := prior_of_count T hk hn hav
  have hG : 0 ≤ ∑ e', T.pG e' := Finset.sum_nonneg fun e' _ => T.pG_nonneg e'
  exact T.needs_evidence hS h₂ (by nlinarith) hj he hposs

theorem acquits_of_count [Subsingleton E] (T : DueProcess.Trial C E) (hS : T.Severe) (h₂ : 0 < T.cost₂ id)
    (hc : T.cost₂ id ≤ T.cost₁ id) {S : Finset W.Being} {k : ℕ} (hk : ∀ s, (S.filter (C.bad s ·)).card ≤ k) (hn : 2 * k < S.card)
    (hav : C.pBad T.accused * S.card ≤ ∑ b ∈ S, C.pBad b) {r : Finset E} (hj : C.Justified (T.law r)) : r = ∅ := by
  have hp := prior_of_count T hk hn hav
  have hG : 0 ≤ ∑ e', T.pG e' := Finset.sum_nonneg fun e' _ => T.pG_nonneg e'
  exact T.acquits_without_evidence hS h₂ (by nlinarith) hj

theorem split_weight (a b : W.Being) : Checks.mass C (fun s => ¬ (C.bad s a ↔ C.bad s b)) =
    C.pBad a + C.pBad b - 2 * BareBodies.both C a b := by
  unfold Checks.mass Contract.pBad BareBodies.both
  simp only [Finset.sum_filter]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases ha : C.bad s a <;> by_cases hb : C.bad s b <;> simp [ha, hb] <;> ring

theorem joint_cap_superior {a b : W.Being} {V Q : Finset W.Being} {h : W.Being → ℝ} {m : C.State → W.Being → ℝ}
    (hS : Stops C l l' (fun s => C.bad s a ∧ C.bad s b) V Q h m)
    (hlt : cost C Q m < BareBodies.both C a b * BareChecks.harmAt C h V) : C.Superior l' l := by
  have e : BareBodies.both C a b = Checks.mass C fun s => C.bad s a ∧ C.bad s b := by
    unfold BareBodies.both Checks.mass
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun s _ => by split_ifs <;> simp
  exact stops_superior hS (e ▸ hlt)

end Lex.BareStops
