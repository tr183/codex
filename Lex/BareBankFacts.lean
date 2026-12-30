import Lex.BareFinanceCases
import Lex.SmallTable

namespace Lex.BareBankFacts

open Finset Contract Filter BareRiskCases BareFinanceCases

variable {W : World} {C : Contract W} {l l' : C.Law} {s : C.State} {b : W.Being}

theorem takes_risk_of_facts {safe risky : C.Action} {A S μ : ℝ} (hb : W.actor b) (hs : C.selfish s b)
    (gain : S + μ - A ≤ C.payoffIf l s b risky - C.payoffIf l s b safe) (h : A < S + μ) : C.act l s b ≠ safe :=
  act_ne_of_lt hb hs (a' := risky) (by linarith)

theorem holds_safe_of_facts {safe risky : C.Action} {A S μ : ℝ} (hb : W.actor b) (hs : C.selfish s b)
    (gain : C.payoffIf l s b risky - C.payoffIf l s b safe ≤ S + μ - A) (h : S + μ < A) : C.act l s b ≠ risky :=
  act_ne_of_lt hb hs (a' := safe) (by linarith)

theorem stake_case {θ Rh Rs k μ : ℝ} (hθ : θ < 1) (hμ : 0 ≤ μ) (hk : k < Finance.kStar θ Rh Rs) : Rs - θ * Rh < (1 - θ) * (1 - k) + μ := by
  have := (Finance.riskGain_pos_iff hθ).2 hk
  rw [Finance.riskGain_eq, Finance.putValue] at this
  linarith

theorem margin_case {θ Rh Rs k μ : ℝ} (hθ : θ < 1) (hk : Finance.kStar θ Rh Rs + μ / (1 - θ) < k) : (1 - θ) * (1 - k) + μ < Rs - θ * Rh := by
  have := (Finance.bad_deterred_iff hθ).2 hk
  rw [Finance.riskGain_eq, Finance.putValue] at this
  linarith

theorem incentive_case {safe risky : C.Action} {θ Rh Rs k μ : ℝ} (h : Finance.Incentive C l s b safe risky θ Rh Rs k μ) :
    C.payoffIf l s b risky - C.payoffIf l s b safe = (1 - θ) * (1 - k) + μ - (Rs - θ * Rh) := by
  rw [h.gain, Finance.riskGain_eq, Finance.putValue]; ring

theorem risk_refused_chance {k : W.Being} (hk : W.actor k) {safe risky : C.Action} {E : C.State → Prop}
    (safer : ∀ s, E s → C.selfish s k ∧ C.payoffIf l s k risky < C.payoffIf l s k safe) :
    chanceOf C (fun s => C.act l s k = risky) ≤ Contract.mass C - chanceOf C E := by
  classical
  have h1 : chanceOf C (fun s => C.act l s k = risky) ≤ chanceOf C (fun s => ¬ E s) :=
    chanceOf_le fun s ha he => act_ne_of_lt hk (safer s he).1 (safer s he).2 ha
  have h2 : chanceOf C E + chanceOf C (fun s => ¬ E s) = Contract.mass C := by
    unfold chanceOf Contract.mass
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by by_cases h : E s <;> simp [h]
  linarith

theorem runs_of_facts {come wait : C.Action} {u : ℝ → ℝ} (hu : StrictMono u) {N c n : ℝ} (hb : W.actor b) (hs : C.selfish s b) (hN : 0 < N) (hc : 0 < c) (hn : 0 ≤ n)
    (short : N ≤ n * c) (left : C.payoffIf l s b wait ≤ u (max 0 (N - n * c))) (paid : u (min c (N / (n + 1))) ≤ C.payoffIf l s b come) : C.act l s b ≠ wait := by
  refine act_ne_of_lt hb hs (a' := come) (left.trans_lt (lt_of_lt_of_le (hu ?_) paid))
  rw [max_eq_left (by linarith)]
  exact lt_min hc (div_pos hN (by linarith))

theorem waits_of_facts {withdraw wait : C.Action} {u : ℝ → ℝ} (hu : StrictMono u) {L c w : ℝ} (hb : W.actor b) (hs : C.selfish s b) (hw : 0 < w) (more : c * w < L)
    (early : C.payoffIf l s b withdraw ≤ u c) (late : u (L / w) ≤ C.payoffIf l s b wait) : C.act l s b ≠ withdraw :=
  act_ne_of_lt hb hs (a' := wait) (early.trans_lt (lt_of_lt_of_le (hu ((lt_div_iff₀ hw).2 more)) late))

theorem waits_guaranteed_of_facts {withdraw wait : C.Action} {u : ℝ → ℝ} (hu : StrictMono u) {c₁ c₂ : ℝ} (hb : W.actor b) (hs : C.selfish s b) (promised : c₁ < c₂)
    (early : C.payoffIf l s b withdraw ≤ u c₁) (late : u c₂ ≤ C.payoffIf l s b wait) : C.act l s b ≠ withdraw :=
  act_ne_of_lt hb hs (a' := wait) (early.trans_lt (lt_of_lt_of_le (hu promised) late))

theorem authority_superior {o : W.Being} (hact : W.actor o) {r : C.State → W.Being → ℝ} {c D H : W.Being → ℝ} (unbound : ∀ s b, C.welfare l s b = r s b - D b)
    (bound : ∀ s b, C.bad s o ∧ C.welfare l' s b = r s b - H b ∨ ¬ C.bad s o ∧ C.welfare l' s b = r s b - c b) (hc : ∀ b, c b ≤ D b) (hH : ∀ b, H b ≤ D b)
    (hlt : ∃ b, c b < D b ∨ H b < D b) : C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  have hS : C.Superior l' l := by
    refine superior_of_paretoBetter ⟨fun s b => ?_, ?_⟩
    · rcases bound s b with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [unbound, e] <;> linarith [hc b, hH b]
    · obtain ⟨b, h | h⟩ := hlt
      · obtain ⟨s, hs⟩ := exists_good (C := C) hact
        exact ⟨s, b, by rw [unbound, ((bound s b).resolve_left fun h => hs h.1).2]; linarith⟩
      · obtain ⟨s, hs⟩ := exists_bad (C := C) hact
        exact ⟨s, b, by rw [unbound, ((bound s b).resolve_right fun h => h.1 hs).2]; linarith⟩
  exact ⟨hS, fun hf hj => hj.2 l' hf hS⟩

theorem pay_eq (s : Fin 3) (b : Fin 5) (a : Bool) :
    bankLaws.payoffIf false s b a = capitalTab false s b - if a = bankerAct false s b then 0 else 1 := rfl

theorem follows (s : Fin 3) (b : Fin 5) : bankLaws.selfish s b := trivial

theorem actor_all (b : Fin 5) (h : b.val < 2) : Checks.TwoOffices.world.actor b := by
  revert h; fin_cases b <;> decide

example (s : Fin 3) : bankLaws.act false s (1 : Fin 5) ≠ false :=
  takes_risk_of_facts (risky := true) (A := 2) (S := 3) (μ := 0) (actor_all 1 (by decide)) (follows s 1)
    (by rw [pay_eq, pay_eq]; simp [bankerAct]; norm_num) (by norm_num)

example (s : Fin 3) : bankLaws.act false s (0 : Fin 5) ≠ true :=
  holds_safe_of_facts (safe := false) (A := 2) (S := 1) (μ := 0) (actor_all 0 (by decide)) (follows s 0)
    (by rw [pay_eq, pay_eq]; simp [bankerAct]; norm_num) (by norm_num)

example : (1 : ℝ) - 1 / 2 * (8 / 5) < (1 - 1 / 2) * (1 - 1 / 10) + 0 := stake_case (by norm_num) le_rfl (by norm_num [Finance.kStar])

example : (1 - 1 / 2 : ℝ) * (1 - 4 / 5) + 1 / 20 < 1 - 1 / 2 * (8 / 5) := margin_case (by norm_num) (by norm_num [Finance.kStar])

example (s : Fin 3) : bankLaws.act false s (0 : Fin 5) ≠ true :=
  runs_of_facts (come := false) (u := fun y => 13 + y) (fun _ _ h => by dsimp only; linarith) (N := 3) (c := 2) (n := 2) (actor_all 0 (by decide)) (follows s 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [pay_eq]; simp [bankerAct, capitalTab]; norm_num)
    (by rw [pay_eq]; simp [bankerAct, capitalTab]; norm_num)

example (s : Fin 3) : bankLaws.act false s (0 : Fin 5) ≠ true :=
  waits_of_facts (wait := false) (u := fun y => 12 + y) (fun _ _ h => by dsimp only; linarith) (L := 4) (c := 1) (w := 2) (actor_all 0 (by decide)) (follows s 0)
    (by norm_num) (by norm_num) (by rw [pay_eq]; simp [bankerAct, capitalTab]; norm_num) (by rw [pay_eq]; simp [bankerAct, capitalTab]; norm_num)

example (s : Fin 3) : bankLaws.act false s (0 : Fin 5) ≠ true :=
  waits_guaranteed_of_facts (wait := false) (u := fun y => 12 + y) (fun _ _ h => by dsimp only; linarith) (c₁ := 1) (c₂ := 2) (actor_all 0 (by decide)) (follows s 0)
    (by norm_num) (by rw [pay_eq]; simp [bankerAct, capitalTab]; norm_num) (by rw [pay_eq]; simp [bankerAct, capitalTab]; norm_num)

open SmallTable in

example : (mk moneyTab).Superior true false := by
  refine (authority_superior (C := mk moneyTab) (l := false) (l' := true) (o := (0 : Fin 5)) (actor_all 0 (by decide)) (r := fun _ _ => 20) (c := fun _ => 1)
    (D := fun b : Fin 5 => if b.val < 3 then 4 else 6) (H := fun b : Fin 5 => if b.val < 3 then 4 else 6) (fun s b => ?_) (fun s b => ?_) (fun b => ?_) (fun _ => le_rfl)
    ⟨(0 : Fin 5), Or.inl ?_⟩).1
  · show moneyTab false s b = _
    simp [moneyTab]
  · have hbad : (mk moneyTab).bad s (0 : Fin 5) ↔ s = (0 : Fin 3) := by
      have h0 : ∀ s : Fin 3, GroupLift.Example.badE s 0 ↔ s = 0 := fun s => by fin_cases s <;> decide
      exact h0 s
    rw [hbad]
    show s = (0 : Fin 3) ∧ moneyTab true s b = _ ∨ ¬ s = (0 : Fin 3) ∧ moneyTab true s b = _
    by_cases h : s = 0 <;> simp [moneyTab, h]
  · show (1 : ℝ) ≤ if b.val < 3 then 4 else 6
    split_ifs <;> norm_num
  · norm_num

#print axioms takes_risk_of_facts
#print axioms holds_safe_of_facts
#print axioms stake_case
#print axioms margin_case
#print axioms incentive_case
#print axioms risk_refused_chance
#print axioms runs_of_facts
#print axioms waits_of_facts
#print axioms waits_guaranteed_of_facts
#print axioms authority_superior

end Lex.BareBankFacts
