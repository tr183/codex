import Lex.BareTwoBounds
import Lex.BareHarm

namespace Lex.BareBothStand

open Finset Contract Filter Classical BareExposure BareTwoBounds

variable {W : World} {C : Contract W} {l l' : C.Law} {X X' : C.State → W.Being → Prop} {g w g' w' k : ℝ}

theorem both_stand (hl : ∀ s b, (if X s b then w else g) ≤ C.welfare l s b) (hl' : ∀ s b, C.welfare l' s b ≤ if X' s b then w' else g')
    (hS : Nonempty C.State) (h : ∃ᶠ T in atTop, g' - mean C X' T * (g' - w') < g - mean C X T * (g - w))
    (hk : ∀ s b, k ≤ C.welfare l' s b) (hlow : ∃ s b, C.welfare l s b < k)
    (hf : l ∈ C.feasible) (hf' : l' ∈ C.feasible) (only : ∀ m ∈ C.feasible, m = l ∨ m = l') : C.Justified l ∧ C.Justified l' := by
  have h1 : ¬ C.Superior l' l := blocked_by_less hl' hl hS h
  obtain ⟨s, b, hs⟩ := hlow
  have h2 : ¬ C.Superior l l' := blocked_by_struck hs hk
  refine ⟨⟨hf, fun m hm hsup => ?_⟩, ⟨hf', fun m hm hsup => ?_⟩⟩
  · rcases only m hm with e | e
    · subst e; exact Contract.superior_irrefl m hsup
    · subst e; exact h1 hsup
  · rcases only m hm with e | e
    · subst e; exact h2 hsup
    · subst e; exact Contract.superior_irrefl m hsup

theorem both_stand_sure {v H c a : ℝ} (hL : ∀ s b, (if X s b then v - H else v) ≤ C.welfare l s b) (hK : ∀ s b, C.welfare l' s b ≤ v - c)
    (hS : Nonempty C.State) (hH : 0 ≤ H) (ha : ∀ᶠ T in atTop, mean C X T ≤ a) (h : a * H < c)
    (hk : ∀ s b, k ≤ C.welfare l' s b) (hlow : ∃ s b, C.welfare l s b < k)
    (hf : l ∈ C.feasible) (hf' : l' ∈ C.feasible) (only : ∀ m ∈ C.feasible, m = l ∨ m = l') : C.Justified l ∧ C.Justified l' := by
  have h1 : ¬ C.Superior l' l := sure_fails hL hK hS hH ha h
  obtain ⟨s, b, hs⟩ := hlow
  have h2 : ¬ C.Superior l l' := blocked_by_struck hs hk
  refine ⟨⟨hf, fun m hm hsup => ?_⟩, ⟨hf', fun m hm hsup => ?_⟩⟩
  · rcases only m hm with e | e
    · subst e; exact Contract.superior_irrefl m hsup
    · subst e; exact h1 hsup
  · rcases only m hm with e | e
    · subst e; exact h2 hsup
    · subst e; exact Contract.superior_irrefl m hsup

theorem lowest_on_list (hf : l ∈ C.feasible) (hk : ∀ s b, k ≤ C.welfare l s b)
    (hlist : ∀ m ∈ C.feasible, m ≠ l → ∃ s b, C.welfare m s b < k) : C.Justified l :=
  floor_end_justified hf hk fun m hm => by
    by_cases e : m = l
    · exact Or.inr fun s b => by rw [e]
    · exact Or.inl (hlist m hm e)

theorem most_on_list (hf : l ∈ C.feasible) (hl : ∀ s b, (if X s b then w else g) ≤ C.welfare l s b) (hS : Nonempty C.State)
    (hlist : ∀ m ∈ C.feasible, m ≠ l → ∃ (X' : C.State → W.Being → Prop) (g' w' : ℝ), (∀ s b, C.welfare m s b ≤ if X' s b then w' else g') ∧
      ∃ᶠ T in atTop, g' - mean C X' T * (g' - w') < g - mean C X T * (g - w)) : C.Justified l := by
  refine ⟨hf, fun m hm hsup => ?_⟩
  by_cases e : m = l
  · subst e; exact Contract.superior_irrefl m hsup
  · obtain ⟨X', g', w', h1, h2⟩ := hlist m hm e
    exact blocked_by_less h1 hl hS h2 hsup

theorem sure_or_tie {d : W.Being → ℝ} (hfl : ∀ s b, d b ≤ C.welfare l' s b)
    (hle : ∀ b, ∑ s ∈ C.states, C.prob s * C.welfare l s b ≤ (∑ s ∈ C.states, C.prob s) * d b) (hlow : ∃ s b, C.welfare l s b < d b) :
    C.Superior l' l := by
  obtain ⟨s0, b0, h0⟩ := hlow
  refine superior_of_expect' (fun φ hφ b => BareHarm.sure_prefersP hfl hle hφ b) (chooser_min (d b0)) (b0 := b0) ?_
  unfold Contract.expect
  refine Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left ?_ (C.prob_pos s).le) ⟨s0, C.mem_states s0, mul_lt_mul_of_pos_left ?_ (C.prob_pos s0)⟩
  · show min _ _ ≤ min _ _
    rw [min_eq_right (hfl s b0)]
    exact min_le_right _ _
  · show min _ _ < min _ _
    rw [min_eq_right (hfl s0 b0)]
    exact min_lt_of_left_lt h0

theorem sure_from_costs {u H c : W.Being → ℝ} (hl : ∀ s b, C.welfare l s b ≤ if X s b then u b - H b else u b) (hl' : ∀ s b, u b - c b ≤ C.welfare l' s b)
    (hc : ∀ b, c b * ∑ s ∈ C.states, C.prob s ≤ H b * ∑ s ∈ C.states with X s b, C.prob s) (hs : ∃ s b, X s b ∧ c b < H b) :
    C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  have h : C.Superior l' l := by
    refine sure_or_tie (d := fun b => u b - c b) hl' (fun b => ?_) ?_
    · have h1 : ∑ s ∈ C.states, C.prob s * C.welfare l s b ≤ ∑ s ∈ C.states, (C.prob s * u b - (if X s b then C.prob s else 0) * H b) :=
        Finset.sum_le_sum fun s _ => by
          have := mul_le_mul_of_nonneg_left (hl s b) (C.prob_pos s).le
          split_ifs at this ⊢ <;> linarith
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_filter] at h1
      linarith [hc b]
    · obtain ⟨s, b, hX, hcH⟩ := hs
      have := hl s b
      rw [ite_eq_left hX] at this
      exact ⟨s, b, by linarith⟩
  exact ⟨h, fun hf => not_justified_of_superior hf h⟩

theorem better_even_struck {z : ℝ} (hl : ∀ s b, (if X s b then w else g) ≤ C.welfare l s b) (hl' : ∀ s b, C.welfare l' s b ≤ z) (hzw : z ≤ w) (hzg : z < g)
    (hsafe : ∃ s b, ¬ X s b) : C.Superior l l' := by
  refine superiorP_of_le (fun s b => ?_) ?_
  · have h1 := hl s b
    have h2 := hl' s b
    split_ifs at h1 <;> linarith
  · obtain ⟨s, b, hb⟩ := hsafe
    have h1 := hl s b
    rw [ite_eq_right hb] at h1
    exact ⟨s, b, by linarith [hl' s b]⟩

open SmallTable

noncomputable def pair5 (l : Fin 2) (s : Fin 3) (b : Fin 5) : ℝ := if l = 0 then (if hit s b then 40 - (b : ℝ) else 100 - (b : ℝ)) else 80 - (b : ℝ)

theorem numbers_both : (mk pair5).Justified (0 : Fin 2) ∧ (mk pair5).Justified (1 : Fin 2) := by
  have hb : ∀ b : Fin 5, (0 : ℝ) ≤ (b : ℕ) ∧ ((b : ℕ) : ℝ) ≤ 4 := fun b => ⟨Nat.cast_nonneg _, by exact_mod_cast Nat.lt_succ_iff.1 b.2⟩
  refine both_stand (C := mk pair5) (X := hit) (X' := hit) (g := 96) (w := 36) (g' := 80) (w' := 80) (k := 76) (fun s b => ?_) (fun s b => ?_) ⟨(0 : Fin 3)⟩
    (Frequently.of_forall fun T => ?_) (fun s b => ?_) ⟨(0 : Fin 3), (0 : Fin 5), ?_⟩ trivial trivial fun m _ => ?_
  · show _ ≤ pair5 0 s b
    unfold pair5
    rw [ite_eq_left rfl]
    split_ifs <;> linarith [(hb b).2]
  · show pair5 1 s b ≤ _
    unfold pair5
    rw [ite_eq_right (by decide)]
    split_ifs <;> linarith [(hb b).1]
  · rw [show mean (mk pair5) hit T = 1 / 5 from mean_tab T]; norm_num
  · show _ ≤ pair5 1 s b
    unfold pair5
    rw [ite_eq_right (by decide)]
    linarith [(hb b).2]
  · show pair5 0 0 0 < _
    simp [pair5, hit]
    norm_num
  · show m = 0 ∨ m = 1
    revert m; decide

example : (mk fun (l : Fin 2) s b => if l = 0 then pair5 0 s b else 30).Superior (0 : Fin 2) (1 : Fin 2) := by
  have hb : ∀ b : Fin 5, ((b : ℕ) : ℝ) ≤ 4 := fun b => by exact_mod_cast Nat.lt_succ_iff.1 b.2
  refine better_even_struck (C := mk fun (l : Fin 2) s b => if l = 0 then pair5 0 s b else 30) (X := hit) (g := 96) (w := 36) (z := 30) (fun s b => ?_) (fun s b => ?_)
    (by norm_num) (by norm_num) ⟨(0 : Fin 3), (2 : Fin 5), by unfold hit; decide⟩
  · show _ ≤ (if (0 : Fin 2) = 0 then pair5 0 s b else 30)
    rw [ite_eq_left rfl]
    unfold pair5
    rw [ite_eq_left rfl]
    split_ifs <;> linarith [hb b]
  · show (if (1 : Fin 2) = 0 then pair5 0 s b else 30) ≤ 30
    rw [ite_eq_right (by decide)]

noncomputable def tie5 (l : Fin 2) (s : Fin 3) (b : Fin 5) : ℝ :=
  if l = 0 then (if hit s b then 40 else 100) else if b = 0 then 80 else if b = 1 then 60 else 100

theorem numbers_tie : (mk tie5).Superior (1 : Fin 2) (0 : Fin 2) := by
  refine (sure_from_costs (C := mk tie5) (X := hit) (u := fun _ => 100) (H := fun _ => 60) (c := fun b : Fin 5 => if b = 0 then 20 else if b = 1 then 40 else 0)
    (fun s b => ?_) (fun s b => ?_) (fun b => ?_) ⟨(0 : Fin 3), (0 : Fin 5), Or.inl ⟨rfl, rfl⟩, by norm_num⟩).1
  · show tie5 0 s b ≤ _
    unfold tie5
    rw [ite_eq_left rfl]
    split_ifs <;> norm_num
  · have h1 : ¬ (1 : Fin 2) = 0 := by decide
    show _ ≤ tie5 1 s b
    unfold tie5
    rw [ite_eq_right h1]
    split_ifs <;> norm_num
  · show _ * ∑ _s : Fin 3, (1 : ℝ) ≤ 60 * ∑ s : Fin 3 with hit s b, (1 : ℝ)
    rw [Finset.sum_filter, Fin.sum_univ_three, Fin.sum_univ_three]
    fin_cases b <;> simp [hit] <;> norm_num

end Lex.BareBothStand

#print axioms Lex.BareBothStand.both_stand
#print axioms Lex.BareBothStand.both_stand_sure
#print axioms Lex.BareBothStand.lowest_on_list
#print axioms Lex.BareBothStand.most_on_list
#print axioms Lex.BareBothStand.sure_or_tie
#print axioms Lex.BareBothStand.sure_from_costs
#print axioms Lex.BareBothStand.better_even_struck
#print axioms Lex.BareBothStand.numbers_both
#print axioms Lex.BareBothStand.numbers_tie
