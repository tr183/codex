import Lex.BareLevy

namespace Lex.BareLevyTotals

open Finset Contract BareTransfers BareRepay

variable {W : World} {C : Contract W} {G : Finset W.Being} {l l' l'' : C.Law} {lam : ℝ}

theorem gain_sub_loss (s : C.State) : gainOf C G l l' s - lossOf C G l l' s = ∑ b ∈ G, C.welfare l' s b - ∑ b ∈ G, C.welfare l s b := by
  unfold gainOf lossOf
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rcases le_total (C.welfare l s b) (C.welfare l' s b) with h | h
  · rw [max_eq_left (sub_nonneg.2 h), max_eq_right (sub_nonpos.2 h)]; ring
  · rw [max_eq_right (sub_nonpos.2 h), max_eq_left (sub_nonneg.2 h)]; ring

theorem superior_of_levels (h : ∀ s b, C.welfare l s b ≤ C.welfare l'' s b) (hlt : ∃ s b, C.welfare l s b < C.welfare l'' s b) :
    C.Superior l'' l ∧ (l'' ∈ C.feasible → ¬ C.Justified l ∧ ∀ cap, ¬ C.JustifiedAPG cap l) := by
  obtain ⟨s₀, b₀, h0⟩ := hlt
  have hm : C.expWelfare l b₀ < C.expWelfare l'' b₀ := Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left (h s b₀) (C.prob_pos s).le)
    ⟨s₀, C.mem_states s₀, mul_lt_mul_of_pos_left h0 (C.prob_pos s₀)⟩
  exact ⟨superior_of_expect (fun φ hφ b => Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hφ.1 (h s b)) (C.prob_pos s).le) ⟨b₀, hm⟩,
    fun hf => not_justified_of_levels hf (fun b => Or.inl fun s => h s b) ⟨b₀, hm⟩⟩

theorem paid_duty_better (hout : ∀ s, ∀ b ∉ G, C.welfare l s b ≤ C.welfare l'' s b)
    (hin : ∀ s, ∀ b ∈ G, C.welfare l' s b + max (C.welfare l s b - C.welfare l' s b) 0 -
      lam * lossOf C G l l' s / gainOf C G l l' s * max (C.welfare l' s b - C.welfare l s b) 0 ≤ C.welfare l'' s b) (hlam : 0 ≤ lam)
    (hrise : ∀ s, (lam - 1) * lossOf C G l l' s ≤ ∑ b ∈ G, C.welfare l' s b - ∑ b ∈ G, C.welfare l s b) :
    (∀ s b, C.welfare l s b ≤ C.welfare l'' s b) ∧ ((∃ s, (lam - 1) * lossOf C G l l' s < ∑ b ∈ G, C.welfare l' s b - ∑ b ∈ G, C.welfare l s b) →
      C.Superior l'' l ∧ (l'' ∈ C.feasible → ¬ C.Justified l ∧ ∀ cap, ¬ C.JustifiedAPG cap l)) := by
  have hL : ∀ s, 0 ≤ lossOf C G l l' s := fun s => Finset.sum_nonneg fun b _ => le_max_right _ _
  have hM : ∀ s, 0 ≤ gainOf C G l l' s := fun s => Finset.sum_nonneg fun b _ => le_max_right _ _
  have hcount : ∀ s, lam * lossOf C G l l' s ≤ gainOf C G l l' s := fun s => by have := hrise s; rw [← gain_sub_loss] at this; linarith
  have key : ∀ s, ∀ b ∈ G, C.welfare l s b + (1 - lam * lossOf C G l l' s / gainOf C G l l' s) * max (C.welfare l' s b - C.welfare l s b) 0 ≤ C.welfare l'' s b := fun s b hb => by
    refine le_trans (le_of_eq ?_) (hin s b hb)
    rcases le_total (C.welfare l s b) (C.welfare l' s b) with h | h
    · rw [max_eq_left (sub_nonneg.2 h), max_eq_right (sub_nonpos.2 h)]; ring
    · rw [max_eq_right (sub_nonpos.2 h), max_eq_left (sub_nonneg.2 h)]; ring
  have hle : ∀ s b, C.welfare l s b ≤ C.welfare l'' s b := fun s b => by
    by_cases hb : b ∈ G
    · exact le_trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.2 (div_le_one_of_le₀ (hcount s) (hM s))) (le_max_right _ _))) (key s b hb)
    · exact hout s b hb
  refine ⟨hle, fun ⟨s₀, hs₀⟩ => superior_of_levels hle ?_⟩
  rw [← gain_sub_loss] at hs₀
  have h1 : lam * lossOf C G l l' s₀ < gainOf C G l l' s₀ := by linarith
  have hpos : 0 < gainOf C G l l' s₀ := lt_of_le_of_lt (mul_nonneg hlam (hL s₀)) h1
  obtain ⟨b₀, hb₀, hb⟩ := Finset.exists_lt_of_sum_lt (s := G) (f := fun _ => (0 : ℝ)) (g := fun b => max (C.welfare l' s₀ b - C.welfare l s₀ b) 0) (by simpa [gainOf] using hpos)
  exact ⟨s₀, b₀, lt_of_lt_of_le (lt_add_of_pos_right _ (mul_pos (sub_pos.2 ((div_lt_one hpos).2 h1)) hb)) (key s₀ b₀ hb₀)⟩

theorem two_beings {x y : W.Being} {gain loss : C.State → ℝ} (hx : ∀ s, C.welfare l s x ≤ C.welfare l'' s x) (hy : ∀ s, C.welfare l s y + gain s - lam * loss s ≤ C.welfare l'' s y)
    (ho : ∀ s b, b ≠ x → b ≠ y → C.welfare l s b ≤ C.welfare l'' s b) (hworth : ∀ s, lam * loss s ≤ gain s) (hs : ∃ s, lam * loss s < gain s) :
    C.Superior l'' l ∧ (l'' ∈ C.feasible → ¬ C.Justified l ∧ ∀ cap, ¬ C.JustifiedAPG cap l) := by
  refine superior_of_levels (fun s b => ?_) (hs.imp fun s h => ⟨y, by linarith [hy s]⟩)
  by_cases hbx : b = x
  · rw [hbx]; exact hx s
  · by_cases hby : b = y
    · rw [hby]; linarith [hy s, hworth s]
    · exact ho s b hbx hby

section Numbers

open SmallTable

noncomputable def tab (l : Fin 3) (s : Fin 3) (b : Fin 5) : ℝ :=
  if b = 0 then (if l = 1 ∧ s ≠ 2 then 38 else 40)
  else if b = 1 then (if l = 0 then 5 else if l = 1 then (if s = 0 then 14 else if s = 1 then 11 else 6) else (if s = 0 then 11 else if s = 1 then 8 else 6)) else 20

noncomputable def lost (s : Fin 3) : ℝ := if s = 2 then 0 else 2

noncomputable def won (s : Fin 3) : ℝ := if s = 0 then 9 else if s = 1 then 6 else 1

example : (mk tab).Superior (2 : Fin 3) (0 : Fin 3) ∧ ¬ (mk tab).Justified (0 : Fin 3) := by
  have hloss : ∀ s : Fin 3, lossOf (mk tab) ({0, 1} : Finset (Fin 5)) (0 : Fin 3) (1 : Fin 3) s = lost s := fun s => by
    unfold lossOf; rw [Finset.sum_pair (by decide)]
    show max (tab 0 s 0 - tab 1 s 0) 0 + max (tab 0 s 1 - tab 1 s 1) 0 = _
    fin_cases s <;> norm_num [tab, lost]
  have hgain : ∀ s : Fin 3, gainOf (mk tab) ({0, 1} : Finset (Fin 5)) (0 : Fin 3) (1 : Fin 3) s = won s := fun s => by
    unfold gainOf; rw [Finset.sum_pair (by decide)]
    show max (tab 1 s 0 - tab 0 s 0) 0 + max (tab 1 s 1 - tab 0 s 1) 0 = _
    fin_cases s <;> norm_num [tab, won]
  have hrise : ∀ s : Fin 3, ∑ b ∈ ({0, 1} : Finset (Fin 5)), tab 1 s b - ∑ b ∈ ({0, 1} : Finset (Fin 5)), tab 0 s b = if s = 0 then 7 else if s = 1 then 4 else 1 := fun s => by
    rw [Finset.sum_pair (by decide), Finset.sum_pair (by decide)]; fin_cases s <;> norm_num [tab]
  have h := (paid_duty_better (C := mk tab) (G := ({0, 1} : Finset (Fin 5))) (l := (0 : Fin 3)) (l' := (1 : Fin 3)) (l'' := (2 : Fin 3)) (lam := 3 / 2) (fun s b hb => ?_) (fun s b hb => ?_) (by norm_num)
    (fun s => ?_)).2 ⟨(0 : Fin 3), ?_⟩
  · exact ⟨h.1, (h.2 trivial).1⟩
  · rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
    show tab 0 s b ≤ tab 2 s b
    simp [tab, hb.1, hb.2]
  · rw [hloss, hgain]
    rw [Finset.mem_insert, Finset.mem_singleton] at hb
    show tab 1 s b + max (tab 0 s b - tab 1 s b) 0 - 3 / 2 * lost s / won s * max (tab 1 s b - tab 0 s b) 0 ≤ tab 2 s b
    rcases hb with rfl | rfl <;> fin_cases s <;> norm_num [tab, lost, won]
  · rw [hloss]
    refine le_of_le_of_eq ?_ (hrise s).symm
    fin_cases s <;> norm_num [lost]
  · rw [hloss]
    refine lt_of_lt_of_eq ?_ (hrise 0).symm
    norm_num [lost]

example : (mk tab).Superior (2 : Fin 3) (0 : Fin 3) := by
  refine (two_beings (C := mk tab) (l := (0 : Fin 3)) (l'' := (2 : Fin 3)) (lam := 3 / 2) (x := (0 : Fin 5)) (y := (1 : Fin 5)) (gain := won) (loss := lost) (fun s => ?_) (fun s => ?_) (fun s b h0 h1 => ?_)
    (fun s => ?_) ⟨(0 : Fin 3), ?_⟩).1
  · show tab 0 s 0 ≤ tab 2 s 0
    norm_num [tab]
  · show tab 0 s 1 + won s - 3 / 2 * lost s ≤ tab 2 s 1
    fin_cases s <;> norm_num [tab, won, lost]
  · show tab 0 s b ≤ tab 2 s b
    simp [tab, h0, h1]
  · show 3 / 2 * lost s ≤ won s
    fin_cases s <;> norm_num [won, lost]
  · norm_num [won, lost]

end Numbers

end Lex.BareLevyTotals

#print axioms Lex.BareLevyTotals.gain_sub_loss
#print axioms Lex.BareLevyTotals.paid_duty_better
#print axioms Lex.BareLevyTotals.two_beings
