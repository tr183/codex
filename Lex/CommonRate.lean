import Lex.FiniteLots

namespace Lex.CommonRate

open Finset FiniteLots Contract

theorem trust_suffices {E P D D₀ : ℝ} (hE : 0 ≤ E) (hD : D ≤ D₀) (h : 0 < P + D) :
    E / (P + D₀) ≤ E / (P + D) ∧ P * (E / (P + D) - E / (P + D₀)) + D * (E / (P + D)) = E - P * (E / (P + D₀)) := by
  refine ⟨div_le_div_of_nonneg_left hE h (by linarith), ?_⟩
  have : (P + D) * (E / (P + D)) = E := mul_div_cancel₀ E h.ne'
  linarith

theorem short_trust {E P D M : ℝ} (hE : 0 < E) (hP : 0 < P) (hM : 0 ≤ M) (hD : M < D) :
    E / (P + D) < E / (P + M) ∧ E - P * (E / (P + M)) < D * (E / (P + D)) := by
  have h1 : E / (P + D) < E / (P + M) := div_lt_div_of_pos_left hE (by linarith) (by linarith)
  have h2 : (P + D) * (E / (P + D)) = E := mul_div_cancel₀ E (by linarith : P + D ≠ 0)
  exact ⟨h1, by nlinarith⟩

section Rate

variable {σ ι : Type*} {S : Finset σ} {A : σ → Finset ι} {π : σ → ℝ} {u E c : ℝ} {y : σ → ι → ℝ}

noncomputable def common (A : σ → Finset ι) (E c : ℝ) (s : σ) : ℝ := min c (E / #(A s))

private theorem case_le {s : σ} (hy : ∀ i ∈ A s, y s i ≤ c) (hE : ∑ i ∈ A s, y s i ≤ E) (k : ℝ) :
    ∑ i ∈ A s, min (u + y s i) k ≤ ∑ _i ∈ A s, min (u + common A E c s) k := by
  rcases (A s).eq_empty_or_nonempty with h | h
  · simp [h]
  have hc : (0 : ℝ) < #(A s) := by exact_mod_cast card_pos.2 h
  rw [sum_const, nsmul_eq_mul]
  rcases min_choice (u + common A E c s) k with e | e <;> rw [e]
  · rcases min_choice c (E / #(A s)) with e' | e'
    · rw [common, e', ← nsmul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun i hi => (min_le_left _ _).trans (by linarith [hy i hi])
    · rw [common, e', mul_add, mul_div_cancel₀ E hc.ne']
      calc ∑ i ∈ A s, min (u + y s i) k ≤ ∑ i ∈ A s, (u + y s i) := sum_le_sum fun i _ => min_le_left _ _
        _ = #(A s) * u + ∑ i ∈ A s, y s i := by rw [sum_add_distrib, sum_const, nsmul_eq_mul]
        _ ≤ _ := by linarith
  · rw [← nsmul_eq_mul]; exact sum_le_card_nsmul _ _ _ fun i _ => min_le_right _ _

theorem common_best (hπ : ∀ s ∈ S, 0 ≤ π s) (hy : ∀ s ∈ S, ∀ i ∈ A s, y s i ≤ c) (hE : ∀ s ∈ S, ∑ i ∈ A s, y s i ≤ E) :
    Weak (S.sigma A) (fun q => π q.1) (fun q => u + common A E c q.1) fun q => u + y q.1 q.2 := by
  rw [weak_iff_caps]
  intro k
  rw [sum_sigma, sum_sigma]
  refine sum_le_sum fun s hs => ?_
  simp only [← mul_sum]
  exact mul_le_mul_of_nonneg_left (case_le (hy s hs) (hE s hs) k) (hπ s hs)

theorem common_sup (hπ : ∀ s ∈ S, 0 ≤ π s) (hy : ∀ s ∈ S, ∀ i ∈ A s, y s i ≤ c) (hE : ∀ s ∈ S, ∑ i ∈ A s, y s i ≤ E)
    {s : σ} (hs : s ∈ S) (hπs : 0 < π s) {i : ι} (hi : i ∈ A s) (less : y s i < common A E c s) :
    Sup (S.sigma A) (fun q => π q.1) (fun q => u + common A E c q.1) fun q => u + y q.1 q.2 := by
  refine sup_iff_caps.2 ⟨weak_iff_caps.1 (common_best hπ hy hE), u + common A E c s, ?_⟩
  rw [sum_sigma, sum_sigma]
  refine sum_lt_sum (fun r hr => ?_) ⟨s, hs, ?_⟩ <;> simp only [← mul_sum]
  · exact mul_le_mul_of_nonneg_left (case_le (hy r hr) (hE r hr) _) (hπ r hr)
  · refine mul_lt_mul_of_pos_left (sum_lt_sum (fun j _ => ?_) ⟨i, hi, ?_⟩) hπs
    · rw [min_self]; exact min_le_right _ _
    · rw [min_self]; exact (min_le_left _ _).trans_lt (by linarith)

example : Sup ((univ : Finset (Fin 2)).sigma ![univ, {0}]) (fun q => ![1 / 10, 9 / 10] q.1)
    (fun q => 0 + common (![univ, {0}] : Fin 2 → Finset (Fin 2)) 100 100 q.1) fun q => 0 + (![![90, 10], ![100, 0]] : Fin 2 → Fin 2 → ℝ) q.1 q.2 := by
  refine common_sup (s := 0) (i := 1) ?_ ?_ ?_ (mem_univ _) (by norm_num) (by simp) (by norm_num [common])
  · intro s _; fin_cases s <;> norm_num
  · intro s _ i _; fin_cases s <;> fin_cases i <;> norm_num
  · intro s _; fin_cases s <;> norm_num [Fin.sum_univ_two]

end Rate

theorem avoidance_balance {ι : Type*} [Fintype ι] {d q : ι → ℝ} {R : ℝ} (hd : 0 < ∑ i, d i) :
    let r := (R + ∑ i, q i) / ∑ i, d i
    (∀ i, q i - max (q i - r * d i) 0 + max (r * d i - q i) 0 = r * d i) ∧ ∑ i, max (r * d i - q i) 0 = R + ∑ i, max (q i - r * d i) 0 := by
  intro r
  have key : ∀ i, q i - max (q i - r * d i) 0 + max (r * d i - q i) 0 = r * d i := fun i => by
    rcases le_total (q i) (r * d i) with h | h
    · rw [max_eq_right (sub_nonpos.2 h), max_eq_left (sub_nonneg.2 h)]; ring
    · rw [max_eq_left (sub_nonneg.2 h), max_eq_right (sub_nonpos.2 h)]; ring
  refine ⟨key, ?_⟩
  have h1 : ∑ i, (q i - max (q i - r * d i) 0 + max (r * d i - q i) 0) = R + ∑ i, q i := by
    rw [sum_congr rfl fun i _ => key i, ← mul_sum]; exact div_mul_cancel₀ _ hd.ne'
  rw [sum_add_distrib, sum_sub_distrib] at h1
  linarith

end Lex.CommonRate
