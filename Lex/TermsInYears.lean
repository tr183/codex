import Lex.BenchmarkGapsII
import Lex.ClampedLeveling

namespace Lex.TermsInYears

open Finset FiniteLots BenchmarkGapsII ClampedLeveling

variable {J : Type*}

noncomputable def worth (r T : ℝ) : ℝ := 1 - Real.exp (-(r * T))

theorem worth_zero (r : ℝ) : worth r 0 = 0 := by simp [worth]
theorem worth_lt_one (r T : ℝ) : worth r T < 1 := by unfold worth; linarith [Real.exp_pos (-(r * T))]
theorem worth_nonneg {r T : ℝ} (hr : 0 ≤ r) (hT : 0 ≤ T) : 0 ≤ worth r T := by
  unfold worth; linarith [Real.exp_le_one_iff.2 (by nlinarith [mul_nonneg hr hT] : -(r * T) ≤ 0)]
theorem worth_strictMono {r : ℝ} (hr : 0 < r) : StrictMono (worth r) := fun a b h => by
  have := Real.exp_lt_exp.2 (neg_lt_neg (mul_lt_mul_of_pos_left h hr))
  unfold worth; linarith

theorem same_worth [Fintype J] {a c r : ℝ} {m S T : J → ℝ} (h : ∑ j, m j * worth r (S j) = ∑ j, m j * worth r (T j)) :
    wWL a c m (fun j => worth r (S j)) = wWL a c m fun j => worth r (T j) := linear_tie h

theorem years_not_enough [Fintype J] {r : ℝ} (hr : 0 < r) {m T : J → ℝ} (hm : ∀ j, 0 < m j) (h1 : ∑ j, m j = 1) (hne : ∃ i j, T i ≠ T j) :
    ∑ j, m j * worth r (T j) < worth r (∑ j, m j * T j) := by
  obtain ⟨i, k, hik⟩ := hne
  have h := strictConvexOn_exp.map_sum_lt (t := univ) (w := m) (p := fun j => -(r * T j)) (fun j _ => hm j) h1 (fun _ _ => Set.mem_univ _)
    ⟨i, mem_univ i, k, mem_univ k, fun h => hik (mul_left_cancel₀ hr.ne' (neg_injective h))⟩
  simp only [smul_eq_mul] at h
  have e : ∑ j, m j * -(r * T j) = -(r * ∑ j, m j * T j) := by rw [mul_sum, ← sum_neg_distrib]; exact sum_congr rfl fun j _ => by ring
  rw [e] at h
  have e2 : ∑ j, m j * worth r (T j) = 1 - ∑ j, m j * Real.exp (-(r * T j)) := by
    simp only [worth, mul_sub, mul_one, sum_sub_distrib, h1]
  rw [e2]; unfold worth; linarith

variable {n k b x : J → ℝ} {L : ℝ}

noncomputable def give (k b : J → ℝ) (L : ℝ) (j : J) : ℝ := (b j - clamp L (b j - k j) (b j)) / k j

theorem level_give (hk : ∀ j, 0 < k j) (j : J) : b j - k j * give k b L j = clamp L (b j - k j) (b j) := by
  unfold give; field_simp [(hk j).ne']; ring

theorem give_mem (hk : ∀ j, 0 < k j) (j : J) : give k b L j ∈ Set.Icc 0 1 := by
  have h1 : b j - k j ≤ clamp L (b j - k j) (b j) := le_max_left _ _
  have h2 : clamp L (b j - k j) (b j) ≤ b j := max_le (by linarith [hk j]) (min_le_left _ _)
  exact ⟨div_nonneg (by linarith) (hk j).le, (div_le_one (hk j)).2 (by linarith)⟩

theorem level_profile_sup [Fintype J] (hn : ∀ j, 0 < n j) (hk : ∀ j, 0 < k j) (hx : ∀ j, x j ∈ Set.Icc 0 1) (hsum : ∑ j, n j * k j * x j = ∑ j, n j * k j * give k b L j) (hne : x ≠ give k b L) :
    Sup univ n (fun j => b j - k j * give k b L j) fun j => b j - k j * x j := by
  have e : (fun j => b j - k j * give k b L j) = fun j => clamp L (b j - k j) (b j) := funext fun j => level_give hk j
  rw [e]
  refine clamp_sup (fun j _ => (hn j).le) (fun j _ => by nlinarith [(hx j).2, hk j]) (fun j _ => by nlinarith [(hx j).1, hk j]) ?_ ?_
  · have : ∀ y : J → ℝ, ∑ j, n j * (b j - k j * y j) = ∑ j, n j * b j - ∑ j, n j * k j * y j := fun y => by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun j _ => by ring
    calc ∑ j, n j * (b j - k j * x j) = ∑ j, n j * (b j - k j * give k b L j) := by rw [this, this, hsum]
      _ ≤ _ := le_of_eq (sum_congr rfl fun j _ => by rw [level_give hk])
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 hne
    refine ⟨j, mem_univ j, hn j, fun h => hj ?_⟩
    rw [← level_give hk j] at h
    exact mul_left_cancel₀ (hk j).ne' (by linarith)

theorem exists_level_profile [Fintype J] (hn : ∀ j, 0 < n j) (hk : ∀ j, 0 < k j) {X : ℝ} (h0 : 0 ≤ X) (h1 : X ≤ ∑ j, n j * k j) : ∃ L, ∑ j, n j * k j * give k b L j = X := by
  have e1 : ∑ j, n j * (b j - k j) = ∑ j, n j * b j - ∑ j, n j * k j := by rw [← sum_sub_distrib]; exact sum_congr rfl fun j _ => by ring
  obtain ⟨L, hL⟩ := exists_level (P := univ) (w := n) (lo := fun j => b j - k j) (hi := b) (S := ∑ j, n j * b j - X) (fun j _ => (hn j).le) (fun j _ => by linarith [hk j])
    (by rw [e1]; linarith) (by linarith)
  refine ⟨L, ?_⟩
  have : ∑ j, n j * k j * give k b L j = ∑ j, n j * b j - ∑ j, n j * clamp L (b j - k j) (b j) := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun j _ => by rw [← level_give hk]; ring
  rw [this, hL]; ring

theorem shorter_if_lower {i j : J} (hk : 0 < k i) (he : k i = k j) (h : b i ≤ b j) : give k b L i ≤ give k b L j := by
  unfold give clamp
  rw [he] at hk ⊢
  refine div_le_div_of_nonneg_right ?_ hk.le
  rcases max_cases (b i - k j) (min (b i) L) with ⟨e1, _⟩ | ⟨e1, _⟩ <;> rcases max_cases (b j - k j) (min (b j) L) with ⟨e2, _⟩ | ⟨e2, _⟩ <;>
    rcases min_cases (b i) L with ⟨e3, _⟩ | ⟨e3, _⟩ <;> rcases min_cases (b j) L with ⟨e4, _⟩ | ⟨e4, _⟩ <;> rw [e1, e2] <;> linarith

theorem alike_if_alike {i j : J} (hk : 0 < k i) (he : k i = k j) (h : b i = b j) : give k b L i = give k b L j :=
  le_antisymm (shorter_if_lower hk he h.le) (shorter_if_lower (he ▸ hk) he.symm h.ge)

theorem numbers : Sup univ ![1, 1] ![(1 : ℝ), 1] ![2, 0] ∧ give ![2, 2] ![2, 2] 1 = ![1 / 2, 1 / 2] := by
  have e : give ![(2 : ℝ), 2] ![2, 2] 1 = ![1 / 2, 1 / 2] := by funext i; fin_cases i <;> norm_num [give, clamp]
  refine ⟨?_, e⟩
  have h := level_profile_sup (n := ![1, 1]) (k := ![2, 2]) (b := ![2, 2]) (x := ![0, 1]) (L := 1) (fun j => by fin_cases j <;> simp) (fun j => by fin_cases j <;> simp)
    (fun j => by fin_cases j <;> simp) (by rw [e]; norm_num [Fin.sum_univ_two]) (by rw [e]; intro h; have := congrFun h 0; norm_num at this)
  rw [e] at h
  convert h using 2 <;> norm_num
  all_goals (rename_i i; fin_cases i <;> norm_num)

end Lex.TermsInYears
