import Lex.BareSpeech
import Lex.ChooserFacts
import Lex.Profession
import Lex.Freedom

open Finset Filter

namespace Lex.BarePower

open Contract BareTwoLaws

variable {W : World} {C : Contract W} {l l' : C.Law}

theorem pair_state {φ : ℝ → ℝ} (hφ : Chooser φ) {ck ct u u' x x' d g : ℝ} (hck : 0 < ck) (hct : 0 < ct) (hd : 0 ≤ d)
    (hx : x + d ≤ x') (hu : u ≤ u' + g) (hcase : g ≤ 0 ∨ (x ≤ u' ∧ x + d ≤ u ∧ ck * g ≤ ct * d)) :
    0 ≤ ck * (φ u' - φ u) + ct * (φ x' - φ x) := by
  have hx1 : φ (x + d) ≤ φ x' := hφ.1 hx
  have hx2 : φ x ≤ φ (x + d) := hφ.1 (by linarith)
  have ht : 0 ≤ ct * (φ x' - φ x) := mul_nonneg hct.le (by linarith)
  rcases le_or_gt u u' with h | h
  · exact add_nonneg (mul_nonneg hck.le (sub_nonneg.2 (hφ.1 h))) ht
  rcases hcase with h0 | ⟨h1, h2, h3⟩
  · linarith
  have hg : 0 < g := by linarith
  have hd0 : 0 < d := by
    rcases hd.lt_or_eq with h' | h'
    · exact h'
    · rw [← h', mul_zero] at h3
      exact absurd h3 (not_le.2 (mul_pos hck hg))
  have hs := Chooser.secant_le' hφ (x₁ := x) (y₁ := x + d) (x₂ := u') (y₂ := u) (by linarith) h.le h1 h2
  have hm : 0 ≤ φ (x + d) - φ x := by linarith
  have e1 : ck * (φ u - φ u') * d ≤ ct * (φ (x + d) - φ x) * d := by
    have a1 := mul_le_mul_of_nonneg_left hs hck.le
    have a2 := mul_le_mul_of_nonneg_left (show u - u' ≤ g by linarith) (mul_nonneg hck.le hm)
    have a3 := mul_le_mul_of_nonneg_left h3 hm
    nlinarith
  have e2 := le_of_mul_le_mul_right e1 hd0
  have e3 := mul_le_mul_of_nonneg_left hx1 hct.le
  linarith

theorem power_superior {t k : W.Being} (hne : t ≠ k) {d g : C.State → ℝ} (ht : ∀ s, C.welfare l s t + d s ≤ C.welfare l' s t)
    (hk : ∀ s, C.welfare l s k ≤ C.welfare l' s k + g s) (hd : ∀ s, 0 ≤ d s)
    (hcase : ∀ s, g s ≤ 0 ∨ (C.welfare l s t ≤ C.welfare l' s k ∧ C.welfare l s t + d s ≤ C.welfare l s k ∧
      C.chance k * g s ≤ C.chance t * d s))
    (hrest : ∀ c, c ≠ t → c ≠ k → ¬ Gains C l' l c) (hs : ∃ s, 0 < d s ∧ C.chance k * g s < C.chance t * d s) :
    C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  classical
  have split : ∀ (φ : ℝ → ℝ) (T : ℕ), W.gen t ≤ T → W.gen k ≤ T → C.value T φ l' - C.value T φ l =
      (C.chance t * (C.expect φ l' t - C.expect φ l t) + C.chance k * (C.expect φ l' k - C.expect φ l k)) +
        ∑ b ∈ ((W.upto T).erase t).erase k, C.chance b * (C.expect φ l' b - C.expect φ l b) := by
    intro φ T h1 h2
    have m1 : t ∈ W.upto T := W.mem_upto.2 h1
    have m2 : k ∈ (W.upto T).erase t := Finset.mem_erase.2 ⟨hne.symm, W.mem_upto.2 h2⟩
    rw [value_eq, value_eq, ← Finset.sum_sub_distrib,
      ← Finset.add_sum_erase _ _ m1, ← Finset.add_sum_erase _ _ m2, add_assoc]
    congr 1
    · ring
    · congr 1
      · ring
      · exact Finset.sum_congr rfl fun b _ => by ring
  have pair : ∀ φ : ℝ → ℝ, C.chance t * (C.expect φ l' t - C.expect φ l t) + C.chance k * (C.expect φ l' k - C.expect φ l k) =
      ∑ s ∈ C.states, C.prob s * (C.chance k * (φ (C.welfare l' s k) - φ (C.welfare l s k)) +
        C.chance t * (φ (C.welfare l' s t) - φ (C.welfare l s t))) := by
    intro φ
    unfold Contract.expect
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  have rest : ∀ φ, Chooser φ → ∀ T, 0 ≤ ∑ b ∈ ((W.upto T).erase t).erase k, C.chance b * (C.expect φ l' b - C.expect φ l b) := by
    intro φ hφ T
    refine Finset.sum_nonneg fun b hb => mul_nonneg (C.chance_pos b).le (sub_nonneg.2 ?_)
    have h1 := Finset.mem_erase.1 hb
    exact not_gains.1 (hrest b (Finset.mem_erase.1 h1.2).1 h1.1) φ hφ
  have key : C.Superior l' l := by
    refine ⟨?_, id, chooser_id, ?_⟩
    · filter_upwards [eventually_ge_atTop (W.gen t), eventually_ge_atTop (W.gen k)] with T h1 h2 φ hφ
      have h3 := split φ T h1 h2
      rw [pair φ] at h3
      have h4 : 0 ≤ ∑ s ∈ C.states, C.prob s * (C.chance k * (φ (C.welfare l' s k) - φ (C.welfare l s k)) +
          C.chance t * (φ (C.welfare l' s t) - φ (C.welfare l s t))) :=
        Finset.sum_nonneg fun s _ => mul_nonneg (C.prob_pos s).le
          (pair_state hφ (C.chance_pos k) (C.chance_pos t) (hd s) (ht s) (hk s) (hcase s))
      linarith [rest φ hφ T]
    · filter_upwards [eventually_ge_atTop (W.gen t), eventually_ge_atTop (W.gen k)] with T h1 h2
      have h3 := split id T h1 h2
      rw [pair id] at h3
      have h4 : 0 < ∑ s ∈ C.states, C.prob s * (C.chance k * (id (C.welfare l' s k) - id (C.welfare l s k)) +
          C.chance t * (id (C.welfare l' s t) - id (C.welfare l s t))) := by
        obtain ⟨s₀, h0, h5⟩ := hs
        refine Finset.sum_pos' (fun s _ => mul_nonneg (C.prob_pos s).le
          (pair_state chooser_id (C.chance_pos k) (C.chance_pos t) (hd s) (ht s) (hk s) (hcase s))) ⟨s₀, C.mem_states s₀, ?_⟩
        refine mul_pos (C.prob_pos s₀) ?_
        simp only [id]
        have a1 := mul_le_mul_of_nonneg_left (hk s₀) (C.chance_pos k).le
        have a2 := mul_le_mul_of_nonneg_left (ht s₀) (C.chance_pos t).le
        linarith
      linarith [rest id chooser_id T]
  exact ⟨key, fun hf hj => hj.2 l' hf key⟩

theorem power_of_actor {t k : W.Being} (hne : t ≠ k) (hk0 : W.actor k) {d g : C.State → ℝ}
    (ht : ∀ s, C.welfare l s t + d s ≤ C.welfare l' s t) (hk : ∀ s, C.welfare l s k ≤ C.welfare l' s k + g s) (hd : ∀ s, 0 ≤ d s)
    (hbad : ∀ s, C.bad s k → 0 < d s ∧ C.chance k * g s < C.chance t * d s)
    (hcase : ∀ s, g s ≤ 0 ∨ (C.welfare l s t ≤ C.welfare l' s k ∧ C.welfare l s t + d s ≤ C.welfare l s k ∧
      C.chance k * g s ≤ C.chance t * d s))
    (hrest : ∀ c, c ≠ t → c ≠ k → ¬ Gains C l' l c) : C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  obtain ⟨s, hs⟩ := exists_bad hk0
  exact power_superior hne ht hk hd hcase hrest ⟨s, hbad s hs⟩

theorem others_of_states {t k : W.Being} (h : ∀ s c, c ≠ t → c ≠ k → C.welfare l s c ≤ C.welfare l' s c) :
    ∀ c, c ≠ t → c ≠ k → ¬ Gains C l' l c := fun c h1 h2 => not_gains.2 fun φ hφ =>
  Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hφ.1 (h s c h1 h2)) (C.prob_pos s).le

theorem futureHarm_case {c v : W.Being} {lA lE : C.Law} (hne : v ≠ c) (h : Profession.FutureHarm C c v lA lE) :
    C.Superior lE lA ∧ (lE ∈ C.feasible → ¬ C.Justified lA) := by
  obtain ⟨s, -, hs⟩ := h.prevents
  refine power_superior hne (d := fun s => C.welfare lE s v - C.welfare lA s v) (g := fun _ => 0) (fun s => by linarith)
    (fun s => by rw [h.client s]; linarith) (fun s => sub_nonneg.2 (h.victim s)) (fun _ => Or.inl le_rfl)
    (others_of_states fun s b h1 h2 => h.rest s b h2 h1) ⟨s, sub_pos.2 hs, ?_⟩
  rw [mul_zero]
  exact mul_pos (C.chance_pos v) (sub_pos.2 hs)

namespace Models

open Freedom.Small

noncomputable def powerW : Bool → S4 → B3 → ℝ
  | true, _, b => if b = 0 then 6 else 5
  | false, s, b => if s.1 = 0 then (if b = 0 then 8 else if b = 1 then 2 else 5) else (if b = 0 then 6 else 5)

noncomputable abbrev powerM : Contract world3 := mk Bool Set.univ powerW (freeR 0)

example : powerM.Superior true false ∧ ¬ powerM.Justified false := by
  have h := power_of_actor (C := powerM) (l := false) (l' := true) (t := (1 : Fin 3)) (k := (0 : Fin 3)) (by decide)
    (show world3.actor (0 : Fin 3) by decide) (d := fun s => if s.1 = 0 then 3 else 0) (g := fun s => if s.1 = 0 then 2 else 0)
    (fun s => ?_) (fun s => ?_) (fun s => ?_) (fun s hs => ?_) (fun s => ?_) (others_of_states fun s c h1 h2 => ?_)
  · exact ⟨h.1, h.2 (Set.mem_univ _)⟩
  · show powerW false s 1 + _ ≤ powerW true s 1
    by_cases h : s.1 = 0 <;> simp [powerW, h] <;> norm_num
  · show powerW false s 0 ≤ powerW true s 0 + _
    by_cases h : s.1 = 0 <;> simp [powerW, h] <;> norm_num
  · by_cases h : s.1 = 0 <;> simp [h]
  · have h0 : s.1 = 0 := by
      rcases hs with h | h
      · exact h.1
      · exact absurd h.2 (by decide)
    show _ ∧ chance3 0 * _ < chance3 1 * _
    simp [h0, chance3]
    norm_num
  · by_cases h : s.1 = 0
    · refine Or.inr ⟨?_, ?_, ?_⟩
      · show powerW false s 1 ≤ powerW true s 0
        simp [powerW, h]; norm_num
      · show powerW false s 1 + _ ≤ powerW false s 0
        simp [powerW, h]; norm_num
      · show chance3 0 * _ ≤ chance3 1 * _
        simp [h, chance3]; norm_num
    · exact Or.inl (by simp [h])
  · show powerW false s c ≤ powerW true s c
    by_cases h : s.1 = 0 <;> simp [powerW, h, h1, h2]

end Models

end Lex.BarePower
