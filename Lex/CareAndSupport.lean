import Lex.OneHarm

namespace Lex.CareAndSupport

open Finset Contract FiniteLots OneHarm

theorem pair_weak_iff {x₀ x₁ y₀ y₁ : ℝ} : Weak univ (fun _ : Fin 2 => 1) ![x₀, x₁] ![y₀, y₁] ↔ y₀ + y₁ ≤ x₀ + x₁ ∧ min y₀ y₁ ≤ min x₀ x₁ := by
  rw [weak_iff_levels fun _ _ => one_pos]
  have e : (∀ j ∈ (univ : Finset (Fin 2)), ∑ i, 1 * min (![y₀, y₁] i) (![y₀, y₁] j) ≤ ∑ i, 1 * min (![x₀, x₁] i) (![y₀, y₁] j)) ↔
      (y₀ + min y₁ y₀ ≤ min x₀ y₀ + min x₁ y₀) ∧ min y₀ y₁ + y₁ ≤ min x₀ y₁ + min x₁ y₁ := by
    constructor
    · intro h
      have h0 := h 0 (mem_univ _); have h1 := h 1 (mem_univ _)
      simp [Fin.sum_univ_two] at h0 h1
      exact ⟨h0, h1⟩
    · rintro ⟨h0, h1⟩ j _
      fin_cases j <;> simp [Fin.sum_univ_two]
      · exact h0
      · exact h1
  rw [e]
  constructor
  · rintro ⟨h0, h1⟩
    rcases le_total y₀ y₁ with h | h <;> rcases le_total x₀ x₁ with h' | h' <;> simp only [min_def] at h0 h1 ⊢ <;>
      constructor <;> split_ifs at * <;> linarith
  · rintro ⟨h0, h1⟩
    rcases le_total y₀ y₁ with h | h <;> rcases le_total x₀ x₁ with h' | h' <;> simp only [min_def] at h0 h1 ⊢ <;>
      constructor <;> split_ifs at * <;> linarith

theorem support_not_weak {b z g c : ℝ} (h : g < c) : ¬ Weak univ (fun _ : Fin 2 => 1) ![b + g, z - c] ![b, z] := by
  rw [pair_weak_iff]; rintro ⟨h1, -⟩; linarith

theorem guardian_weak_iff {b z g c : ℝ} (h : g ≤ c) : Weak univ (fun _ : Fin 2 => 1) ![b, z] ![b + g, z - c] ↔ min (b + g) (z - c) ≤ min b z := by
  rw [pair_weak_iff]; exact and_iff_right (by linarith)

example : Weak univ (fun _ : Fin 2 => 1) ![5, 7] ![6, 3] ∧ ¬ Weak univ (fun _ : Fin 2 => 1) ![2, 12] ![3, 10] ∧
    ¬ Weak univ (fun _ : Fin 2 => 1) ![3, 10] ![2, 12] := by
  rw [pair_weak_iff, pair_weak_iff, pair_weak_iff]; norm_num

example : ¬ Weak univ (fun _ : Fin 2 => 1) ![5 + 1, 7 - 4] ![5, 7] := support_not_weak (by norm_num)

example : Weak univ (fun _ : Fin 2 => 1) ![5, 7] ![5 + 1, 7 - 4] := (guardian_weak_iff (by norm_num)).2 (by norm_num)

section Support

variable {s u c g r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hc : 0 < c) (hg : 0 < g) (hu : u < s)
include hr hr1 hc hg hu

theorem duty_weak_iff : Weak univ ![1, r] ![s - c, u + g] ![s, u] ↔ c ≤ r * min g (s - u) := by
  rw [weak_iff_levels fun i _ => by fin_cases i; exacts [one_pos, hr]]
  constructor
  · intro h
    have h0 := h 0 (mem_univ _)
    simp [Fin.sum_univ_two] at h0
    rw [min_eq_left hu.le, min_eq_left (by linarith : s - c ≤ s)] at h0
    have e : min (u + g) s = u + min g (s - u) := by rw [← min_add_add_left]; congr 1; ring
    rw [e] at h0; linarith
  · intro h j _
    have h1 : c ≤ s - u := h.trans ((mul_le_of_le_one_left (le_min hg.le (sub_pos.2 hu).le) hr1).trans (min_le_right _ _))
    fin_cases j <;> simp [Fin.sum_univ_two]
    · rw [min_eq_left hu.le, min_eq_left (by linarith : s - c ≤ s)]
      have e : min (u + g) s = u + min g (s - u) := by rw [← min_add_add_left]; congr 1; ring
      rw [e]; linarith
    · rw [min_eq_right hu.le, min_eq_right (by linarith : u ≤ s - c), min_eq_right (by linarith : u ≤ u + g)]

omit hu in

theorem none_weak_iff : Weak univ ![1, r] ![s, u] ![s - c, u + g] ↔ s - c ≤ u ∧ r * g ≤ c := by
  rw [weak_iff_levels fun i _ => by fin_cases i; exacts [one_pos, hr]]
  constructor
  · intro h
    have h0 := h 0 (mem_univ _)
    have h1 := h 1 (mem_univ _)
    simp [Fin.sum_univ_two] at h0 h1
    have k1 : s - c ≤ u := by
      by_contra hn
      push Not at hn
      rw [min_eq_right (by linarith : s - c ≤ s), min_eq_left hn.le] at h0
      have h2 := le_of_mul_le_mul_left (by linarith : r * min (u + g) (s - c) ≤ r * u) hr
      rcases min_le_iff.1 h2 with h3 | h3 <;> linarith
    refine ⟨k1, ?_⟩
    rw [min_eq_left (by linarith : s - c ≤ u + g), min_eq_left (by linarith : u ≤ u + g)] at h1
    have := min_le_left s (u + g)
    linarith
  · rintro ⟨k1, k2⟩ j _
    fin_cases j <;> simp [Fin.sum_univ_two]
    · rw [min_eq_right (by linarith : s - c ≤ s), min_eq_right (by linarith : s - c ≤ u + g), min_eq_right k1]
    · rw [min_eq_left (by linarith : s - c ≤ u + g), min_eq_left (by linarith : u ≤ u + g)]
      have h1 : r * g ≤ g := mul_le_of_le_one_left hg.le hr1
      have h2 : s - c + r * g ≤ min s (u + g) := le_min (by linarith) (by linarith)
      linarith

end Support

example : Weak univ ![1, 1] ![10 - 3, 4 + 5] ![10, 4] ∧ Weak univ ![1, 1] ![10, 4] ![10 - 7, 4 + 1] ∧
    ¬ Weak univ ![1, 1] ![10 - 7, 4 + 9] ![10, 4] ∧ ¬ Weak univ ![1, 1] ![10, 4] ![10 - 7, 4 + 9] := by
  refine ⟨(duty_weak_iff ?_ ?_ ?_ ?_ ?_).2 ?_, (none_weak_iff ?_ ?_ ?_ ?_).2 ?_, fun h => ?_, fun h => ?_⟩
  all_goals try norm_num
  · have := (duty_weak_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1 h; norm_num at this
  · have := (none_weak_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1 h; norm_num at this

example : Weak univ ![1, 1 / 4] ![10 - 1, 4 + 5] ![10, 4] ∧ ¬ Weak univ ![1, 1 / 4] ![10, 4] ![10 - 7, 4 + 40] := by
  refine ⟨(duty_weak_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num), fun h => ?_⟩
  have := ((none_weak_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1 h).2
  norm_num at this

theorem custody_weak_iff {m k c x : ℝ} (hx : 0 < x) :
    Weak univ (fun _ : Fin 3 => 1) ![m + 2 * x, m, k + c] ![m + x, m + x, k] ↔ x ≤ c ∧ k ≤ m := by
  rw [weak_iff_levels fun _ _ => one_pos]
  constructor
  · intro h
    have h0 := h 0 (mem_univ _)
    simp [Fin.sum_univ_three] at h0
    rw [min_eq_right (by linarith : m + x ≤ m + 2 * x), min_eq_left (by linarith : m ≤ m + x)] at h0
    have a1 := min_le_left (k + c) (m + x)
    have a2 := min_le_right (k + c) (m + x)
    rcases le_total k (m + x) with h1 | h1
    · rw [min_eq_left h1] at h0
      constructor <;> linarith
    · rw [min_eq_right h1] at h0
      linarith
  · rintro ⟨h1, h2⟩ j _
    have key : ∀ z, min (m + x) z + min (m + x) z + min k z ≤ min (m + 2 * x) z + min m z + min (k + c) z := fun z => by
      have b1 : k + x ≤ k + c := by linarith
      rcases le_total z k with hz | hz
      · rw [min_eq_right (by linarith : z ≤ m + x), min_eq_right hz, min_eq_right (by linarith : z ≤ m + 2 * x), min_eq_right (by linarith : z ≤ m),
          min_eq_right (by linarith : z ≤ k + c)]
      rw [min_eq_left hz]
      rcases le_total z m with hm | hm
      · rw [min_eq_right (by linarith : z ≤ m + x), min_eq_right (by linarith : z ≤ m + 2 * x), min_eq_right hm]
        have : k ≤ min (k + c) z := le_min (by linarith) hz
        linarith
      rw [min_eq_left hm]
      rcases le_total z (m + x) with hq | hq
      · rw [min_eq_right hq, min_eq_right (by linarith : z ≤ m + 2 * x)]
        have : z - m + k ≤ min (k + c) z := le_min (by linarith) (by linarith)
        linarith
      rw [min_eq_left hq]
      have e1 : min (m + 2 * x) z = z - max (z - (m + 2 * x)) 0 := by
        rcases le_total z (m + 2 * x) with h | h
        · rw [min_eq_right h, max_eq_right (by linarith)]; ring
        · rw [min_eq_left h, max_eq_left (by linarith)]; ring
      have : k + x ≤ min (k + c) z := le_min (by linarith) (by linarith)
      have : m + x ≤ min (m + 2 * x) z := le_min (by linarith) hq
      linarith
    fin_cases j <;> simp [Fin.sum_univ_three]
    · have := key (m + x); rw [min_self] at this; linarith
    · have := key (m + x); rw [min_self] at this; linarith
    · have := key k; rw [min_self] at this; linarith

example : Weak univ (fun _ : Fin 3 => 1) ![5 + 2 * 2, 5, 3 + 3] ![5 + 2, 5 + 2, 3] := (custody_weak_iff (by norm_num)).2 (by norm_num)

theorem claim_weak_iff {p k c x m : ℝ} (hx : 0 ≤ x) (hm : 0 < m) :
    Weak univ (fun _ : Fin 3 => 1) ![p + x, p, k + c] ![p, p + x + m, k] ↔ m ≤ c ∧ k ≤ p + x := by
  rw [weak_iff_levels fun _ _ => one_pos]
  constructor
  · intro h
    have h1 := h 1 (mem_univ _)
    simp [Fin.sum_univ_three] at h1
    rw [min_eq_left (by linarith : p ≤ p + x + m), min_eq_left (by linarith : p + x ≤ p + x + m)] at h1
    have a1 := min_le_left (k + c) (p + x + m)
    have a2 := min_le_right (k + c) (p + x + m)
    rcases le_total k (p + x + m) with h2 | h2
    · rw [min_eq_left h2] at h1
      constructor <;> linarith
    · rw [min_eq_right h2] at h1
      linarith
  · rintro ⟨h1, h2⟩ j _
    have key : ∀ z, min p z + min (p + x + m) z + min k z ≤ min (p + x) z + min p z + min (k + c) z := fun z => by
      have : min (p + x + m) z + min k z ≤ min (p + x) z + min (k + c) z := by
        simp only [min_def]; split_ifs <;> linarith
      linarith
    fin_cases j <;> simp [Fin.sum_univ_three]
    · have := key p; rw [min_self] at this; linarith
    · have := key (p + x + m); rw [min_self] at this; linarith
    · have := key k; rw [min_self] at this; linarith

example : Weak univ (fun _ : Fin 3 => 1) ![5 + 2, 5, 4 + 1] ![5, 5 + 2 + 1, 4] := (claim_weak_iff (by norm_num) (by norm_num)).2 (by norm_num)

section Protect

variable {σ : Type*} {St : Finset σ} {p : σ → ℝ} {E F : σ → Prop} [DecidablePred E] [DecidablePred F] {a D H : ℝ}

theorem protect_weak_iff (hp : ∀ s ∈ St, 0 < p s) (hH : 0 ≤ H) (hD : 0 < D) (some : ∃ s ∈ St, E s) :
    Weak St p (fun s => a - if E s then D else 0) (fun s => a - if F s then H else 0) ↔
      D ≤ H ∧ D * (∑ s ∈ St, if E s then p s else 0) ≤ H * ∑ s ∈ St, if F s then p s else 0 := by
  obtain ⟨s, hs, h⟩ := some
  exact two_weak_iff (fun s hs => (hp s hs).le) hH hD ⟨s, hs, hp s hs, h⟩

theorem protect_sup (hp : ∀ s ∈ St, 0 < p s) (hH : 0 ≤ H) (hD : 0 < D) (some : ∃ s ∈ St, E s) (hDH : D ≤ H)
    (less : D * (∑ s ∈ St, if E s then p s else 0) < H * ∑ s ∈ St, if F s then p s else 0) :
    Sup St p (fun s => a - if E s then D else 0) (fun s => a - if F s then H else 0) := by
  obtain ⟨s, hs, h⟩ := some
  exact (two_sup_iff (fun s hs => (hp s hs).le) hH hD ⟨s, hs, hp s hs, h⟩).2 ⟨⟨hDH, less.le⟩, Or.inr less⟩

end Protect

example : Sup (univ : Finset (Fin 10)) (fun _ => 1 / 10) (fun s => 20 - if s = 0 then 4 else 0) fun s => 20 - if s.val < 3 then 5 else 0 := by
  refine protect_sup (E := fun s : Fin 10 => s = 0) (F := fun s : Fin 10 => s.val < 3) (fun _ _ => by norm_num) (by norm_num) (by norm_num) ⟨0, mem_univ _, rfl⟩ (by norm_num) ?_
  simp [Fin.sum_univ_succ]; norm_num

end Lex.CareAndSupport
