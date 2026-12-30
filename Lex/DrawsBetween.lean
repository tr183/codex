import Lex.CoreOD
import Lex.ExchangeMoves

namespace Lex.DrawsBetween

open Finset FiniteLots ExchangeMoves MinCascade

variable {ι : Type*} {P : Finset ι} {w x y : ι → ℝ} {q : ℝ}

def lev (x y : ι → ℝ) (q : ℝ) (i : ι) : ℝ := (1 - q) * x i + q * y i

theorem lev_zero : lev x y 0 = x := by funext i; simp [lev]
theorem lev_one : lev x y 1 = y := by funext i; simp [lev]

theorem none_of_total (hq : 0 < q) (h : ∑ i ∈ P, w i * y i < ∑ i ∈ P, w i * x i) : ¬ Weak P w (lev x y q) x := fun hw => by
  have h1 := hw.mean
  have e : ∑ i ∈ P, w i * lev x y q i = (1 - q) * ∑ i ∈ P, w i * x i + q * ∑ i ∈ P, w i * y i := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by unfold lev; ring
  rw [e] at h1
  nlinarith

theorem none_of_lowest (hq : 0 < q) (hw : ∀ i ∈ P, 0 ≤ w i) {j : ι} (hj : j ∈ P) (hwj : 0 < w j) (hl : y j < x j) (hg : ∀ i ∈ P, x i < y i → x j ≤ x i) :
    ¬ Weak P w (lev x y q) x := fun h => by
  have h1 := weak_iff_caps.1 h (x j)
  refine absurd h1 (not_le.2 (sum_lt_sum (fun i hi => mul_le_mul_of_nonneg_left ?_ (hw i hi)) ⟨j, hj, mul_lt_mul_of_pos_left ?_ hwj⟩))
  · rcases lt_or_ge (x i) (y i) with hi' | hi'
    · rw [min_eq_right (hg i hi hi')]; exact min_le_right _ _
    · exact min_le_min_right _ (by unfold lev; nlinarith)
  · rw [min_self]; exact lt_of_le_of_lt (min_le_left _ _) (by unfold lev; nlinarith)

theorem draw_better_iff {p m h l a g : ℝ} (hp : 0 < p) (hm : 0 < m) (ha : 0 < a) (hg : 0 < g) :
    (∃ q, 0 < q ∧ q ≤ 1 ∧ Weak univ ![p, m] (lev ![h, l] ![h - a, l + g] q) ![h, l]) ↔ l < h ∧ p * a ≤ m * g := by
  have hw : ∀ i ∈ (univ : Finset (Fin 2)), 0 ≤ ![p, m] i := fun i _ => by fin_cases i <;> simp [hp.le, hm.le]
  constructor
  · rintro ⟨q, h0, _, hW⟩
    constructor
    · by_contra hc
      refine none_of_lowest h0 hw (mem_univ 0) hp (by simp [ha]) (fun i _ hi => ?_) hW
      fin_cases i
      · exact le_rfl
      · simpa using hc
    · by_contra hc
      exact none_of_total h0 (by simp [Fin.sum_univ_two]; nlinarith) hW
  · rintro ⟨h1, h2⟩
    have hag : 0 < a + g := by linarith
    refine ⟨min 1 ((h - l) / (a + g)), lt_min one_pos (div_pos (by linarith) hag), min_le_left _ _, ?_⟩
    set q := min 1 ((h - l) / (a + g)) with hq
    have hq0 : 0 < q := lt_min one_pos (div_pos (by linarith) hag)
    have hq2 : q * (a + g) ≤ h - l := (le_div_iff₀ hag).1 (min_le_right _ _)
    have e0 : lev ![h, l] ![h - a, l + g] q 0 = h - q * a := by simp [lev]; ring
    have e1 : lev ![h, l] ![h - a, l + g] q 1 = l + q * g := by simp [lev]; ring
    refine exchange_weak hw (fun i _ j _ hi hj => ?_) ?_
    · have hqa := mul_pos hq0 ha; have hqg := mul_pos hq0 hg
      fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, e0, e1, Matrix.cons_val_zero, Matrix.cons_val_one] at hi hj ⊢ <;> constructor <;> nlinarith
    · simp only [Fin.sum_univ_two, e0, e1, Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [mul_le_mul_of_nonneg_left h2 hq0.le]

def Suffering (P : Finset ι) (w x y : ι → ℝ) (σ : ℝ → ι → ℝ) (S : Set ℝ) (q : ℝ) : Prop := ∀ q' ∈ S, Sup P w (σ q') (σ q) → Weak P w (lev x y q) (lev x y q')

theorem kept_eq {σ : ℝ → ι → ℝ} {S : Set ℝ} {Fl : ℝ → Prop} (hw : ∀ i ∈ P, 0 ≤ w i) (h0 : (0 : ℝ) ∈ S) (hS : ∀ q ∈ S, 0 ≤ q) (hn : ∀ q ∈ S, 0 < q → ¬ Weak P w (lev x y q) x)
    (hσ : ∀ q ∈ S, 0 < q → (∀ i ∈ P, σ q i ≤ σ 0 i) ∧ ∃ j ∈ P, 0 < w j ∧ σ q j < σ 0 j) :
    undom [Suffering P w x y σ S, fun _ => True, fun _ => True, Fl] S = {q | q ∈ S ∧ (q = 0 ∨ Fl q ∧ ¬ Fl 0)} := by
  have hs0 : ∀ q ∈ S, 0 < q → Sup P w (σ 0) (σ q) := fun q hq hp => by
    obtain ⟨h1, j, hj, hwj, h2⟩ := hσ q hq hp
    exact sup_of_le hw h1 hj hwj h2
  have hrule : Suffering P w x y σ S 0 := fun q' hq' h => by
    rcases (hS q' hq').eq_or_lt with e | e
    · rw [← e] at h; exact absurd h not_sup_self
    · exact absurd h (hs0 q' hq' e).not_symm
  have hdraw : ∀ q ∈ S, 0 < q → ¬ Suffering P w x y σ S q := fun q hq hp h => hn q hq hp (by simpa only [lev_zero] using h 0 h0 (hs0 q hq hp))
  ext q
  constructor
  · rintro ⟨hq, hd⟩
    refine ⟨hq, ?_⟩
    rcases (hS q hq).eq_or_lt with e | e
    · exact Or.inl e.symm
    · refine Or.inr ?_
      by_contra hc
      refine hd 0 h0 ⟨fun T hT hTq => ?_, _, List.mem_cons_self, hrule, hdraw q hq e⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
      rcases hT with rfl | rfl | rfl | rfl
      exacts [hrule, trivial, trivial, by_contra fun h => hc ⟨hTq, h⟩]
  · rintro ⟨hq, h⟩
    refine ⟨hq, fun q' hq' ⟨h1, T, hT, hTq, hnT⟩ => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases h with rfl | ⟨hf, hf0⟩
    · have hz : q' = 0 := by
        rcases (hS q' hq').eq_or_lt with e | e
        · exact e.symm
        · exact absurd (h1 _ List.mem_cons_self hrule) (hdraw q' hq' e)
      rw [hz] at hTq
      exact hnT hTq
    · have hf' : Fl q' := h1 Fl (by simp) hf
      have hp' : 0 < q' := (hS q' hq').lt_of_ne fun e => hf0 (e ▸ hf')
      rcases hT with rfl | rfl | rfl | rfl
      exacts [hdraw q' hq' hp' hTq, hnT trivial, hnT trivial, hnT hf]

theorem kept_alone {σ : ℝ → ι → ℝ} {S : Set ℝ} {Fl : ℝ → Prop} (hw : ∀ i ∈ P, 0 ≤ w i) (h0 : (0 : ℝ) ∈ S) (hS : ∀ q ∈ S, 0 ≤ q) (hn : ∀ q ∈ S, 0 < q → ¬ Weak P w (lev x y q) x)
    (hσ : ∀ q ∈ S, 0 < q → (∀ i ∈ P, σ q i ≤ σ 0 i) ∧ ∃ j ∈ P, 0 < w j ∧ σ q j < σ 0 j) (hf : (∃ q ∈ S, Fl q) → Fl 0) :
    undom [Suffering P w x y σ S, fun _ => True, fun _ => True, Fl] S = {0} := by
  rw [kept_eq hw h0 hS hn hσ]
  ext q
  constructor
  · rintro ⟨hq, h | ⟨h, h'⟩⟩
    · exact h
    · exact absurd (hf ⟨q, hq, h⟩) h'
  · rintro rfl; exact ⟨h0, Or.inl rfl⟩

def Left (P : Finset ι) (w x y : ι → ℝ) : Set ℝ := {q | q ∈ Set.Icc 0 1 ∧ ∀ q' ∈ Set.Icc (0 : ℝ) 1, ¬ Sup P w (lev x y q') (lev x y q)}

theorem zero_left (hn : ∀ q, 0 < q → q ≤ 1 → ¬ Weak P w (lev x y q) x) : (0 : ℝ) ∈ Left P w x y := by
  refine ⟨by norm_num, fun q hq h => ?_⟩
  rw [lev_zero] at h
  rcases hq.1.eq_or_lt with e | e
  · rw [← e, lev_zero] at h; exact not_sup_self h
  · exact hn q e hq.2 h.1

theorem expost_iff (hq : 0 < q) : (∀ φ, Chooser φ → ∑ i ∈ P, w i * φ (x i) ≤ (1 - q) * ∑ i ∈ P, w i * φ (x i) + q * ∑ i ∈ P, w i * φ (y i)) ↔ Weak P w y x :=
  ⟨fun h φ hφ => le_of_mul_le_mul_left (by linarith [h φ hφ]) hq, fun h φ hφ => by linarith [mul_le_mul_of_nonneg_left (h φ hφ) hq.le]⟩

theorem lev_ex (q : ℝ) : lev ![(10 : ℝ), 1, 1] ![4, 3, 3] q = ![10 - 6 * q, 1 + 2 * q, 1 + 2 * q] := by
  funext i; fin_cases i <;> simp [lev] <;> ring

theorem left_ex : Left univ ![1, 1, 1] ![(10 : ℝ), 1, 1] ![4, 3, 3] = Set.Icc 0 1 := by
  ext q
  refine ⟨fun h => h.1, fun hq => ⟨hq, fun q' hq' h => ?_⟩⟩
  rw [lev_ex, lev_ex] at h
  have h1 := h.1.mean
  have h2 := weak_iff_caps.1 h.1 (1 + 2 * q)
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_mul, min_self] at h1 h2
  have h3 : q' ≤ q := by linarith
  rw [min_eq_right (by linarith [hq.2]), min_eq_right (by linarith [hq'.2, hq.2, hq'.1]), min_eq_left (by linarith)] at h2
  obtain rfl : q' = q := by linarith
  exact not_sup_self h

theorem example_both : undom [Suffering univ ![1, 1, 1] ![(10 : ℝ), 1, 1] ![4, 3, 3] (fun q => ![-q, 0, 0]) (Set.Icc 0 1), fun _ => True, fun _ => True, fun q => ∀ i, 3 ≤ lev ![(10 : ℝ), 1, 1] ![4, 3, 3] q i] (Set.Icc 0 1) = {0, 1} := by
  have hw : ∀ i ∈ (univ : Finset (Fin 3)), 0 ≤ (![1, 1, 1] : Fin 3 → ℝ) i := fun i _ => by fin_cases i <;> simp
  rw [kept_eq (S := Set.Icc 0 1) hw (by norm_num) (fun q hq => hq.1) (fun q _ hp => none_of_total hp (by simp [Fin.sum_univ_three]; norm_num)) (fun q _ hp => ⟨fun i _ => by fin_cases i <;> simp [hp.le], 0, mem_univ _, by simp, by simp [hp]⟩)]
  have h0 : ¬ ∀ i, 3 ≤ lev ![(10 : ℝ), 1, 1] ![4, 3, 3] 0 i := fun h => by have := h 1; rw [lev_ex] at this; norm_num at this
  ext q
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hq, h | ⟨h, _⟩⟩
    · exact Or.inl h
    · have := h 1
      rw [lev_ex] at this
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at this
      exact Or.inr (by linarith [hq.2])
  · rintro (rfl | rfl)
    · exact ⟨by norm_num, Or.inl rfl⟩
    · refine ⟨by norm_num, Or.inr ⟨fun i => ?_, h0⟩⟩
      rw [lev_ex]; fin_cases i <;> norm_num

theorem quarter : lev ![(3 : ℝ), 2, 2] ![1, 4, 4] (1 / 4) = ![5 / 2, 5 / 2, 5 / 2] ∧ Sup univ ![1, 1, 1] (lev ![(3 : ℝ), 2, 2] ![1, 4, 4] (1 / 4)) ![3, 2, 2] ∧ ¬ Weak univ ![1, 1, 1] ![(1 : ℝ), 4, 4] ![3, 2, 2] := by
  have e : lev ![(3 : ℝ), 2, 2] ![1, 4, 4] (1 / 4) = ![5 / 2, 5 / 2, 5 / 2] := by funext i; fin_cases i <;> norm_num [lev]
  refine ⟨e, ?_, fun h => ?_⟩
  · rw [e]
    refine exchange_sup (fun i _ => by fin_cases i <;> simp) (fun i _ j _ hi hj => ?_) (by simp [Fin.sum_univ_three]; norm_num) (Or.inl (by simp [Fin.sum_univ_three]; norm_num))
    revert hi hj
    fin_cases i <;> fin_cases j <;> norm_num
  · have := weak_iff_caps.1 h 2
    norm_num [Fin.sum_univ_three] at this

end Lex.DrawsBetween
