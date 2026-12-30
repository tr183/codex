import Lex.AdmittedPriors
import Lex.BareExchange
import Lex.GoodsAndPain

namespace Lex.OneRival

open Finset Filter Contract FiniteLots AdmittedPriors GoodsAndPain
open Lex.Checks.TwoOffices (world)

theorem agreed_iff {W : World} {C : Contract W} {Θ : Type*} [DecidableEq Θ] {A : Finset Θ} {p : Θ → C.State → ℝ} {l l' : C.Law} (S : Finset W.Being)
    (hS : ∀ s b, b ∉ S → C.welfare l' s b = C.welfare l s b) : SuperiorEveryPrior C A p l' l ↔ AdmittedPriors.Beats C A p l' l :=
  (beats_iff_everyPrior C (settled_of_finite_diff C A p S hS)).symm

noncomputable def lev (l : Fin 3) (s : Fin 2) : ℝ := ![![5 / 4, 5 / 4], ![2, 0], ![0, 2]] l s

noncomputable abbrev D : Table (Fin 3) 0 where
  pr := fun _ => 1 / 2
  pr_pos := fun _ => by norm_num
  g := fun l s _ => lev l s
  g_nonneg := fun l s _ => by fin_cases l <;> fin_cases s <;> norm_num [lev]
  p := fun _ _ _ => 0
  p_nonneg := fun _ _ _ => le_rfl
  fr := fun _ _ => True

noncomputable abbrev con : Contract world := GoodsAndPain.mk D

noncomputable def acc (θ s : Fin 2) : ℝ := if s = θ then 1 else 0

theorem value_eq (p : Fin 2 → ℝ) (T : ℕ) (φ : ℝ → ℝ) (l : Fin 3) : AdmittedPriors.valueP con p T φ l = 5 * (p 0 * φ (lev l 0) + p 1 * φ (lev l 1)) := by
  unfold AdmittedPriors.valueP
  rw [Checks.TwoOffices.upto_eq T]
  change ∑ s : Fin 2, ∑ b : Fin 5, p s * 1 * φ (lev l s - 0) = _
  rw [Fin.sum_univ_two]
  simp only [sub_zero, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

theorem each_has_one : AdmittedPriors.Beats con {0} acc 1 0 ∧ AdmittedPriors.Beats con {1} acc 2 0 := by
  have h : ∀ θ : Fin 2, ∀ l : Fin 3, lev l θ = 2 → AdmittedPriors.Beats con {θ} acc l 0 := fun θ l hl => by
    have e : ∀ T φ (m : Fin 3), AdmittedPriors.valueP con (acc θ) T φ m = 5 * φ (lev m θ) := fun T φ m => by
      rw [value_eq]; fin_cases θ <;> simp [acc]
    have h0 : lev 0 θ = 5 / 4 := by fin_cases θ <;> norm_num [lev]
    refine ⟨Eventually.of_forall fun T θ' hθ φ hφ => ?_, θ, mem_singleton_self _, id, chooser_id, Eventually.of_forall fun T => ?_⟩
    · rw [mem_singleton.1 hθ, e, e, hl, h0]
      linarith [hφ.1 (show (5 / 4 : ℝ) ≤ 2 by norm_num)]
    · rw [e, e, hl, h0]; norm_num
  exact ⟨h 0 1 (by norm_num [lev]), h 1 2 (by norm_num [lev])⟩

theorem no_one_rival (l : Fin 3) : ¬ AdmittedPriors.Beats con univ acc l 0 := by
  rintro ⟨h, θ, -, φ, hφ, h2⟩
  obtain ⟨T, h1, h3⟩ := (h.and h2).exists
  fin_cases l
  · exact absurd h3 (lt_irrefl _)
  · have := h1 1 (mem_univ _) id chooser_id
    rw [value_eq, value_eq] at this
    norm_num [acc, lev] at this
  · have := h1 0 (mem_univ _) id chooser_id
    rw [value_eq, value_eq] at this
    norm_num [acc, lev] at this

theorem someone_keeps (T : ℕ) (l : Fin 3) (hl : l ≠ 0) :
    AdmittedPriors.valueP con (mix con univ acc fun _ => 1 / 2) T id l < AdmittedPriors.valueP con (mix con univ acc fun _ => 1 / 2) T id 0 := by
  rw [value_eq, value_eq]
  unfold mix
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  fin_cases l
  · exact absurd rfl hl
  all_goals norm_num [acc, lev]

noncomputable def L : Fin 2 → Fin 6 → ℝ := ![![1, 1, 1, 1, 1, 0], ![2, 2, 2, 1, 1, 0]]
noncomputable def A : Fin 2 → Fin 6 → ℝ := ![![1, 1, 1, 1, 1, 1], ![1, 1, 1, 1, 1, 1]]
noncomputable def B : Fin 2 → Fin 6 → ℝ := ![![2, 2, 2, 0, 0, 0], ![2, 2, 2, 1, 1, 1]]

noncomputable def worth (φ : ℝ → ℝ) (x : Fin 6 → ℝ) : ℝ := ∑ b, φ (x b)

theorem worth_eq (φ : ℝ → ℝ) : (worth φ (L 0) = 5 * φ 1 + φ 0 ∧ worth φ (L 1) = 3 * φ 2 + 2 * φ 1 + φ 0) ∧ (worth φ (A 0) = 6 * φ 1 ∧ worth φ (A 1) = 6 * φ 1) ∧
    worth φ (B 0) = 3 * φ 2 + 3 * φ 0 ∧ worth φ (B 1) = 3 * φ 2 + 3 * φ 1 := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> · simp only [worth, L, A, B, Fin.sum_univ_six]; simp; ring

theorem each_prefers_one_strictly {φ : ℝ → ℝ} (hφ : Chooser φ) (h01 : φ 0 < φ 1) (π : ℝ) :
    π * worth φ (L 0) + (1 - π) * worth φ (L 1) < π * worth φ (A 0) + (1 - π) * worth φ (A 1) ∨
      π * worth φ (L 0) + (1 - π) * worth φ (L 1) < π * worth φ (B 0) + (1 - π) * worth φ (B 1) := by
  obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩, e5, e6⟩ := worth_eq φ
  rw [e1, e2, e3, e4, e5, e6]
  have hy : 0 ≤ φ 2 - φ 1 := sub_nonneg.2 (hφ.1 (by norm_num))
  have hc : 1 / 2 * φ 0 + 1 / 2 * φ 2 ≤ φ 1 := by
    have := hφ.2.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at this
    norm_num at this ⊢
    linarith
  by_contra h
  push Not at h
  obtain ⟨h2, h3⟩ := h
  set x := φ 1 - φ 0 with hx
  set y := φ 2 - φ 1 with hyd
  have hyx : 0 ≤ x - y := by rw [hx, hyd]; linarith
  have a1 : x ≤ 3 * ((1 - π) * y) := by nlinarith
  have a2 : x ≤ 3 * (π * (x - y)) := by nlinarith
  have hx0 : 0 < x := by linarith
  have a3 : x * x ≤ (3 * ((1 - π) * y)) * (3 * (π * (x - y))) := mul_le_mul a1 a2 hx0.le (hx0.le.trans a1)
  have a4 : (1 - π) * π ≤ 1 / 4 := by nlinarith [sq_nonneg (π - 1 / 2)]
  have a5 : y * (x - y) ≤ x * x / 4 := by nlinarith [sq_nonneg (y - x / 2)]
  have a6 : ((1 - π) * π) * (y * (x - y)) ≤ 1 / 4 * (x * x / 4) := mul_le_mul a4 a5 (mul_nonneg hy hyx) (by norm_num)
  nlinarith [mul_pos hx0 hx0]

theorem each_prefers_one {φ : ℝ → ℝ} (hφ : Chooser φ) (π : ℝ) :
    π * worth φ (L 0) + (1 - π) * worth φ (L 1) ≤ π * worth φ (A 0) + (1 - π) * worth φ (A 1) ∨
      π * worth φ (L 0) + (1 - π) * worth φ (L 1) ≤ π * worth φ (B 0) + (1 - π) * worth φ (B 1) := by
  obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩, e5, e6⟩ := worth_eq φ
  rw [e1, e2, e3, e4, e5, e6]
  have hy : 0 ≤ φ 2 - φ 1 := sub_nonneg.2 (hφ.1 (by norm_num))
  have hc : 1 / 2 * φ 0 + 1 / 2 * φ 2 ≤ φ 1 := by
    have := hφ.2.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at this
    norm_num at this ⊢
    linarith
  by_contra h
  push Not at h
  obtain ⟨h2, h3⟩ := h

  set x := φ 1 - φ 0 with hx
  set y := φ 2 - φ 1 with hyd
  have hyx : 0 ≤ x - y := by rw [hx, hyd]; linarith
  have a1 : x < 3 * ((1 - π) * y) := by nlinarith
  have a2 : x < 3 * (π * (x - y)) := by nlinarith
  have hx0 : 0 ≤ x := by linarith
  have a3 : x * x < (3 * ((1 - π) * y)) * (3 * (π * (x - y))) := mul_lt_mul'' a1 a2 hx0 hx0
  have a4 : (1 - π) * π ≤ 1 / 4 := by nlinarith [sq_nonneg (π - 1 / 2)]
  have a5 : y * (x - y) ≤ x * x / 4 := by nlinarith [sq_nonneg (y - x / 2)]
  have a6 : ((1 - π) * π) * (y * (x - y)) ≤ 1 / 4 * (x * x / 4) := mul_le_mul a4 a5 (mul_nonneg hy hyx) (by norm_num)
  nlinarith [mul_nonneg hx0 hx0]

theorem no_common_lot (t : ℝ) : ∃ θ φ, Chooser φ ∧ t * worth φ (A θ) + (1 - t) * worth φ (B θ) < worth φ (L θ) := by
  rcases le_or_gt (1 / 2) t with h | h
  · refine ⟨1, id, chooser_id, ?_⟩
    obtain ⟨⟨-, e2⟩, ⟨-, e4⟩, -, e6⟩ := worth_eq id
    rw [e2, e4, e6]
    simp only [id]
    linarith
  · refine ⟨0, _, chooser_min 1, ?_⟩
    obtain ⟨⟨e1, -⟩, ⟨e3, -⟩, e5, -⟩ := worth_eq fun x => min x 1
    rw [e1, e3, e5]
    norm_num
    linarith

section Ties

variable {W : World} {C : Contract W} {l l' : C.Law} {x y : W.Being} {a b a' b' : ℝ}

theorem tie_decided [Nonempty C.State] (hxy : x ≠ y) (hch : C.chance x = C.chance y) (h1 : ∀ s, C.welfare l s x = a) (h2 : ∀ s, C.welfare l s y = b) (h3 : ∀ s, C.welfare l' s x = a') (h4 : ∀ s, C.welfare l' s y = b')
    (hrest : ∀ s c, c ≠ x → c ≠ y → C.welfare l s c = C.welfare l' s c) (tie : a + b = a' + b') :
    (min a b < min a' b' → C.Superior l' l) ∧ (min a' b' < min a b → C.Superior l l') := by
  obtain ⟨s⟩ := ‹Nonempty C.State›
  refine ⟨fun h => BareExchange.pairP_superior hxy hch (fun s => ?_) (fun s => ?_) (fun s c hx hy => (hrest s c hx hy).le) ⟨s, Or.inl ?_⟩,
    fun h => BareExchange.pairP_superior hxy hch (fun s => ?_) (fun s => ?_) (fun s c hx hy => (hrest s c hx hy).ge) ⟨s, Or.inl ?_⟩⟩ <;>
  first | (rw [h1, h2, h3, h4]; exact h.le) | (rw [h1, h2, h3, h4]; exact h) | (rw [h1, h2, h3, h4]; exact tie.le) | (rw [h1, h2, h3, h4]; exact tie.ge)

theorem tie_open_iff [Nonempty C.State] (hxy : x ≠ y) (hch : C.chance x = C.chance y) (h1 : ∀ s, C.welfare l s x = a) (h2 : ∀ s, C.welfare l s y = b) (h3 : ∀ s, C.welfare l' s x = a') (h4 : ∀ s, C.welfare l' s y = b')
    (hrest : ∀ s c, c ≠ x → c ≠ y → C.welfare l s c = C.welfare l' s c) (tie : a + b = a' + b') :
    (¬ C.Superior l' l ∧ ¬ C.Superior l l') ↔ (a = a' ∧ b = b') ∨ (a = b' ∧ b = a') := by
  obtain ⟨hd1, hd2⟩ := tie_decided hxy hch h1 h2 h3 h4 hrest tie
  have hne : C.states.Nonempty := by obtain ⟨s⟩ := ‹Nonempty C.State›; exact ⟨s, C.mem_states s⟩
  constructor
  · rintro ⟨n1, n2⟩
    have hm : min a b = min a' b' := le_antisymm (not_lt.1 fun h => n2 (hd2 h)) (not_lt.1 fun h => n1 (hd1 h))
    rcases min_cases a b with ⟨e, _⟩ | ⟨e, _⟩ <;> rcases min_cases a' b' with ⟨e', _⟩ | ⟨e', _⟩ <;> rw [e, e'] at hm
    · exact Or.inl ⟨hm, by linarith⟩
    · exact Or.inr ⟨hm, by linarith⟩
    · exact Or.inr ⟨by linarith, hm⟩
    · exact Or.inl ⟨by linarith, hm⟩
  · intro h
    have hm : min a b = min a' b' := by
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact min_comm _ _
    have p1 : C.Prefers l' l := (BareExchange.pair_exact hxy hch hne h1 h2 h3 h4 hrest).2 ⟨hm.le, tie.le⟩
    have p2 : C.Prefers l l' := (BareExchange.pair_exact hxy hch hne h3 h4 h1 h2 fun s c hx hy => (hrest s c hx hy).symm).2 ⟨hm.ge, tie.ge⟩
    exact ⟨fun h => not_prefers_of_superior h p2, fun h => not_prefers_of_superior h p1⟩

end Ties

noncomputable def side (l : Bool) (s : Fin 2) (b : Fin 5) : ℝ :=
  if b = 0 then (if l = true then ![2, 5] s else ![4, 1] s) else if b = 1 then (if l = true then ![2, 5] s else ![4, 5] s) else 0

noncomputable abbrev E : Table Bool 0 where
  pr := fun _ => 1 / 2
  pr_pos := fun _ => by norm_num
  g := side
  g_nonneg := fun l s b => by unfold side; fin_cases s <;> split_ifs <;> norm_num
  p := fun _ _ _ => 0
  p_nonneg := fun _ _ _ => le_rfl
  fr := fun _ _ => True

theorem tie_varying : ∑ s : Fin 2, ∑ b : Fin 5, side true s b = ∑ s : Fin 2, ∑ b : Fin 5, side false s b ∧ ¬ (GoodsAndPain.mk E).Superior true false ∧ ¬ (GoodsAndPain.mk E).Superior false true := by
  refine ⟨by simp only [Fin.sum_univ_two, Fin.sum_univ_five]; norm_num [side], fun h => ?_, fun h => ?_⟩
  · have := ((superior_iff E true false).1 h).1 _ (chooser_min 4)
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two] at this
    simp only [Fin.sum_univ_five] at this
    norm_num [side] at this
  · have := ((superior_iff E false true).1 h).1 _ (chooser_min 2)
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two] at this
    simp only [Fin.sum_univ_five] at this
    norm_num [side] at this

noncomputable abbrev E3 : Table Bool 0 where
  pr := fun _ => 1 / 2
  pr_pos := fun _ => by norm_num
  g := fun l _ => if l = true then ![2, 2, 2, 6, 0] else ![7 / 2, 7 / 2, 7 / 2, 3 / 2, 0]
  g_nonneg := fun l s b => by cases l <;> fin_cases b <;> norm_num
  p := fun _ _ _ => 0
  p_nonneg := fun _ _ _ => le_rfl
  fr := fun _ _ => True

theorem three_against_one : ∑ b : Fin 5, E3.g true 0 b = ∑ b : Fin 5, E3.g false 0 b ∧ ¬ (GoodsAndPain.mk E3).Superior true false ∧ ¬ (GoodsAndPain.mk E3).Superior false true := by
  refine ⟨by simp only [Fin.sum_univ_five]; norm_num, fun h => ?_, fun h => ?_⟩
  · have := ((superior_iff E3 true false).1 h).1 _ (chooser_min (7 / 2))
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two] at this
    simp only [Fin.sum_univ_five] at this
    norm_num at this
  · have := ((superior_iff E3 false true).1 h).1 _ (chooser_min 2)
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two] at this
    simp only [Fin.sum_univ_five] at this
    norm_num at this

end Lex.OneRival
