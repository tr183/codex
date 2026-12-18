import Mathlib

namespace Lex.VerifierChecks

open Finset

section Groups

variable {S O V β : Type*}

def Fits (B : O → S → Set V) (T : Set O) (t : O → V) (s : S) : Prop := ∀ o ∈ T, t o ∈ B o s

def Works (A : S → Set β) (B : O → S → Set V) (T : Set O) : Prop :=
  ∀ t : O → V, (∃ s, Fits B T t s) → ∃ a, ∀ s, Fits B T t s → a ∈ A s

def SeparatesGroups (A : S → Set β) (B : O → S → Set V) (T : Set O) : Prop :=
  ∀ F : Set S, F.Nonempty → (∀ a, ∃ s ∈ F, a ∉ A s) → ∃ o ∈ T, ∀ v, ∃ s ∈ F, v ∉ B o s

theorem works_iff_groups [Nonempty V] (A : S → Set β) (B : O → S → Set V) (T : Set O) :
    Works A B T ↔ SeparatesGroups A B T := by
  classical
  constructor
  · intro hw F hF hno
    by_contra hcon
    push Not at hcon
    choose! w hw' using hcon
    obtain ⟨s0, hs0⟩ := hF
    have hfit : ∀ s ∈ F, Fits B T w s := fun s hs o ho => hw' o ho s hs
    obtain ⟨a, ha⟩ := hw w ⟨s0, hfit s0 hs0⟩
    obtain ⟨s, hs, has⟩ := hno a
    exact has (ha s (hfit s hs))
  · intro hsep t ⟨s0, hs0⟩
    by_contra hcon
    push Not at hcon
    obtain ⟨o, ho, hv⟩ := hsep {s | Fits B T t s} ⟨s0, hs0⟩ (fun a => by
      obtain ⟨s, hs, has⟩ := hcon a
      exact ⟨s, hs, has⟩)
    obtain ⟨s, hs, hts⟩ := hv (t o)
    exact hts (hs o ho)

end Groups

section Discretion

variable {n m : ℕ}

def cnt (v : Fin m → Option (Fin n)) (j : Fin n) : ℕ := (univ.filter fun i => v i = some j).card

def lost (v : Fin m → Option (Fin n)) : ℕ := (univ.filter fun i => v i = none).card

def Possible (f e : ℕ) (v : Fin m → Option (Fin n)) (j : Fin n) : Prop := cnt v j ≤ f ∧ lost v ≤ e

def DWorks (n f e m : ℕ) : Prop :=
  ∀ v : Fin m → Option (Fin n), (∃ j, Possible f e v j) → ∃ a, ¬ Possible f e v a

theorem sum_cnt (v : Fin m → Option (Fin n)) : lost v + ∑ j, cnt v j = m := by
  classical
  have h := (Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (Fin m))) (t := (univ : Finset (Option (Fin n))))
    (f := v) (fun i _ => Finset.mem_univ _))
  rw [Fintype.sum_option] at h
  simp only [Finset.card_univ, Fintype.card_fin] at h
  unfold lost cnt
  exact h.symm

theorem dworks_of_le {f e : ℕ} (h : n * f + e + 1 ≤ m) : DWorks n f e m := by
  intro v ⟨j, hj⟩
  by_contra hcon
  push Not at hcon
  have hall : ∀ a, cnt v a ≤ f := fun a => (hcon a).1
  have hs : ∑ a, cnt v a ≤ n * f := by
    calc ∑ a, cnt v a ≤ ∑ _a : Fin n, f := Finset.sum_le_sum fun a _ => hall a
      _ = n * f := by simp
  have := sum_cnt v
  have := hj.2
  omega

def spread (n f e m : ℕ) (hm : m ≤ n * f + e) (hf : 0 < f) : Fin m → Option (Fin n) := fun i =>
  if h : i.val < e then none else some ⟨(i.val - e) / f, by
    have : i.val - e < n * f := by omega
    exact (Nat.div_lt_iff_lt_mul hf).2 (by rw [mul_comm] at this; simpa [mul_comm] using this)⟩

theorem spread_cnt {f e : ℕ} (hm : m ≤ n * f + e) (hf : 0 < f) (j : Fin n) :
    cnt (spread n f e m hm hf) j ≤ f := by
  classical
  unfold cnt
  have : (univ.filter fun i : Fin m => spread n f e m hm hf i = some j).card ≤ (univ : Finset (Fin f)).card := by
    refine Finset.card_le_card_of_injOn (fun i => ⟨(i.val - e) % f, Nat.mod_lt _ hf⟩) (fun _ _ => mem_univ _) ?_
    intro x hx y hy hxy
    rw [Finset.mem_coe, Finset.mem_filter] at hx hy
    have hx2 := hx.2
    have hy2 := hy.2
    unfold spread at hx2 hy2
    by_cases h1 : x.val < e
    · simp [h1] at hx2
    by_cases h2 : y.val < e
    · simp [h2] at hy2
    simp only [h1, h2, dite_false, Option.some.injEq] at hx2 hy2
    have ex := congrArg Fin.val hx2
    have ey := congrArg Fin.val hy2
    have exy := congrArg Fin.val hxy
    simp only at ex ey exy
    apply Fin.ext
    have e1 := Nat.div_add_mod (x.val - e) f
    have e2 := Nat.div_add_mod (y.val - e) f
    rw [ex, exy] at e1
    rw [ey] at e2
    omega
  simpa using this

theorem spread_lost {f e : ℕ} (hm : m ≤ n * f + e) (hf : 0 < f) : lost (spread n f e m hm hf) ≤ e := by
  classical
  unfold lost
  have hsub : (univ.filter fun i : Fin m => spread n f e m hm hf i = none) ⊆
      univ.filter fun i : Fin m => i.val < e := by
    intro i hi
    rw [mem_filter] at hi ⊢
    refine ⟨mem_univ _, ?_⟩
    by_contra h
    simp [spread, h] at hi
  refine (Finset.card_le_card hsub).trans ?_
  calc (univ.filter fun i : Fin m => i.val < e).card ≤ (range e).card :=
        Finset.card_le_card_of_injOn (fun i => i.val)
          (fun i hi => by simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hi; simpa using hi)
          (fun x _ y _ h => Fin.ext h)
    _ = e := card_range e

theorem not_dworks {f e : ℕ} (hn : 0 < n) (hm : m ≤ n * f + e) : ¬ DWorks n f e m := by
  intro hw
  rcases Nat.eq_zero_or_pos f with hf | hf
  · subst hf
    have hle : m ≤ e := by simpa using hm
    let v : Fin m → Option (Fin n) := fun _ => none
    have hlost : lost v ≤ e := by
      unfold lost; exact (Finset.card_le_univ _).trans (by simpa using hle)
    have hc : ∀ j, cnt v j = 0 := fun j => by simp [cnt, v]
    obtain ⟨a, ha⟩ := hw v ⟨⟨0, hn⟩, by simp [Possible, hc, hlost]⟩
    exact ha ⟨by simp [hc], hlost⟩
  · obtain ⟨a, ha⟩ := hw (spread n f e m hm hf) ⟨⟨0, hn⟩, spread_cnt hm hf _, spread_lost hm hf⟩
    exact ha ⟨spread_cnt hm hf a, spread_lost hm hf⟩

theorem discretion_iff {f e : ℕ} (hn : 0 < n) : DWorks n f e m ↔ n * f + e + 1 ≤ m := by
  constructor
  · intro hw; by_contra h; exact not_dworks hn (by omega) hw
  · exact dworks_of_le

theorem three_fail : ¬ DWorks 3 1 0 3 := not_dworks (by norm_num) (by norm_num)
theorem four_suffice : DWorks 3 1 0 4 := dworks_of_le (by norm_num)

theorem pairs_share : (∀ i j : Fin 3, ∃ a : Fin 3, a ≠ i ∧ a ≠ j) ∧ ¬ ∃ a : Fin 3, ∀ i : Fin 3, a ≠ i := by
  decide

end Discretion

section Reversals

def Fit (c : ℕ × ℕ) : Prop := c.1 ≤ 30 ∧ 45 - c.1 ≤ 90 ∧ c.1 ≤ 45 ∧ c.2 ≤ 10 ∧ 33 - c.2 ≤ 120 ∧ c.2 ≤ 33

instance : DecidablePred Fit := fun c => by unfold Fit; infer_instance

theorem reversals_fit_eq : (range 46 ×ˢ range 34).filter Fit = range 31 ×ˢ range 11 := by
  ext ⟨c₁, c₂⟩
  simp only [mem_filter, mem_product, mem_range, Fit]
  omega

theorem reversals_fit_card : ((range 46 ×ˢ range 34).filter Fit).card = 341 := by
  rw [reversals_fit_eq, card_product, card_range, card_range]

def final (T : ℤ) : ℤ := 40 - T + (78 - T)

theorem final_eq (T : ℤ) : final T = 118 - 2 * T := by unfold final; ring

def gain (T : ℤ) : ℤ := 40 - final T - 1

theorem gain_pos_iff (c : ℕ × ℕ) (h : Fit c) : 0 < gain ((c.1 : ℤ) + c.2) ↔ c.1 + c.2 = 40 := by
  obtain ⟨h1, -, -, h2, -, -⟩ := h
  unfold gain final
  omega

theorem witnesses : Fit (27, 9) ∧ Fit (30, 10) ∧ gain 36 = -7 ∧ gain 40 = 1 ∧ final 36 = 46 ∧ final 40 = 38 := by
  refine ⟨by decide, by decide, ?_, ?_, ?_, ?_⟩ <;> simp [gain, final]

end Reversals

section Copying

def pR (s : ℚ) : ℚ := s * (3 / 4) + (1 - s) * (9 / 16)

def pS (s : ℚ) : ℚ := s * (1 / 4) + (1 - s) * (1 / 16)

theorem pR_eq (s : ℚ) : pR s = (9 + 3 * s) / 16 := by unfold pR; ring
theorem pS_eq (s : ℚ) : pS s = (1 + 3 * s) / 16 := by unfold pS; ring

def Serves (y z s : ℚ) : Prop := 1 / 5 ≤ y * pR s + z * (3 / 4) ∧ y * pS s + z * (1 / 4) ≤ 1 / 20

theorem category_iff (a b : ℚ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 5 / 9) :
    (∃ y z, 0 ≤ y ∧ 0 ≤ z ∧ y + z ≤ 1 ∧ ∀ s, a ≤ s → s ≤ b → Serves y z s) ↔ 4 * b - a ≤ 5 / 3 := by
  constructor
  · rintro ⟨y, z, hy, hz, -, hs⟩
    obtain ⟨h1, -⟩ := hs a le_rfl hab
    obtain ⟨-, h2⟩ := hs b hab le_rfl
    rw [pR_eq] at h1; rw [pS_eq] at h2
    by_contra hlt
    push Not at hlt
    nlinarith
  · intro h
    refine ⟨16 / (5 * (9 + 3 * a)), 0, by positivity, le_rfl, ?_, ?_⟩
    · rw [add_zero, div_le_iff₀ (by positivity)]; nlinarith
    · intro s has hsb
      have hpos : (0 : ℚ) < 5 * (9 + 3 * a) := by positivity
      refine ⟨?_, ?_⟩
      · rw [pR_eq]
        rw [show 16 / (5 * (9 + 3 * a)) * ((9 + 3 * s) / 16) + 0 * (3 / 4) = (9 + 3 * s) / (5 * (9 + 3 * a)) by
          (field_simp; ring)]
        rw [le_div_iff₀ hpos]; nlinarith
      · rw [pS_eq]
        rw [show 16 / (5 * (9 + 3 * a)) * ((1 + 3 * s) / 16) + 0 * (1 / 4) = (1 + 3 * s) / (5 * (9 + 3 * a)) by
          (field_simp; ring)]
        rw [div_le_iff₀ hpos]; nlinarith

theorem no_fixed : ¬ ∃ y z, 0 ≤ y ∧ 0 ≤ z ∧ y + z ≤ 1 ∧ ∀ s, 0 ≤ s → s ≤ 5 / 9 → Serves y z s := by
  rw [category_iff 0 (5 / 9) le_rfl (by norm_num) le_rfl]; norm_num

def bnd : ℕ → ℚ
  | 0 => 5 / 12
  | k + 1 => (5 / 3 + bnd k) / 4

theorem chain_gap (k : ℕ) : 5 / 9 - bnd k = (5 / 36) / 4 ^ k := by
  induction k with
  | zero => simp [bnd]; norm_num
  | succ k ih => simp only [bnd, pow_succ]; field_simp at ih ⊢; linarith

theorem chain_below (k : ℕ) : bnd k < 5 / 9 := by
  have := chain_gap k; have : (0 : ℚ) < (5 / 36) / 4 ^ k := by positivity
  linarith

def q (s : ℚ) : ℚ := 3 * (1 - s) / 8

def ymean (s : ℚ) : ℚ := 23 / 90 * (1 - q s) + 47 / 90 * q s

theorem probe_mean (s : ℚ) : ymean s = 16 / 45 - s / 10 := by unfold ymean q; ring

theorem probe_exante (s : ℚ) (h0 : 0 ≤ s) (h1 : s ≤ 5 / 9) :
    1 / 5 ≤ ymean s * pR s ∧ ymean s * pS s ≤ 1 / 20 := by
  rw [probe_mean, pR_eq, pS_eq]
  constructor <;> nlinarith [mul_nonneg h0 (sub_nonneg.2 h1)]

theorem probe_branches : 23 / 90 * pR (5 / 9) = 23 / 135 ∧ 23 / 90 * pR (5 / 9) < 1 / 5 ∧
    47 / 90 * pS (5 / 9) = 47 / 540 ∧ 1 / 20 < 47 / 90 * pS (5 / 9) := by
  simp only [pR, pS]; norm_num

theorem batch_marginals : (5 / 9 : ℚ) * 0 + (1 - 5 / 9) * (3 / 8) = q (5 / 9) ∧
    (5 / 9 : ℚ) * (3 / 4) + (1 - 5 / 9) * (9 / 16) = pR (5 / 9) ∧
    (5 / 9 : ℚ) * (1 / 4) + (1 - 5 / 9) * (1 / 16) = pS (5 / 9) := by
  simp only [q, pR, pS]; norm_num

theorem batch_fails :
    (5 / 9 : ℚ) * (23 / 90) * (3 / 4) + (1 - 5 / 9) * ((5 / 8) * (23 / 90) + (3 / 8) * (47 / 90)) * (9 / 16)
      = 211 / 1080 ∧ (211 / 1080 : ℚ) < 1 / 5 ∧ ymean (5 / 9) * pR (5 / 9) = 1 / 5 := by
  simp only [ymean, q, pR]; norm_num

end Copying

end Lex.VerifierChecks
