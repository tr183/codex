import Mathlib

open Finset

namespace Lex.Revision.JointWeights

section Farkas

variable {K ι : Type*} [Fintype K]

theorem dotProduct_self_pos {b : K → ℝ} (hb : b ≠ 0) : 0 < b ⬝ᵥ b := by
  have h0 : 0 ≤ b ⬝ᵥ b := Finset.sum_nonneg fun k _ => mul_self_nonneg (b k)
  exact lt_of_le_of_ne h0 (fun h => hb (dotProduct_self_eq_zero.1 h.symm))

theorem farkas (s : Finset ι) : ∀ (a : ι → K → ℝ) (b : K → ℝ),
    (∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ b = ∑ i ∈ s, c i • a i) ∨
      ∃ x : K → ℝ, (∀ i ∈ s, 0 ≤ a i ⬝ᵥ x) ∧ b ⬝ᵥ x < 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro a b
    by_cases hb : b = 0
    · exact Or.inl ⟨0, fun _ => le_rfl, by simp [hb]⟩
    · refine Or.inr ⟨-b, by simp, ?_⟩
      rw [dotProduct_neg]
      exact neg_neg_of_pos (dotProduct_self_pos hb)
  | @insert m s hm ih =>
    intro a b
    rcases ih a b with ⟨c, hc, hb⟩ | ⟨x, hx, hbx⟩
    ·
      refine Or.inl ⟨fun i => if i = m then 0 else c i, fun i => by dsimp only; split_ifs <;> simp [hc], ?_⟩
      rw [Finset.sum_insert hm]
      dsimp only
      rw [if_pos rfl, zero_smul, zero_add, hb]
      exact Finset.sum_congr rfl fun i hi => by rw [if_neg (fun e : i = m => hm (e ▸ hi))]
    · by_cases hmx : 0 ≤ a m ⬝ᵥ x
      · refine Or.inr ⟨x, fun i hi => ?_, hbx⟩
        rcases Finset.mem_insert.1 hi with rfl | hi
        · exact hmx
        · exact hx i hi
      · push_neg at hmx
        have hne : a m ⬝ᵥ x ≠ 0 := hmx.ne
        set am := a m ⬝ᵥ x with ham
        set bx := b ⬝ᵥ x with hbx'

        let a' : ι → K → ℝ := fun i => am • a i - (a i ⬝ᵥ x) • a m
        let b' : K → ℝ := am • b - bx • a m
        rcases ih a' b' with ⟨c, hc, hb'⟩ | ⟨y, hy, hby⟩
        ·
          set S1 : ℝ := ∑ i ∈ s, c i * (a i ⬝ᵥ x) with hS1
          have hS1n : 0 ≤ S1 := Finset.sum_nonneg fun i hi => mul_nonneg (hc i) (hx i hi)
          set μ : ℝ := (bx - S1) / am with hμ
          have hμn : 0 ≤ μ := div_nonneg_of_nonpos (by linarith) hmx.le
          refine Or.inl ⟨fun i => if i = m then μ else c i, fun i => by dsimp only; split_ifs <;> simp [hμn, hc], ?_⟩
          rw [Finset.sum_insert hm]
          dsimp only
          rw [if_pos rfl]
          have hrest : ∑ i ∈ s, (if i = m then μ else c i) • a i = ∑ i ∈ s, c i • a i :=
            Finset.sum_congr rfl fun i hi => by rw [if_neg (fun e : i = m => hm (e ▸ hi))]
          rw [hrest]
          funext k
          have hk := congrFun hb' k
          simp only [b', a', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at hk
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
          have e1 : ∑ i ∈ s, c i * (am * a i k - (a i ⬝ᵥ x) * a m k)
              = am * ∑ i ∈ s, c i * a i k - S1 * a m k := by
            rw [hS1, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun i _ => by ring
          rw [e1] at hk
          rw [hμ]
          field_simp
          linarith
        ·
          let z : K → ℝ := (a m ⬝ᵥ y / am) • x - y
          have hz : ∀ v : K → ℝ, v ⬝ᵥ z = (a m ⬝ᵥ y / am) * (v ⬝ᵥ x) - v ⬝ᵥ y := fun v => by
            simp [z, dotProduct_sub, dotProduct_smul, smul_eq_mul]
          refine Or.inr ⟨z, fun i hi => ?_, ?_⟩
          · rw [hz]
            rcases Finset.mem_insert.1 hi with h | hi
            · rw [h, ← ham, div_mul_cancel₀ _ hne, sub_self]
            · have h1 := hy i hi
              have e : a' i ⬝ᵥ y = am * (a i ⬝ᵥ y) - (a i ⬝ᵥ x) * (a m ⬝ᵥ y) := by
                simp [a', sub_dotProduct, smul_dotProduct, smul_eq_mul]
              rw [e] at h1
              have key : a m ⬝ᵥ y / am * (a i ⬝ᵥ x) - a i ⬝ᵥ y
                  = -(am * (a i ⬝ᵥ y) - (a i ⬝ᵥ x) * (a m ⬝ᵥ y)) / am := by
                field_simp
                ring
              rw [key]
              exact div_nonneg_of_nonpos (by linarith) hmx.le
          · rw [hz]
            have e : b' ⬝ᵥ y = am * (b ⬝ᵥ y) - bx * (a m ⬝ᵥ y) := by
              simp [b', sub_dotProduct, smul_dotProduct, smul_eq_mul]
            rw [e] at hby
            have key : a m ⬝ᵥ y / am * bx - b ⬝ᵥ y = -(am * (b ⬝ᵥ y) - bx * (a m ⬝ᵥ y)) / am := by
              field_simp
              ring
            rw [← hbx', key]
            exact div_neg_of_pos_of_neg (by linarith) hmx

end Farkas

section Stiemke

variable {K R : Type*} [Fintype K] [Fintype R]

def Semipos (u : K → ℝ) : Prop := (∀ k, 0 ≤ u k) ∧ ∃ k, 0 < u k

theorem sum_smul_dotProduct (c : R → ℝ) (g : R → K → ℝ) (w : K → ℝ) :
    (∑ r, c r • g r) ⬝ᵥ w = ∑ r, c r * (g r ⬝ᵥ w) := by
  simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k _ => by ring

theorem dotProduct_sum {J : Type*} [Fintype J] (g : K → ℝ) (x : J → K → ℝ) :
    g ⬝ᵥ (∑ j, x j) = ∑ j, g ⬝ᵥ x j := by
  simp only [dotProduct, Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem stiemke (g : R → K → ℝ) :
    (¬ ∃ c : R → ℝ, (∀ r, 0 ≤ c r) ∧ Semipos (∑ r, c r • g r)) ↔
      ∃ w : K → ℝ, (∀ k, 0 < w k) ∧ ∀ r, g r ⬝ᵥ w ≤ 0 := by
  classical
  constructor
  · intro hno

    have hk : ∀ k, ∃ x : K → ℝ, (∀ j, 0 ≤ x j) ∧ 0 < x k ∧ ∀ r, g r ⬝ᵥ x ≤ 0 := by
      intro k
      let a : R ⊕ K → K → ℝ := fun i => Sum.elim (fun r => -g r) (fun j => Pi.single j 1) i
      rcases farkas (Finset.univ : Finset (R ⊕ K)) a (-Pi.single k 1) with ⟨c, hc, hb⟩ | ⟨x, hx, hbx⟩
      · exfalso
        refine hno ⟨fun r => c (Sum.inl r), fun r => hc _, ?_⟩
        have hj : ∀ j, (∑ r, c (Sum.inl r) • g r) j = (if j = k then 1 else 0) + c (Sum.inr j) := by
          intro j
          have := congrFun hb j
          simp [Fintype.sum_sum_type, a, Pi.single_apply, Finset.sum_apply] at this ⊢
          linarith
        refine ⟨fun j => ?_, k, ?_⟩
        · rw [hj]
          have := hc (Sum.inr j)
          split_ifs <;> linarith
        · rw [hj, if_pos rfl]
          have := hc (Sum.inr k)
          linarith
      · refine ⟨x, fun j => ?_, ?_, fun r => ?_⟩
        · have := hx (Sum.inr j) (Finset.mem_univ _)
          simpa [a, single_dotProduct] using this
        · have h := hbx
          rw [neg_dotProduct, single_dotProduct] at h
          linarith
        · have := hx (Sum.inl r) (Finset.mem_univ _)
          simp only [a, Sum.elim_inl, neg_dotProduct] at this
          linarith
    choose x hx0 hxk hxr using hk
    refine ⟨∑ k, x k, fun j => ?_, fun r => ?_⟩
    · rw [Finset.sum_apply]
      exact lt_of_lt_of_le (hxk j) (Finset.single_le_sum (fun k _ => hx0 k j) (Finset.mem_univ j))
    · rw [dotProduct_sum]
      exact Finset.sum_nonpos fun k _ => hxr k r
  · rintro ⟨w, hw, hg⟩ ⟨c, hc, hpos, k, hk⟩
    have h1 : (∑ r, c r • g r) ⬝ᵥ w ≤ 0 := by
      rw [sum_smul_dotProduct]
      exact Finset.sum_nonpos fun r _ => mul_nonpos_of_nonneg_of_nonpos (hc r) (hg r)
    have h2 : 0 < (∑ r, c r • g r) ⬝ᵥ w :=
      Finset.sum_pos' (fun j _ => mul_nonneg (hpos j) (hw j).le) ⟨k, Finset.mem_univ k, mul_pos hk (hw k)⟩
    linarith

end Stiemke

section Menu

variable {K L : Type*} [Fintype K] [Fintype L]

def MixDominates (v : L → K → ℝ) (b : L) (μ : L → ℝ) : Prop :=
  (∀ l, 0 ≤ μ l) ∧ ∑ l, μ l = 1 ∧ (∀ k, v b k ≤ ∑ l, μ l * v l k) ∧ ∃ k, v b k < ∑ l, μ l * v l k

def JointSurvives (v : L → K → ℝ) (b : L) : Prop :=
  ∃ w : K → ℝ, (∀ k, 0 < w k) ∧ ∀ l, ∑ k, w k * (v l k - v b k) ≤ 0

def gap (v : L → K → ℝ) (b l : L) : K → ℝ := fun k => v l k - v b k

theorem mix_gap (v : L → K → ℝ) (b : L) (c : L → ℝ) (k : K) :
    (∑ l, c l • gap v b l) k = ∑ l, c l * v l k - (∑ l, c l) * v b k := by
  simp only [gap, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]

theorem joint_weights_iff (v : L → K → ℝ) (b : L) : (¬ ∃ μ, MixDominates v b μ) ↔ JointSurvives v b := by
  classical
  have hdot : ∀ l (w : K → ℝ), gap v b l ⬝ᵥ w = ∑ k, w k * (v l k - v b k) := fun l w => by
    simp only [gap, dotProduct]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hmix : (∃ μ, MixDominates v b μ) ↔
      ∃ c : L → ℝ, (∀ l, 0 ≤ c l) ∧ Semipos (∑ l, c l • gap v b l) := by
    constructor
    · rintro ⟨μ, h0, h1, hw, k, hk⟩
      refine ⟨μ, h0, fun j => ?_, k, ?_⟩
      · rw [mix_gap, h1]; linarith [hw j]
      · rw [mix_gap, h1]; linarith
    · rintro ⟨c, hc, hpos, k, hk⟩
      have hs0 : 0 < ∑ l, c l := by
        rcases (Finset.sum_nonneg fun l (_ : l ∈ Finset.univ) => hc l).lt_or_eq with h | h
        · exact h
        · exfalso
          have hz : ∀ l ∈ Finset.univ, c l = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun l _ => hc l).1 h.symm
          have : (∑ l, c l • gap v b l) k = 0 := by simp [Finset.sum_apply, hz]
          linarith
      set s := ∑ l, c l with hs
      have e : ∀ j, ∑ l, c l / s * v l j = (∑ l, c l * v l j) / s := fun j => by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun l _ => by ring
      refine ⟨fun l => c l / s, fun l => div_nonneg (hc l) hs0.le, ?_, fun j => ?_, k, ?_⟩
      · rw [← Finset.sum_div, ← hs, div_self hs0.ne']
      · have := hpos j
        rw [mix_gap, ← hs] at this
        rw [e, le_div_iff₀ hs0]
        linarith
      · rw [mix_gap, ← hs] at hk
        rw [e, lt_div_iff₀ hs0]
        linarith
  rw [hmix, stiemke]
  constructor
  · rintro ⟨w, hw, hg⟩
    exact ⟨w, hw, fun l => by rw [← hdot]; exact hg l⟩
  · rintro ⟨w, hw, hg⟩
    exact ⟨w, hw, fun l => by rw [hdot]; exact hg l⟩

theorem not_jointSurvives_iff (v : L → K → ℝ) (b : L) : ¬ JointSurvives v b ↔ ∃ μ, MixDominates v b μ := by
  rw [← joint_weights_iff, not_not]

theorem jointSurvives_of_max (v : L → K → ℝ) {b : L} {w : K → ℝ} (hw : ∀ k, 0 < w k)
    (hmax : ∀ l, ∑ k, w k * v l k ≤ ∑ k, w k * v b k) : JointSurvives v b := by
  refine ⟨w, hw, fun l => ?_⟩
  have := hmax l
  simp only [mul_sub, Finset.sum_sub_distrib]
  linarith

theorem exists_jointSurvivor [Nonempty L] (v : L → K → ℝ) : ∃ b, JointSurvives v b := by
  obtain ⟨b, hb⟩ := Finite.exists_max fun l => ∑ k, (1 : ℝ) * v l k
  exact ⟨b, jointSurvives_of_max v (fun _ => one_pos) hb⟩

end Menu

end Lex.Revision.JointWeights
