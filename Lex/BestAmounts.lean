import Lex.SocialInsurance
import Lex.ExportRenewal
import Lex.CostBenefit

namespace Lex.BestAmounts

open Finset Filter Topology

theorem interior_best {V : ℝ → ℝ} {F : ℝ} (hV : ContinuousOn V (Set.Icc 0 F)) {e b : ℝ} (he : e ∈ Set.Icc 0 F) (hb : b ∈ Set.Icc 0 F)
    (up : V 0 < V e) (down : V F < V b) :
    (∃ m ∈ Set.Ioo 0 F, IsMaxOn V (Set.Icc 0 F) m) ∧ ∀ m ∈ Set.Icc 0 F, IsMaxOn V (Set.Icc 0 F) m → m ∈ Set.Ioo 0 F := by
  have all : ∀ m ∈ Set.Icc 0 F, IsMaxOn V (Set.Icc 0 F) m → m ∈ Set.Ioo 0 F := fun m hm hmax =>
    ⟨lt_of_le_of_ne hm.1 fun h => absurd (hmax he) (not_le.2 (h ▸ up)), lt_of_le_of_ne hm.2 fun h => absurd (hmax hb) (not_le.2 (h ▸ down))⟩
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨e, he⟩ hV
  exact ⟨⟨m, all m hm hmax, hmax⟩, all⟩

theorem benefit_between {u ψ e t : ℝ → ℝ} {y h F : ℝ} (hF : 0 < F) (hV : ContinuousOn (SocialInsurance.bcW u ψ e t y h) (Set.Icc 0 F))
    (up : ∀ᶠ ε in 𝓝[>] (0 : ℝ), SocialInsurance.bcW u ψ e t y h 0 < SocialInsurance.bcW u ψ e t y h ε)
    (down : ∀ᶠ ε in 𝓝[>] (0 : ℝ), SocialInsurance.bcW u ψ e t y h F < SocialInsurance.bcW u ψ e t y h (F - ε)) :
    (∃ m ∈ Set.Ioo 0 F, IsMaxOn (SocialInsurance.bcW u ψ e t y h) (Set.Icc 0 F) m) ∧
      ∀ m ∈ Set.Icc 0 F, IsMaxOn (SocialInsurance.bcW u ψ e t y h) (Set.Icc 0 F) m → m ∈ Set.Ioo 0 F := by
  have near : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Set.Ioo 0 F := Ioo_mem_nhdsGT hF
  obtain ⟨a, h1, ha⟩ := (up.and near).exists
  obtain ⟨b, h2, hb⟩ := (down.and near).exists
  exact interior_best hV ⟨ha.1.le, ha.2.le⟩ ⟨by linarith [hb.2], by linarith [hb.1]⟩ h1 h2

section Models

variable {ι : Type*} [Fintype ι] {k g : ι → ℝ}

theorem weighted_mean_best (hk : 0 < ∑ i, k i) (x : ℝ) :
    ∑ i, k i * (x - g i) ^ 2 = ∑ i, k i * ((∑ j, k j * g j) / (∑ j, k j) - g i) ^ 2 + (∑ i, k i) * (x - (∑ j, k j * g j) / ∑ j, k j) ^ 2 := by
  set m := (∑ j, k j * g j) / ∑ j, k j with hm
  have h1 : (∑ i, k i) * m = ∑ i, k i * g i := mul_div_cancel₀ _ hk.ne'
  have e : ∀ z, ∑ i, k i * (z - g i) ^ 2 = (∑ i, k i) * z ^ 2 - 2 * z * ∑ i, k i * g i + ∑ i, k i * g i ^ 2 := fun z => by
    rw [sum_mul, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
  rw [e, e, ← h1]; ring

theorem charge_mean_best {π a b c : ι → ℝ} {A h f : ℝ} (hb : ∀ i, 0 < b i) (hc : ∀ i, 0 < c i) (ha : ∀ i, 0 < a i)
    (hk : k = fun i => π i * ((a i + b i) / (2 * ExportRenewal.mD (b i) (c i) (a i)))) (hpos : 0 < ∑ i, k i) (x : ℝ) :
    ∑ i, π i * ExportRenewal.lWorld A (b i) (c i) (a i) h x f ≤
      ∑ i, π i * ExportRenewal.lWorld A (b i) (c i) (a i) h ((∑ j, k j * ExportRenewal.exportCharge (a j) (b j) h f) / ∑ j, k j) f := by
  have e : ∀ z, ∑ i, π i * ExportRenewal.lWorld A (b i) (c i) (a i) h z f =
      ∑ i, π i * ExportRenewal.lWorld A (b i) (c i) (a i) h (ExportRenewal.exportCharge (a i) (b i) h f) f - ∑ i, k i * (z - ExportRenewal.exportCharge (a i) (b i) h f) ^ 2 := fun z => by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    have := ExportRenewal.lWorld_sub (A := A) (h := h) (f := f) (g := z) (hb i) (hc i) (ha i)
    rw [hk, show ExportRenewal.lWorld A (b i) (c i) (a i) h z f = ExportRenewal.lWorld A (b i) (c i) (a i) h (ExportRenewal.exportCharge (a i) (b i) h f) f -
      (a i + b i) * (z - ExportRenewal.exportCharge (a i) (b i) h f) ^ 2 / (2 * ExportRenewal.mD (b i) (c i) (a i)) by linarith]
    ring
  rw [e, e, weighted_mean_best hpos x]
  have : 0 ≤ (∑ i, k i) * (x - (∑ j, k j * ExportRenewal.exportCharge (a j) (b j) h f) / ∑ j, k j) ^ 2 := mul_nonneg hpos.le (sq_nonneg _)
  linarith

end Models

section Refund

variable {n a h t q R : ℝ}

noncomputable def own (n a t R q : ℝ) : ℝ := CostBenefit.userW a t q + (t * q + R) / n

theorem own_refund_best (n a t R q : ℝ) : own n a t R q ≤ own n a t R (a - (1 - 1 / n) * t) := by
  have e : own n a t R (a - (1 - 1 / n) * t) - own n a t R q = (q - (a - (1 - 1 / n) * t)) ^ 2 / 2 := by
    simp only [own, CostBenefit.userW]; ring
  linarith [show 0 ≤ (q - (a - (1 - 1 / n) * t)) ^ 2 / 2 by positivity]

theorem own_refund_efficient_iff (hn : 1 < n) : a - (1 - 1 / n) * t = a - (n - 1) * h ↔ t = n * h := by
  have h0 : n ≠ 0 := by linarith
  have h1 : n - 1 ≠ 0 := by linarith
  have e : (1 - 1 / n) * t = (n - 1) * (t / n) := by field_simp
  rw [sub_right_inj, e, mul_right_inj' h1, div_eq_iff h0, mul_comm h n]

theorem own_refund_between (hn : 1 < n) (hh : 0 < h) :
    a - (n - 1) * h < a - (1 - 1 / n) * ((n - 1) * h) ∧ a - (1 - 1 / n) * ((n - 1) * h) < a := by
  have h0 : 0 < 1 / n := one_div_pos.2 (by linarith)
  have h1 : 1 / n < 1 := (div_lt_one (by linarith)).2 hn
  have h2 : 0 < (n - 1) * h := mul_pos (by linarith) hh
  constructor <;> nlinarith

example : (10 : ℝ) - (1 - 1 / 2) * 2 = 10 - (2 - 1) * 1 := (own_refund_efficient_iff one_lt_two).2 (by norm_num)

end Refund

theorem best_of_size {ι : Type*} [DecidableEq ι] {S T : Finset ι} {v : ι → ℝ} {τ : ℝ} (inT : ∀ i ∈ T, τ ≤ v i) (outT : ∀ i ∉ T, v i ≤ τ)
    (size : #S = #T ∨ #S ≤ #T ∧ 0 ≤ τ) : ∑ i ∈ S, v i ≤ ∑ i ∈ T, v i := by
  have key : ∑ i ∈ S, (v i - τ) ≤ ∑ i ∈ T, (v i - τ) := by
    rw [← sum_inter_add_sum_sdiff S T]
    have h1 : ∑ i ∈ S \ T, (v i - τ) ≤ 0 := sum_nonpos fun i hi => sub_nonpos.2 (outT i (mem_sdiff.1 hi).2)
    have h2 : ∑ i ∈ S ∩ T, (v i - τ) ≤ ∑ i ∈ T, (v i - τ) := sum_le_sum_of_subset_of_nonneg inter_subset_right fun i hi _ => sub_nonneg.2 (inT i hi)
    linarith
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul] at key
  rcases size with h | ⟨h, h0⟩
  · rw [h] at key; linarith
  · have : (#S : ℝ) * τ ≤ #T * τ := mul_le_mul_of_nonneg_right (by exact_mod_cast h) h0
    linarith

end Lex.BestAmounts
