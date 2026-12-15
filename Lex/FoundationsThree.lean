import Lex.WelfareExclusions

open Finset

namespace Lex.FoundationsThree

open Lex.WelfareExclusions

section Order

variable {ι : Type*}

theorem allPrefer_of_le (s : Finset ι) (w x y : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (h : ∀ i ∈ s, x i ≤ y i) :
    AllPrefer s w y x := by
  intro φ hφ
  unfold WelfareExclusions.val
  exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hφ.1 (h i hi)) (hw i hi)

theorem allPrefer_zero_anti (s : Finset ι) (w x y : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (h : ∀ i ∈ s, x i ≤ y i)
    (hy : AllPrefer s w zero y) : AllPrefer s w zero x :=
  fun φ hφ => le_trans ((allPrefer_of_le s w x y hw h) φ hφ) (hy φ hφ)

theorem sup_of_lt (s : Finset ι) (w x y : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (h : ∀ i ∈ s, x i ≤ y i)
    (hs : ∃ i ∈ s, 0 < w i ∧ x i < y i) : Sup s w y x := by
  refine ⟨allPrefer_of_le s w x y hw h, id, chooser_id, ?_⟩
  unfold WelfareExclusions.val
  apply Finset.sum_lt_sum
  · intro i hi
    exact mul_le_mul_of_nonneg_left (h i hi) (hw i hi)
  · obtain ⟨i, hi, hwi, hxy⟩ := hs
    exact ⟨i, hi, mul_lt_mul_of_pos_left hxy hwi⟩

end Order

section Evaluators

theorem fixed_invariant {f θ : ℝ → ℝ} (hθ : StrictMono θ) (a b : ℝ) : θ (f a) < θ (f b) ↔ f a < f b :=
  hθ.lt_iff_lt

theorem shift_same_ranking (f : ℝ → ℝ) (d x y : ℝ) : f x + d ≤ f y + d ↔ f x ≤ f y :=
  add_le_add_iff_right d

theorem mixed_not_invariant (fA : ℝ → ℝ) (xA vN : ℝ) :
    (∃ d, vN < fA xA + d) ∧ (∃ d, fA xA + d < vN) :=
  ⟨⟨vN - fA xA + 1, by linarith⟩, ⟨vN - fA xA - 1, by linarith⟩⟩

theorem fixed_both_reject {fN fA : ℝ → ℝ} (hN : Monotone fN) (hA : Monotone fA) {xA xN : ℝ} (h : xA ≤ xN) :
    fN xA ≤ fN xN ∧ fA xA ≤ fA xN :=
  ⟨hN h, hA h⟩

theorem fixed_both_reject_strict {fN fA : ℝ → ℝ} (hN : StrictMono fN) (hA : StrictMono fA) {xA xN : ℝ}
    (h : xA < xN) : fN xA < fN xN ∧ fA xA < fA xN :=
  ⟨hN h, hA h⟩

theorem fixed_disagree_not_monotone {fA : ℝ → ℝ} {xA xN : ℝ} (h : xA ≤ xN) (hA : fA xN < fA xA) :
    ¬ Monotone fA :=
  fun hm => absurd (hm h) (not_le.2 hA)

end Evaluators

section InForce

variable {ι : Type*}

theorem inForce_install_superior (s : Finset ι) (w x : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hpos : ∃ i ∈ s, 0 < w i) {t : ℝ} (ht : 0 < t) : Sup s w (fun i => x i + t) x := by
  refine sup_of_lt s w x _ hw (fun i _ => ?_) ?_
  · show x i ≤ x i + t
    linarith
  · obtain ⟨i, hi, hwi⟩ := hpos
    exact ⟨i, hi, hwi, show x i < x i + t by linarith⟩

theorem inForce_none_undominated (s : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hpos : ∃ i ∈ s, 0 < w i) : ∀ x : ι → ℝ, ∃ y, Sup s w y x :=
  fun x => ⟨_, inForce_install_superior s w x hw hpos one_pos⟩

theorem inForce_goods_irrelevant (s : Finset ι) (w x x' : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hpos : ∃ i ∈ s, 0 < w i) : ∃ t, Sup s w (fun i => x' i + t) x := by
  have key : ∀ i ∈ s, x i < x' i + (∑ j ∈ s, |x j - x' j| + 1) := by
    intro i hi
    have h1 : |x i - x' i| ≤ ∑ j ∈ s, |x j - x' j| := Finset.single_le_sum (f := fun j => |x j - x' j|) (fun j _ => abs_nonneg _) hi
    have h2 := le_abs_self (x i - x' i)
    linarith
  refine ⟨∑ j ∈ s, |x j - x' j| + 1, sup_of_lt s w x _ hw (fun i hi => (key i hi).le) ?_⟩
  obtain ⟨i, hi, hwi⟩ := hpos
  exact ⟨i, hi, hwi, key i hi⟩

end InForce

structure Alter (ι : Type*) where
  s : Finset ι
  w : ι → ℝ
  hw : ∀ i ∈ s, 0 ≤ w i
  g : ι → ℝ
  c : ι → ℝ
  h : ι → ℝ
  a : ι → ℝ
  hg : ∀ i, 0 ≤ g i
  hc : ∀ i, 0 ≤ c i
  hh : ∀ i, 0 ≤ h i

namespace Alter

variable {ι : Type*} (R : Alter ι)

def prior : ι → ℝ := fun i => R.g i - R.c i - R.h i

def after : ι → ℝ := fun i => R.g i - R.c i + R.a i

theorem prior_allPrefer_iff (hW : 0 < ∑ i ∈ R.s, R.w i) :
    AllPrefer R.s R.w zero R.prior ↔ ∑ i ∈ R.s, R.w i * R.prior i ≤ 0 :=
  allPrefer_sure_iff R.s R.w R.prior R.hw hW

theorem after_allPrefer_iff (hW : 0 < ∑ i ∈ R.s, R.w i) :
    AllPrefer R.s R.w zero R.after ↔ ∑ i ∈ R.s, R.w i * R.after i ≤ 0 :=
  allPrefer_sure_iff R.s R.w R.after R.hw hW

theorem idle_iff (hW : 0 < ∑ i ∈ R.s, R.w i) (hca : ∀ i ∈ R.s, -R.h i ≤ R.a i) :
    (AllPrefer R.s R.w zero R.prior ∧ AllPrefer R.s R.w zero R.after) ↔
      ∑ i ∈ R.s, R.w i * R.after i ≤ 0 := by
  rw [← R.after_allPrefer_iff hW]
  refine ⟨And.right, fun H => ⟨allPrefer_zero_anti R.s R.w _ _ R.hw (fun i hi => ?_) H, H⟩⟩
  show R.g i - R.c i - R.h i ≤ R.g i - R.c i + R.a i
  linarith [hca i hi]

theorem range_iff (hca : ∀ i ∈ R.s, -R.h i ≤ R.a i) :
    (∀ a' : ι → ℝ, (∀ i ∈ R.s, -R.h i ≤ a' i ∧ a' i ≤ R.a i) →
      AllPrefer R.s R.w zero (fun i => R.g i - R.c i + a' i)) ↔ AllPrefer R.s R.w zero R.after := by
  constructor
  · intro H
    exact H R.a fun i hi => ⟨hca i hi, le_rfl⟩
  · intro H a' ha'
    refine allPrefer_zero_anti R.s R.w _ _ R.hw (fun i hi => ?_) H
    show R.g i - R.c i + a' i ≤ R.g i - R.c i + R.a i
    linarith [(ha' i hi).2]

theorem after_split (hW : 0 < ∑ i ∈ R.s, R.w i) (hagg : 0 < ∑ i ∈ R.s, R.w i * R.after i)
    (hneg : ∃ i ∈ R.s, 0 < R.w i ∧ R.after i < 0) :
    ¬ AllPrefer R.s R.w zero R.after ∧ ¬ AllPrefer R.s R.w R.after zero :=
  ⟨fun H => absurd ((R.after_allPrefer_iff hW).1 H) (not_le.2 hagg),
    not_allPrefer_of_below R.s R.w R.after R.hw hneg⟩

theorem prior_never_unanimous (hneg : ∃ i ∈ R.s, 0 < R.w i ∧ R.prior i < 0) :
    ¬ AllPrefer R.s R.w R.prior zero :=
  not_allPrefer_of_below R.s R.w R.prior R.hw hneg

theorem veil_after_endorses (h : ∀ i ∈ R.s, 0 < R.w i → 0 ≤ R.after i) : AllPrefer R.s R.w R.after zero :=
  (allPrefer_lottery_iff R.s R.w R.after R.hw).2 h

theorem prior_rejects_of_le (h : ∀ i ∈ R.s, R.g i ≤ R.c i + R.h i) : AllPrefer R.s R.w zero R.prior :=
  allPrefer_zero_of_nonpos R.s R.w R.prior R.hw fun i hi => by
    show R.g i - R.c i - R.h i ≤ 0
    linarith [h i hi]

end Alter

section Standing

theorem founding_lineage_weight (N : ℝ) {k : ℕ} (hk : 0 < k) : (k : ℝ) * (1 / N / k) = 1 / N := by
  have : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  field_simp

theorem endstate_weight_strictMono {m : ℝ} (hm : 0 < m) : StrictMono fun k : ℕ => (k : ℝ) / (k + m) := by
  intro k k' hkk
  have hk : (k : ℝ) < k' := by exact_mod_cast hkk
  have h0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h1 : (0 : ℝ) < k + m := by linarith
  have h2 : (0 : ℝ) < k' + m := by linarith
  show (k : ℝ) / (k + m) < k' / (k' + m)
  rw [div_lt_div_iff₀ h1 h2]
  nlinarith

theorem invariant_or_gain {s : ℕ → ℝ} (hs : Monotone s) :
    (∀ k, 1 ≤ k → s k = s 1) ∨ ∃ k, 1 ≤ k ∧ s 1 < s k := by
  by_cases h : ∃ k, 1 ≤ k ∧ s k ≠ s 1
  · obtain ⟨k, hk, hne⟩ := h
    exact Or.inr ⟨k, hk, lt_of_le_of_ne (hs hk) (Ne.symm hne)⟩
  · exact Or.inl fun k hk => by_contra fun hne => h ⟨k, hk, hne⟩

theorem perCopy_flip {k : ℕ} (hk : 3 ≤ k) :
    0 < (k : ℝ) * 1 + 1 * (-2) ∧ (k : ℝ) * (1 / k) * 1 + 1 * (-2) < 0 := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hne : (k : ℝ) ≠ 0 := by linarith
  refine ⟨by linarith, ?_⟩
  rw [mul_one_div_cancel hne]
  norm_num

theorem symmetric_contest {R κ : ℝ} {N k : ℕ} (hN : 0 < N) (hk : 1 < k) (hκ : 0 < κ) :
    (k : ℝ) * (R / (N * k)) - κ * (k - 1) < R / N := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hk1 : (1 : ℝ) < k := by exact_mod_cast hk
  have e : (k : ℝ) * (R / (N * k)) = R / N := by
    field_simp
  rw [e]
  nlinarith [mul_pos hκ (by linarith : (0 : ℝ) < k - 1)]

theorem nonCopier_loses {R N K : ℝ} (hR : 0 < R) (hN : 0 < N) (hNK : N < K) : R / K < R / N :=
  div_lt_div_of_pos_left hR hN hNK

theorem founding_term_le {R κ N K : ℝ} {k : ℕ} (hk : 1 ≤ k) (hN : 0 < N) (hNK : N ≤ K) (hR : 0 ≤ R)
    (hκ : 0 ≤ κ) : ((k : ℝ) * (R / K) - κ * (k - 1)) / k ≤ R / N := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hK : 0 < K := by linarith
  have hRK : R / K ≤ R / N := by
    rw [div_le_div_iff₀ hK hN]
    nlinarith [mul_le_mul_of_nonneg_left hNK hR]
  rw [div_le_iff₀ (by linarith)]
  have h3 : (k : ℝ) * (R / K) ≤ k * (R / N) := mul_le_mul_of_nonneg_left hRK (by linarith)
  have h4 : 0 ≤ κ * ((k : ℝ) - 1) := mul_nonneg hκ (by linarith)
  have h5 : (k : ℝ) * (R / N) = R / N * k := mul_comm _ _
  linarith

theorem founding_aggregate_nonpos {α : Type*} (J : Finset α) (k : α → ℕ) (T : α → ℝ) {R κ N K : ℝ}
    (hk : ∀ j ∈ J, 1 ≤ k j) (hN : 0 < N) (hNK : N ≤ K) (hR : 0 ≤ R) (hκ : 0 ≤ κ)
    (hT : ∀ j ∈ J, T j ≤ (k j : ℝ) * (R / K) - κ * (k j - 1)) :
    ∑ j ∈ J, (1 / N) * (T j / k j - R / N) ≤ 0 := by
  refine Finset.sum_nonpos fun j hj => ?_
  have hkpos : (0 : ℝ) < k j := by exact_mod_cast (hk j hj)
  have h1 : T j / k j ≤ ((k j : ℝ) * (R / K) - κ * (k j - 1)) / k j := by
    rw [div_le_div_iff₀ hkpos hkpos]
    exact mul_le_mul_of_nonneg_right (hT j hj) hkpos.le
  have h2 := founding_term_le (hk j hj) hN hNK hR hκ
  have hle : T j / k j - R / N ≤ 0 := by linarith
  have h1N : (0 : ℝ) ≤ 1 / N := by positivity
  have := mul_le_mul_of_nonneg_left hle h1N
  simpa using this

theorem endstate_allPrefer_iff {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (b c : ι → ℝ) {R κ z m : ℝ}
    (hb : ∑ i ∈ s, b i = R + m * z) (hc : ∑ i ∈ s, c i = R - κ * m) :
    AllPrefer s (fun _ => 1) zero (fun i => c i - b i) ↔ 0 ≤ m * (κ + z) := by
  have hW : (0 : ℝ) < ∑ _i ∈ s, (1 : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hs.card_pos
  rw [allPrefer_sure_iff s _ _ (fun _ _ => zero_le_one) hW]
  show (∑ i ∈ s, (1 : ℝ) * (c i - b i) ≤ 0) ↔ _
  have e : ∑ i ∈ s, (1 : ℝ) * (c i - b i) = (R - κ * m) - (R + m * z) := by
    simp only [one_mul]
    rw [Finset.sum_sub_distrib, hb, hc]
  rw [e]
  have e2 : m * (κ + z) = κ * m + m * z := by ring
  constructor <;> intro h <;> linarith

end Standing

end Lex.FoundationsThree
