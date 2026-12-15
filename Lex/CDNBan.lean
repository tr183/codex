import Lex.CDNOpen
import Lex.CoreAPG

open Finset Filter

namespace Lex
namespace CDNBan

section APG

variable {W : World} {C : Contract W}

theorem not_superiorAPG_of_mean {cap : W.Being → Prop} {l l' : C.Law}
    (h : ∀ᶠ T in atTop, C.value T id l' < C.value T id l) : ¬ C.SuperiorAPG cap l' l := by
  rintro ⟨hp, -⟩
  obtain ⟨T, hT1, hT2⟩ := (hp.and h).exists
  have := hT1 id chooser_id
  rw [Contract.valueAPG_id, Contract.valueAPG_id] at this
  linarith

theorem apg_cannot_reject_of_mean {cap : W.Being → Prop} {comp ban : C.Law}
    (h : ∀ᶠ T in atTop, C.value T id ban < C.value T id comp) : ¬ C.SuperiorAPG cap ban comp :=
  not_superiorAPG_of_mean h

theorem justifiedAPG_of_top_mean {cap : W.Being → Prop} {comp : C.Law} (hf : comp ∈ C.feasible)
    (h : ∀ l' ∈ C.feasible, l' ≠ comp → ∀ᶠ T in atTop, C.value T id l' < C.value T id comp)
    (hself : ¬ C.SuperiorAPG cap comp comp) : C.JustifiedAPG cap comp := by
  refine ⟨hf, fun l' hl' => ?_⟩
  by_cases he : l' = comp
  · subst he; exact hself
  · exact not_superiorAPG_of_mean (h l' hl' he)

end APG

section Lottery

variable {ι : Type*}

def lval (φ : ℝ → ℝ) (s : Finset ι) (p x : ι → ℝ) : ℝ := ∑ i ∈ s, p i * φ (x i)

theorem lval_const {φ : ℝ → ℝ} {s : Finset ι} {p : ι → ℝ} (hsum : ∑ i ∈ s, p i = 1) (M : ℝ) :
    lval φ s p (fun _ => M) = φ M := by
  unfold lval; rw [← Finset.sum_mul, hsum, one_mul]

theorem cautious_bans {s : Finset ι} {p x : ι → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i) (hsum : ∑ i ∈ s, p i = 1)
    {j : ι} (hj : j ∈ s) (hpj : 0 < p j) {M : ℝ} (hx : x j < M) :
    lval (fun y => min y M) s p x < M := by
  have hlt : ∑ i ∈ s, p i * min (x i) M < ∑ i ∈ s, p i * M := by
    refine Finset.sum_lt_sum (fun i hi => mul_le_mul_of_nonneg_left (min_le_right _ _) (hp i hi))
      ⟨j, hj, ?_⟩
    rw [min_eq_left hx.le]
    exact mul_lt_mul_of_pos_left hx hpj
  rw [← Finset.sum_mul, hsum, one_mul] at hlt
  exact hlt

theorem every_chooser_iff {s : Finset ι} {p x : ι → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i) (hsum : ∑ i ∈ s, p i = 1) {M : ℝ} :
    (∀ φ, Chooser φ → φ M ≤ lval φ s p x) ↔ ∀ i ∈ s, 0 < p i → M ≤ x i := by
  constructor
  · intro h i hi hpi
    by_contra hx
    have h1 := h (fun y => min y M) (chooser_min M)
    have h2 := cautious_bans hp hsum hi hpi (lt_of_not_ge hx)
    simp only [min_self] at h1
    linarith
  · intro h φ hφ
    rw [← lval_const (φ := φ) hsum M]
    unfold lval
    refine Finset.sum_le_sum fun i hi => ?_
    rcases (hp i hi).lt_or_eq with hpi | hpi
    · exact mul_le_mul_of_nonneg_left (hφ.1 (h i hi hpi)) hpi.le
    · rw [← hpi, zero_mul, zero_mul]

theorem split_of_wrong_taking {s : Finset ι} {p x : ι → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i) (hsum : ∑ i ∈ s, p i = 1)
    {M : ℝ} (hmean : M < lval id s p x) {j : ι} (hj : j ∈ s) (hpj : 0 < p j) (hx : x j < M) :
    ¬ (∀ φ, Chooser φ → φ M ≤ lval φ s p x) ∧ ¬ (∀ φ, Chooser φ → lval φ s p x ≤ φ M) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact absurd ((every_chooser_iff hp hsum).1 h j hj hpj) (not_le.2 hx)
  · have := h id chooser_id
    simp only [id] at this
    exact absurd hmean (not_lt.2 this)

theorem no_every_chooser_of_wrong {s : Finset ι} {p x : ι → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i) (hsum : ∑ i ∈ s, p i = 1)
    {M : ℝ} {j : ι} (hj : j ∈ s) (hpj : 0 < p j) (hx : x j < M) :
    ¬ (∀ φ, Chooser φ → φ M ≤ lval φ s p x) :=
  fun h => absurd ((every_chooser_iff hp hsum).1 h j hj hpj) (not_le.2 hx)

end Lottery

open CDNOpen

theorem ban_iff_b_ge {c b m η a g : ℝ} (hc : 0 < c) :
    g ≤ perTaking c b m η a ↔ (g - η - a) / c - 1 - m ≤ b := by
  rw [perTaking_eq, sub_sub, div_sub' hc.ne', div_le_iff₀ hc]
  constructor <;> intro h <;> nlinarith

def perTakingM (c b m η a : ℝ) : ℝ := (1 + m) * (1 + b) * c + η + a

theorem banM_iff_b_ge {c b m η a g : ℝ} (hc : 0 < c) (hm : 0 < 1 + m) :
    g ≤ perTakingM c b m η a ↔ (g - η - a) / ((1 + m) * c) - 1 ≤ b := by
  have hk : 0 < (1 + m) * c := mul_pos hm hc
  unfold perTakingM
  rw [sub_le_iff_le_add, div_le_iff₀ hk]
  constructor <;> intro h <;> nlinarith

def perTakingL (c b m η a D : ℝ) : ℝ := (1 + m) * (c + b * D) + η + a

theorem banL_iff_b_ge {c b m η a g D : ℝ} (hD : 0 < D) (hm : 0 < 1 + m) :
    g ≤ perTakingL c b m η a D ↔ ((g - η - a) / (1 + m) - c) / D ≤ b := by
  unfold perTakingL
  rw [div_le_iff₀ hD, sub_le_iff_le_add, div_le_iff₀ hm]
  constructor <;> intro h <;> nlinarith

theorem oos_rate_compels : perTaking 0.09 0.25 10 0.1 0 < 7.2 := by
  unfold perTaking; norm_num

theorem oos_rate_compelsM : perTakingM 0.09 0.25 30 1 0 < 5 := by
  unfold perTakingM; norm_num

theorem lethal_two_percent_bans : (7.2 : ℝ) ≤ perTakingL 0.09 0.02 10 0.1 0 35 := by
  unfold perTakingL; norm_num

theorem lethal_one_percent_compels : perTakingL 0.09 0.01 10 0.1 0 35 < 7.2 := by
  unfold perTakingL; norm_num

theorem market_cost_le {lam s c b m η a : ℝ} (hl : 0 ≤ lam) (hs : s ≤ c) (hc : 0 ≤ c) (hlam : lam ≤ 1 + b + m)
    (hη : 0 ≤ η) (ha : 0 ≤ a) : lam * s ≤ perTaking c b m η a := by
  rw [perTaking_eq]
  have h1 : lam * s ≤ lam * c := mul_le_mul_of_nonneg_left hs hl
  have h2 : lam * c ≤ (1 + b + m) * c := mul_le_mul_of_nonneg_right hlam hc
  linarith

end CDNBan
end Lex
