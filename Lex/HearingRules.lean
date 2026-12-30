import Lex.LossMadeGood
import Lex.CriminalProcedure

namespace Lex.HearingRules

open Finset

structure Evidence (n : ℕ) (p : ℝ) where
  chance : Fin n → ℝ
  after : Fin n → ℝ
  chance_nonneg : ∀ i, 0 ≤ chance i
  chance_sum : ∑ i, chance i = 1
  after_nonneg : ∀ i, 0 ≤ after i
  after_le : ∀ i, after i ≤ 1
  mean : ∑ i, chance i * after i = p

def Evidence.Grants {n : ℕ} {p : ℝ} (E : Evidence n p) (τ : ℝ) : Prop := ∃ i, 0 < E.chance i ∧ τ ≤ E.after i

theorem exists_evidence {p τ : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hτ : τ ≤ 1) : ∃ E : Evidence 2 p, E.Grants τ :=
  ⟨{ chance := ![p, 1 - p], after := ![1, 0]
     chance_nonneg := fun i => by fin_cases i <;> simp [hp.le, hp1]
     chance_sum := by simp
     after_nonneg := fun i => by fin_cases i <;> simp
     after_le := fun i => by fin_cases i <;> simp
     mean := by simp }, 0, by simpa using hp, by simpa using hτ⟩

theorem screen_refuses_none {τ : ℝ} (hτ : τ ≤ 1) {pass : ℝ → Prop} :
    (∀ p, 0 < p → p ≤ 1 → ∀ (n : ℕ) (E : Evidence n p), E.Grants τ → pass p) ↔ ∀ p, 0 < p → p ≤ 1 → pass p := by
  refine ⟨fun h p hp hp1 => ?_, fun h p hp hp1 _ _ _ => h p hp hp1⟩
  obtain ⟨E, hE⟩ := exists_evidence hp hp1 hτ
  exact h p hp hp1 2 E hE

theorem own_standard_refuses {p τ : ℝ} (hp : 0 < p) (hpτ : p < τ) (hτ : τ ≤ 1) :
    ¬ τ ≤ p ∧ ∃ E : Evidence 2 p, E.Grants τ :=
  ⟨not_le.2 hpτ, exists_evidence hp (hpτ.le.trans hτ) hτ⟩

theorem retrial_iff {π s α c₁ c₂ h : ℝ} (hc : 0 < α * c₁ + s * c₂) :
    0 < π * (s * c₂) - (1 - π) * (α * c₁) - h ↔ (α * c₁ + h) / (α * c₁ + s * c₂) < π := by
  rw [div_lt_iff₀ hc]
  constructor <;> intro h <;> linarith

theorem retrial_sure {π c₁ c₂ h : ℝ} :
    π * (1 * c₂) - (1 - π) * (1 * c₁) - h = CriminalProcedure.reopenGain π c₁ c₂ h := by
  unfold CriminalProcedure.reopenGain
  ring

theorem plea_deters_iff {G π K δ π₀ c S : ℝ} (hc : 0 < c) (hδ : π₀ < π * (1 - δ)) :
    G - π * K - π * (1 - δ) * (c * S) ≤ -(π₀ * (c * S)) ↔ (G - π * K) / (c * (π * (1 - δ) - π₀)) ≤ S := by
  rw [div_le_iff₀ (mul_pos hc (sub_pos.2 hδ))]
  constructor <;> intro h <;> linarith

theorem plea_deters_never {G π K δ π₀ c S : ℝ} (hc : 0 < c) (hS : 0 ≤ S) (hδ : π * (1 - δ) ≤ π₀) (hG : π * K < G) :
    ¬ G - π * K - π * (1 - δ) * (c * S) ≤ -(π₀ * (c * S)) := by
  have := mul_le_mul_of_nonneg_right hδ (mul_nonneg hc.le hS)
  intro h
  linarith

theorem plea_sanction_mono {G π K δ δ' π₀ c : ℝ} (hc : 0 < c) (hπ : 0 < π) (hG : π * K < G) (hd : δ < δ')
    (hδ : π₀ < π * (1 - δ')) : (G - π * K) / (c * (π * (1 - δ) - π₀)) < (G - π * K) / (c * (π * (1 - δ') - π₀)) := by
  have : π * (1 - δ') < π * (1 - δ) := mul_lt_mul_of_pos_left (by linarith) hπ
  exact div_lt_div_of_pos_left (sub_pos.2 hG) (mul_pos hc (sub_pos.2 hδ)) (mul_lt_mul_of_pos_left (by linarith) hc)

theorem decide_weak {ι : Type*} {J : Finset ι} {v b c : ι → ℝ} {g q wc wr x y L : ℝ} (hg1 : g ≤ 1) (hq1 : q ≤ 1)
    (hwr : 0 ≤ wr) (hL : 0 ≤ L) (hv : ∀ j ∈ J, 0 ≤ v j) (hc : ∀ j ∈ J, 0 ≤ c j)
    (hxy : x ≤ y) (h1 : ∀ j ∈ J, x - L ≤ b j - c j) (h2 : ∀ j ∈ J, x ≤ b j)
    (hm : wr * ((1 - g) * (1 - q)) * L + ∑ j ∈ J, v j * c j ≤ wc * (g * q) * L) :
    ∀ φ, Chooser φ → wc * (g * φ (x - L) + (1 - g) * φ x) + wr * φ y + ∑ j ∈ J, v j * φ (b j) ≤
      wc * (g * (q * φ x + (1 - q) * φ (x - L)) + (1 - g) * φ x) +
        wr * ((1 - (1 - g) * (1 - q)) * φ y + (1 - g) * (1 - q) * φ (y - L)) + ∑ j ∈ J, v j * φ (b j - c j) := by
  intro φ hφ
  have := LossMadeGood.losers_weak (J := insertNone J) (v := fun o => o.elim (wr * ((1 - g) * (1 - q))) v)
    (b := fun o => o.elim y b) (c := fun o => o.elim L c) (w := wc * (g * q)) (x := x) (L := L) ?_ ?_ hL ?_ ?_ ?_ φ hφ
  · simp only [Finset.sum_insertNone, Option.elim_none, Option.elim_some] at this
    linarith
  · rw [Finset.forall_mem_insertNone]
    exact ⟨mul_nonneg hwr (mul_nonneg (by linarith) (by linarith)), hv⟩
  · rw [Finset.forall_mem_insertNone]
    exact ⟨hL, hc⟩
  · rw [Finset.forall_mem_insertNone]
    exact ⟨by simpa using hxy, h1⟩
  · rw [Finset.forall_mem_insertNone]
    exact ⟨hxy, h2⟩
  · simp only [Finset.sum_insertNone, Option.elim_none, Option.elim_some]
    exact hm

theorem decide_total {g q wc wr x y L c : ℝ} :
    wc * (g * (x - L) + (1 - g) * x) + wr * y <
        wc * (g * (q * x + (1 - q) * (x - L)) + (1 - g) * x) +
          wr * ((1 - (1 - g) * (1 - q)) * y + (1 - g) * (1 - q) * (y - L)) - c ↔
      wr * ((1 - g) * (1 - q)) * L + c < wc * (g * q) * L := by
  constructor <;> intro h <;> linarith

def majority (p x : ℝ) : ℝ := p * (1 - (1 - x) ^ 2) + (1 - p) * x ^ 2

theorem majority_iff {p x : ℝ} : p ≤ majority p x ↔ p * (1 - x) ^ 2 ≤ (1 - p) * x ^ 2 := by
  unfold majority
  constructor <;> intro h <;> linarith

theorem beside_three_quarters_iff {x : ℝ} (hx : x ≤ 1) : 3 / 4 ≤ majority (3 / 4) x ↔ (3 - √3) / 2 ≤ x := by
  rw [majority_iff]
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h0 : 0 ≤ √3 := Real.sqrt_nonneg 3
  have e : (1 - 3 / 4) * x ^ 2 - 3 / 4 * (1 - x) ^ 2 = 1 / 2 * ((x - (3 - √3) / 2) * ((3 + √3) / 2 - x)) := by
    linear_combination (-1 / 8 : ℝ) * h3
  have hpos : 0 < (3 + √3) / 2 - x := by linarith
  constructor
  · intro h
    by_contra hlt
    have := mul_neg_of_neg_of_pos (sub_neg.2 (not_le.1 hlt)) hpos
    linarith
  · intro h
    have := mul_nonneg (sub_nonneg.2 h) hpos.le
    linarith

end Lex.HearingRules
