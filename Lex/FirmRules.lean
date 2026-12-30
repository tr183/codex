import Lex.LossMadeGood
import Lex.DerivedRMXII
import Lex.Polities
import Lex.CoreExtSites

namespace Lex.FirmRules

open Finset

section Sites

open Classical

variable {W : World} {C : Contract W} {S : CoreExtSites.Sited W} {terr : C.Level → Set S.Site}

theorem electorate_sites (hT : CoreExtSites.TerritorialS C S terr) (t : C.Task) (j : C.Level) (E : Finset W.Being)
    (b : W.Being) : b ∈ Contract.electorate C t j E ↔ b ∈ E ∧ b ∈ C.affected t ∧ S.site b ∈ terr j ∧ W.party b := by
  unfold Contract.electorate
  rw [Finset.mem_filter, hT.scope_eq]

theorem same_site_same_electorate (hT : CoreExtSites.TerritorialS C S terr) {t : C.Task} {E : Finset W.Being}
    {b b' : W.Being} (hp : S.site b = S.site b') (hE : b ∈ E) (hE' : b' ∈ E) (ha : b ∈ C.affected t)
    (ha' : b' ∈ C.affected t) (hb : W.party b) (hb' : W.party b') (j : C.Level) :
    b ∈ Contract.electorate C t j E ↔ b' ∈ Contract.electorate C t j E := by
  rw [electorate_sites hT, electorate_sites hT, hp]
  exact ⟨fun h => ⟨hE', ha', h.2.2.1, hb'⟩, fun h => ⟨hE, ha, h.2.2.1, hb⟩⟩

end Sites

section Guarantee

open Concentration

variable {ι : Type*} {P : Finset ι} {w b D c : ι → ℝ} {p p' : ℝ}

theorem guarantee_all (hw : ∀ i ∈ P, 0 ≤ w i) (hp' : p' ≤ 1) (hD : ∀ i ∈ P, 0 < D i) (hc : ∀ i ∈ P, 0 ≤ c i)
    (hcD : ∀ i ∈ P, c i ≤ D i) (hm : ∀ i ∈ P, (1 - p') * c i ≤ (p - p') * D i) :
    ∀ φ, Chooser φ → ∑ i ∈ P, w i * lv φ p (b i) (b i - D i) ≤ ∑ i ∈ P, w i * lv φ p' (b i - c i) (b i - D i) :=
  fun _ hφ => sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
    (DerivedRMXII.lottery_treaty hφ hp' (hD i hi) (hc i hi) (hcD i hi) (hm i hi)) (hw i hi)

theorem guarantee_moved {u e m r : ι → ℝ} (hw : ∀ i ∈ P, 0 ≤ w i) (hp' : p' ≤ 1) (hD : ∀ i ∈ P, 0 < D i)
    (hc : ∀ i ∈ P, 0 ≤ c i) (hcD : ∀ i ∈ P, c i ≤ D i) (hm : ∀ i ∈ P, (1 - p') * c i ≤ (p - p') * D i)
    (h0 : ∀ i ∈ P, 0 ≤ m i) (hr : ∀ i ∈ P, 0 ≤ u i * r i) (hur : ∀ i ∈ P, u i * r i ≤ (1 - p') * w i)
    (he : ∀ i ∈ P, b i - c i + m i ≤ e i) :
    ∀ φ, Chooser φ → ∑ i ∈ P, w i * lv φ p (b i) (b i - D i) + ∑ i ∈ P, u i * φ (e i) ≤
      ∑ i ∈ P, w i * lv φ p' (b i - c i + m i) (b i - D i) +
        ∑ i ∈ P, u i * (r i * φ (e i - m i) + (1 - r i) * φ (e i)) := by
  intro φ hφ
  refine (add_le_add (guarantee_all hw hp' hD hc hcD hm φ hφ) le_rfl).trans ?_
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have := LossMadeGood.part_moved (hr i hi) (hur i hi) (h0 i hi) (he i hi) φ hφ
  rw [add_sub_cancel_right] at this
  unfold lv
  linarith

end Guarantee

theorem deterred_iff {θ Rh Rs k μ l : ℝ} (hθ : θ < 1) :
    Finance.riskGain θ Rh Rs k + μ - l < 0 ↔ Finance.kStar θ Rh Rs + μ / (1 - θ) - l / (1 - θ) < k := by
  rw [add_sub_assoc, Finance.bad_deterred_iff hθ, sub_div, add_sub_assoc]

theorem kept_iff {v k c d : ℝ} : -(d * c) < v - k ↔ k < v + d * c := by
  constructor <;> intro h <;> linarith

theorem money_debt_never {c d : ℝ} (hc : 0 ≤ c) (hd : d ≤ 1) : ¬ -(d * c) < 0 - c := by
  have := mul_le_mul_of_nonneg_right hd hc
  intro h
  linarith

theorem half_refuses {n k : ℕ} (hk : k ≤ n) : k < n - k ↔ 2 * k < n := by omega

theorem term_grows {c l π T : ℝ} (hπ : 0 < π) :
    (c ≤ π * T + l ↔ (c - l) / π ≤ T) ∧ (c ≤ π * T ↔ (c - l) / π + l / π ≤ T) := by
  constructor
  · rw [div_le_iff₀ hπ]; constructor <;> intro h <;> linarith
  · rw [← add_div, sub_add_cancel, div_le_iff₀ hπ, mul_comm T]

theorem audit_beyond_best {ι : Type*} {y t F : ι → ℝ} {net : ℝ → ℝ} {G p p' : ℝ} {n : ℕ} (hF : ∀ i, 0 ≤ F i)
    (hp : p ≤ p') (hbest : net p' ≤ net p) (i : ι) :
    y i - min (t i) (p' * F i) - (G - net p') / n ≤ y i - min (t i) (p * F i) - (G - net p) / n ∧
      (0 < n → net p' < net p →
        y i - min (t i) (p' * F i) - (G - net p') / n < y i - min (t i) (p * F i) - (G - net p) / n) := by
  have h1 : min (t i) (p * F i) ≤ min (t i) (p' * F i) := min_le_min le_rfl (mul_le_mul_of_nonneg_right hp (hF i))
  refine ⟨?_, fun hn hlt => ?_⟩
  · have : (G - net p) / n ≤ (G - net p') / n := div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg n)
    linarith
  · have : (G - net p) / n < (G - net p') / n := div_lt_div_of_pos_right (by linarith) (Nat.cast_pos.2 hn)
    linarith

end Lex.FirmRules
