import Lex.Clauses.Tax_1
import Lex.UnequalShifts
import Lex.TaxSchedules
import Lex.TaxFinance
import Lex.QuickWins
import Lex.JointTaxLabour
import Lex.BasicIncome

open Finset

namespace Lex
namespace Clauses
namespace Tax

section X15

def X15_1 (h tp : ℝ) : Prop := tp = h

theorem X15_1_iff (β h R x τ t tp : ℝ) :
    X15_1 h tp ↔ ∀ tp', Lex.Tax.surplus β h R x tp' τ t ≤ Lex.Tax.surplus β h R x tp τ t := by
  constructor
  · intro e tp'
    rw [e]
    by_cases hne : tp' = h
    · rw [hne]
    · exact (TaxBases.excise_loss hne).le
  · intro H
    by_contra hne
    exact absurd (H h) (not_le.2 (TaxBases.excise_loss hne))

variable {W : World} {C : Contract W}

def X15_3_before (C : Contract W) (G : Finset W.Being) (lN lP : C.Law) : Prop :=
  Contract.gsum C G id lN < Contract.gsum C G id lP

def X15_3 (C : Contract W) (G : Finset W.Being) (lN lP : C.Law) : Prop :=
  Contract.gsum C G id lN ≤ Contract.gsum C G id lP

theorem X15_3_iff {lN lP : C.Law} (G : Finset W.Being)
    (hout : ∀ s b, b ∉ G → C.welfare lN s b = C.welfare lP s b) (hnc : UnequalShifts.NoCrossing C G lN lP) :
    X15_3 C G lN lP ↔ C.Prefers lP lN :=
  (UnequalShifts.prefers_iff_noCrossing G hout hnc).symm

def X15_3_fix (C : Contract W) (G : Finset W.Being) (lN lP : C.Law) : Prop :=
  Contract.gsum C G id lN ≤ Contract.gsum C G id lP

theorem X15_3_fix_iff {lN lP : C.Law} (G : Finset W.Being)
    (hout : ∀ s b, b ∉ G → C.welfare lN s b = C.welfare lP s b) (hnc : UnequalShifts.NoCrossing C G lN lP) :
    X15_3_fix C G lN lP ↔ C.Prefers lP lN :=
  (UnequalShifts.prefers_iff_noCrossing G hout hnc).symm

theorem X15_3_gap {lN lP : C.Law} (G : Finset W.Being)
    (hout : ∀ s b, b ∉ G → C.welfare lN s b = C.welfare lP s b) (hnc : UnequalShifts.NoCrossing C G lN lP) :
    (X15_3_before C G lN lP ↔ C.Prefers lP lN) ↔ Contract.gsum C G id lN ≠ Contract.gsum C G id lP := by
  rw [← X15_3_fix_iff G hout hnc, X15_3_before, X15_3_fix]
  constructor
  · intro h heq
    exact absurd (h.2 heq.le) (lt_irrefl _ |> fun h' => by rw [heq]; exact h')
  · intro hne
    exact ⟨le_of_lt, fun h => lt_of_le_of_ne h hne⟩

theorem X15_3_gap_superior {lN lP : C.Law} (G : Finset W.Being)
    (hout : ∀ s b, b ∉ G → C.welfare lN s b = C.welfare lP s b) (hnc : UnequalShifts.NoCrossing C G lN lP)
    (heq : Contract.gsum C G id lN = Contract.gsum C G id lP) {g : W.Being} (hg : g ∈ G) {s : C.State}
    (hgain : C.welfare lN s g < C.welfare lP s g) : ¬ X15_3_before C G lN lP ∧ C.Superior lP lN :=
  ⟨fun h => by unfold X15_3_before at h; rw [heq] at h; exact lt_irrefl _ h,
    UnequalShifts.superior_of_noCrossing G hout hnc heq.le hg hgain⟩

end X15

section X20

def X20_1 (t : ℝ) : Prop := t = 0

theorem X20_1_iff {F : ℝ → ℝ} {p t mt mo d : ℝ} (hp : p ≠ 0)
    (hmt : ∀ m, F m - (1 + t) * p * m ≤ F mt - (1 + t) * p * mt) (hd : HasDerivAt F d mt)
    (hmo : ∀ m, m ≠ mo → F m - p * m < F mo - p * mo) :
    X20_1 t ↔ F mt - p * mt = F mo - p * mo := by
  constructor
  · intro ht
    rw [ht] at hmt
    simp only [add_zero, one_mul] at hmt
    by_cases hm : mt = mo
    · rw [hm]
    · exact absurd (hmt mo) (not_le.2 (hmo mt hm))
  · intro heq
    by_contra ht
    exact absurd heq (TaxBases.input_tax_loss hp ht hmt hd hmo).ne

def X20_2 (τ : ℝ) : Prop := τ = 0

theorem X20_2_iff {g gR β τ : ℝ} (hβ : 0 < β) (hg : 0 < g) :
    X20_2 τ ↔ ¬ (gR * (0 * τ / β) - g * (0 * τ / β + τ ^ 2 / (2 * β)) < 0) := by
  constructor
  · intro h; rw [h]; simp
  · intro h
    by_contra hτ
    exact h (TaxBases.grt_long_run (gR := gR) (γ := 0) hβ hg hτ).1

end X20

section X22

def X22_1 (t : ℝ) : Prop := t = 0

theorem X22_1_iff {t : ℝ} (ht : 0 ≤ t) :
    X22_1 t ↔ ∀ vb vs : ℝ, 0 < vb - vs → TaxBases.saleSurplus vb vs t = vb - vs := by
  constructor
  · intro h vb vs hg
    rw [h]; exact (TaxBases.transfer_tax_blocks (t := 1 + (vb - vs)) hg (by linarith)).2
  · intro H
    by_contra hne
    have htp : 0 < t := lt_of_le_of_ne ht (Ne.symm hne)
    have hb := (TaxBases.transfer_tax_blocks (vb := t / 2) (vs := 0) (t := t) (by linarith) (by linarith)).1
    have := H (t / 2) 0 (by linarith)
    rw [hb] at this
    linarith

end X22

section X5

def X5_6 (v : ℕ → ℝ → ℝ) (n : ℕ) (c y : ℕ → ℝ) : Prop :=
  ∀ k, k < n → c k - v (k + 1) (y k) ≤ c (k + 1) - v (k + 1) (y (k + 1)) ∧
    c (k + 1) - v k (y (k + 1)) ≤ c k - v k (y k)

theorem X5_6_iff {v : ℕ → ℝ → ℝ} {n : ℕ} {c y : ℕ → ℝ} (hsc : TaxBases.SingleCrossing v)
    (hy0 : ∀ k, 0 ≤ y k) (hmono : Monotone y) :
    X5_6 v n c y ↔ TaxBases.ICn v n c y := by
  constructor
  · intro h

    set c' : ℕ → ℝ := fun k => if k ≤ n then c k else c n
    set y' : ℕ → ℝ := fun k => if k ≤ n then y k else y n
    have hy0' : ∀ k, 0 ≤ y' k := fun k => by simp only [y']; split_ifs <;> exact hy0 _
    have hmono' : Monotone y' := by
      intro a b hab
      simp only [y']
      split_ifs with h1 h2 h2
      · exact hmono hab
      · exact hmono h1
      · omega
      · exact le_rfl
    have hadj : ∀ k, c' k - v (k + 1) (y' k) ≤ c' (k + 1) - v (k + 1) (y' (k + 1)) := by
      intro k
      simp only [c', y']
      split_ifs <;> first
        | exact (h k (by omega)).1
        | omega
        | exact le_rfl
        | (have e : k = n := by omega
           subst e; exact le_rfl)
    have hadj' : ∀ k, c' (k + 1) - v k (y' (k + 1)) ≤ c' k - v k (y' k) := by
      intro k
      simp only [c', y']
      split_ifs <;> first
        | exact (h k (by omega)).2
        | omega
        | exact le_rfl
        | (have e : k = n := by omega
           subst e; exact le_rfl)
    intro i hi j hj
    have ec : ∀ k, k ≤ n → c' k = c k := fun k hk => if_pos hk
    have ey : ∀ k, k ≤ n → y' k = y k := fun k hk => if_pos hk
    rcases le_total i j with hij | hji
    · have := TaxBases.upward_local_global hsc hy0' hmono' hadj' hij
      rwa [ec i hi, ec j hj, ey i hi, ey j hj] at this
    · have := TaxBases.downward_local_global hsc hy0' hmono' hadj hji
      rwa [ec i hi, ec j hj, ey i hi, ey j hj] at this
  · intro h k hk
    exact ⟨h (k + 1) (by omega) k hk.le, h k hk.le (k + 1) (by omega)⟩

def X5_7 (τ τs : ℝ) : Prop := τ ≤ τs

theorem X5_7_iff {Z e zb τs τ : ℝ} (hZ : 0 < Z) (he : 0 < e) (hzb : 0 < zb) (hτs : τs < 1)
    (hgap : zb < Z * (1 - τs) ^ e)
    (hbound : τs = 1 / (1 + (Z * (1 - τs) ^ e / (Z * (1 - τs) ^ e - zb)) * e)) (hτ : τ < 1) :
    X5_7 τ τs ↔ ¬ (τs < τ ∧ τ * (Z * (1 - τ) ^ e - zb) ≤ τs * (Z * (1 - τs) ^ e - zb)) := by
  constructor
  · rintro h ⟨hlt, _⟩
    exact absurd h (not_le.2 hlt)
  · intro h
    by_contra hc
    exact h ⟨lt_of_not_ge hc, TaxSchedules.ds_bound_max hZ he hzb hτs hgap hbound hτ⟩

def X5_8 (te t : ℝ) : Prop := t = te

theorem X5_8_iff {σ : Type*} [Fintype σ] {q : σ → ℝ} {R : ℝ} (hq : ∑ s, q s * R = 1) (te tg t : ℝ)
    (X : σ → ℝ) (hv : TaxFinance.valueOf q X ≠ 0) :
    X5_8 te t ↔
      TaxFinance.valueOf q X - TaxFinance.valueOf q (fun s => t * TaxFinance.excess R 0 X s) =
        TaxFinance.valueOf q X - te * TaxFinance.valueOf q X -
          TaxFinance.valueOf q (fun s => tg * TaxFinance.excess R (TaxFinance.valueOf q X) X s) := by
  rw [TaxFinance.carry_capital (R := R) t X, TaxFinance.carry_lex hq te tg X]
  unfold X5_8
  constructor
  · intro h; rw [h]
  · intro h
    have : (t - te) * TaxFinance.valueOf q X = 0 := by linarith
    rcases mul_eq_zero.1 this with h1 | h1
    · linarith
    · exact absurd h1 hv

end X5

section X6

def X6_3 (t r : ℝ) : Prop := t + r < 1

theorem X6_3_iff {G t r w k : ℝ} (hk : 0 < k) (hw : 0 < w) :
    X6_3 t r ↔ ∃ h, 0 < h ∧ ∀ h', 0 ≤ h' → JointTaxLabour.util G (t + r) w k h' ≤ JointTaxLabour.util G (t + r) w k h :=
  (JointTaxLabour.works_iff hk hw).symm

def X6_5 (G w t y n : ℝ) : Prop := n = (1 - t) * G + (1 - t - w) * y

theorem X6_5_iff (G w t y n : ℝ) :
    X6_5 G w t y n ↔ n = QuickWins.netFree ((1 - t) * G) (t + w) y := by
  rw [← QuickWins.netTaxed_eq]
  unfold X6_5 QuickWins.netTaxed
  constructor <;> intro h <;> rw [h] <;> ring

end X6

section X49

def X49_1 (w q : ℝ) : Prop := w ≤ q

theorem X49_1_iff {X w q : ℝ} (hq : 0 < q) (hw : 0 < w) :
    X49_1 w q ↔ ∀ p, (BasicIncome.autoC X w q).Justified p ↔ p = w := by
  constructor
  · exact (BasicIncome.automation_verdict (X := X) hq hw).1
  · intro H
    by_contra hc
    have hqw : q < w := lt_of_not_ge hc
    have := (H (w - q)).1 (BasicIncome.keepWork_justified hq hqw)
    linarith

def X49_2_before (w q : ℝ) : Prop := 2 * q < w

def X49_2 (w q : ℝ) : Prop := 2 * q ≤ w

def X49_2_fix (w q : ℝ) : Prop := 2 * q ≤ w

theorem X49_2_fix_iff {X w q : ℝ} (hq : 0 < q) (hw : 0 < w) :
    X49_2_fix w q ↔ ∀ p, (BasicIncome.autoC X w q).Justified p ↔ p = w - q := by
  have hv := BasicIncome.automation_verdict (X := X) hq hw
  constructor
  · exact hv.2.2
  · intro H
    by_contra hc
    have h2 : w < 2 * q := lt_of_not_ge hc
    rcases le_or_gt w q with hwq | hqw
    · have := (H w).1 ((hv.1 hwq w).2 rfl); linarith
    · have := (H w).1 (((hv.2.1 hqw h2) w).2 (Or.inr rfl)); linarith

theorem X49_2_iff {X w q : ℝ} (hq : 0 < q) (hw : 0 < w) :
    X49_2 w q ↔ ∀ p, (BasicIncome.autoC X w q).Justified p ↔ p = w - q :=
  X49_2_fix_iff hq hw

theorem X49_2_gap {X w q : ℝ} (hq : 0 < q) (hw : 0 < w) :
    (X49_2_before w q ↔ ∀ p, (BasicIncome.autoC X w q).Justified p ↔ p = w - q) ↔ w ≠ 2 * q := by
  rw [← X49_2_fix_iff hq hw, X49_2_before, X49_2_fix]
  constructor
  · intro h heq
    exact absurd (h.2 heq.symm.le) (by rw [heq]; exact lt_irrefl _)
  · intro hne
    exact ⟨le_of_lt, fun h => lt_of_le_of_ne h (Ne.symm hne)⟩

end X49

section X52

def X52 (g g' ε κ : ℝ) : Prop := g < (1 - ε) * g' - κ

theorem X52_iff (g g' ε κ : ℝ) : X52 g g' ε κ ↔ g + κ < (1 - ε) * g' :=
  BasicIncome.workTest_value_iff

end X52

end Tax
end Clauses
end Lex
