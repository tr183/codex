import Lex.LambdaRatiosII
import Lex.TradeII
import Lex.Treaties
import Lex.IPII
import Lex.Securities
import Lex.Supermajority
import Lex.GlobalGoods

namespace Lex
namespace Clauses

section I63

def I63_1_fix (lam A t : ℝ) : Prop := LambdaRatios.Passes lam (t * A - t ^ 2 / 2) (t * A - 3 * t ^ 2 / 2)

theorem I63_1_fix_iff {lam A t : ℝ} (ht : 0 < t) (hA : 3 * t < 2 * A) :
    I63_1_fix lam A t ↔ lam < (2 * A - t) / (2 * A - 3 * t) := by
  have hL : 0 < t * A - 3 * t ^ 2 / 2 := by nlinarith
  rw [I63_1_fix, LambdaRatios.passes_iff_lt_ratio hL, LambdaRatios.duty_ratio ht hA]

def I63_1 (lam A t : ℝ) : Prop := I63_1_fix lam A t

theorem I63_1_iff {lam A t : ℝ} (ht : 0 < t) (hA : 3 * t < 2 * A) :
    I63_1 lam A t ↔ lam < (2 * A - t) / (2 * A - 3 * t) := I63_1_fix_iff ht hA

theorem I63_1_gap {α pw t : ℝ} (ht : 0 < t) (hpw : 0 ≤ pw) (himp : 0 < α - 2 * pw - 2 * t) :
    ¬ ∀ lam, LambdaRatios.Admitted lam → I63_1_fix lam (α - pw) t :=
  fun h => LambdaRatios.duty_not_holds ht hpw himp fun lam hl => h lam hl

def I63_2 (δ πP πD πM q : ℝ) : Prop := (1 - δ) * (πD - πP) < δ * q * (πM - πD)

theorem I63_2_iff {δ πP πD πM q : ℝ} (h1 : δ < 1) :
    I63_2 δ πP πD πM q ↔ Antitrust.stream δ πD < Antitrust.predValue δ πP πD πM q :=
  (TradeII.dumping_predatory_iff h1).symm

def I63_5 (π h k : ℝ) : Prop := k = h / π

theorem I63_5_iff {π h k : ℝ} (hπ : 0 < π) : I63_5 π h k ↔ ∀ g, 0 < g - π * k ↔ h < g :=
  (Treaties.proportionate_unique hπ).symm

end I63

section I65

def I65_2 : Prop := ∀ ρ q : ℝ, 0 < ρ → ρ < 1 / 2 → ρ ≤ q → Majority.panelErr ρ < q

theorem I65_2_iff : I65_2 ↔ True :=
  iff_true_intro fun _ _ h0 h1 hq => TradeII.lot_beats_party h0 h1 hq

end I65

section I66

def I66_1 (T μ e₁ e₂ : ℝ) : Prop := (1 - μ) * ((e₁ - e₂) ^ 2 / 2) < T

theorem I66_1_iff (T μ e₁ e₂ : ℝ) : I66_1 T μ e₁ e₂ ↔ 0 < TradeII.unionNet T μ e₁ e₂ := by
  unfold I66_1 TradeII.unionNet; constructor <;> intro h <;> linarith

end I66

section I67

def I67_4 (g : ℝ) : Prop := 0 < g

theorem I67_4_iff (w : IP.Work) {g : ℝ} (hπ : 0 < w.prof) (h : w.own < w.cost) :
    I67_4 g ↔ w.surplus w.least < (w.withException 0 g).surplus (w.withException 0 g).least := by
  rw [IPII.medicine_licence_iff w hπ hπ h, mul_zero, I67_4]
  exact (mul_pos_iff_of_pos_right hπ).symm

end I67

section I68

def I68_2 (V aH aF : ℝ) : Prop := ∃ σ, aF ≤ σ * V ∧ aH ≤ (1 - σ) * V

theorem I68_2_iff {V aH aF : ℝ} (hV : 0 < V) : I68_2 V aH aF ↔ aH + aF ≤ V :=
  Securities.share_exists_iff hV

end I68

section I10

def I10_1 (n q : ℕ) (a b : ℝ) : Prop := (a + b) * ((q : ℝ) - 1) ≤ a * n ∧ a * n < (a + b) * q

theorem I10_1_iff {σ : Type*} {S : Finset σ} {pr : σ → ℝ} {cnt : σ → ℕ} {n : ℕ} (hpr : ∀ s ∈ S, 0 ≤ pr s)
    (hcnt : ∀ s ∈ S, cnt s ≤ n) {a b : ℝ} (ha : 0 ≤ a) (hab : 0 ≤ a + b)
    (hpos : ∀ k ≤ n, 0 < Supermajority.mass S pr cnt k) {q : ℕ} (hq : q ≤ n + 1) :
    I10_1 n q a b ↔ Supermajority.Optimal S pr cnt n a b 0 q ∧ a * n < (a + b) * q := by
  rw [Supermajority.optimal_iff hpr hcnt hab hpos hq]
  unfold Supermajority.AtThreshold I10_1
  simp only [add_zero]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨Or.inr h1, Or.inr h2.le⟩, h2⟩
  · rintro ⟨⟨h1, -⟩, h2⟩
    refine ⟨?_, h2⟩
    rcases h1 with h | h
    · subst h; push_cast; nlinarith [mul_nonneg ha (Nat.cast_nonneg (α := ℝ) n)]
    · exact h

end I10

section I69

def I69_3 (V p₁ p₂ c : ℝ) : Prop := c < V * (1 - p₁) * p₂

theorem I69_3_iff (V p₁ p₂ c : ℝ) : I69_3 V p₁ p₂ c ↔ V * p₁ < V * (1 - (1 - p₁) * (1 - p₂)) - c :=
  (GlobalGoods.second_project_iff V p₁ p₂ c).symm

def I71_2 {σ : Type*} (S : Finset σ) (π : σ → ℝ) (X : σ → ℝ) (d κ : ℝ) : Prop :=
  κ < ∑ s ∈ S, π s * max (X s - d) 0

theorem I71_2_iff {σ : Type*} {S : Finset σ} {π : σ → ℝ} (hm : ∑ s ∈ S, π s = 1) (X : σ → ℝ) (d κ : ℝ) :
    I71_2 S π X d κ ↔ d < ∑ s ∈ S, π s * max (X s) d - κ :=
  (GlobalGoods.moratorium_iff hm X d κ).symm

end I69

end Clauses
end Lex
