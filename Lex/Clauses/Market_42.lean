import Lex.Health
import Lex.RankFree
import Lex.StatusProxies
import Lex.VeilRanked
import Lex.ChoicesSettled

open Finset Filter

namespace Lex
namespace Clauses
namespace Market

def M95_2 (α v k : ℝ) : Prop := Health.Recommends α v k 0

theorem M95_2_iff {α v k : ℝ} (hα : 0 < α) : M95_2 α v k ↔ k ≤ v :=
  Health.neutral_aligns hα

def M96_1 {ι : Type*} (U : Finset ι) (g c : ι → ℝ) (k : ℝ) : Prop :=
  ∀ S ⊆ U, ∑ i ∈ S, (g i - k * c i) ≤ ∑ i ∈ U.filter (fun i => k * c i ≤ g i), (g i - k * c i)

theorem M96_1_iff {ι : Type*} (U : Finset ι) (g c : ι → ℝ) (k : ℝ) : M96_1 U g c k ↔ True := by
  classical
  refine iff_true_intro fun S hS => ?_
  have e : U.filter (fun i => k * c i ≤ g i) = U.filter (fun i => 0 ≤ g i - k * c i) :=
    Finset.filter_congr fun i _ => by rw [sub_nonneg]
  rw [e]
  convert Health.package_optimal U S hS g c k

def M97_6 (S : RankFree.Sale) : Prop :=
  S.c ≤ S.p → S.p ≤ S.g →
    ∀ φ, Chooser φ → φ S.uS + φ S.uP ≤ φ (S.uS + S.e) + φ (S.uP + S.G)

theorem M97_6_iff (S : RankFree.Sale) : M97_6 S ↔ True := by
  refine iff_true_intro fun h1 h2 => (RankFree.Sale.sale_iff S).2 ⟨?_, le_trans h1 h2⟩
  have he : 0 ≤ S.e := by unfold RankFree.Sale.e; linarith
  have hG : 0 ≤ S.G := by unfold RankFree.Sale.G; linarith
  exact le_min (le_trans (min_le_left _ _) (by linarith)) (le_trans (min_le_right _ _) (by linarith))

def M98_1 {ι : Type*} (U : Finset ι) (b : ι → ℝ) (c e : ℝ) : Prop :=
  U.filter (fun i => c ≤ b i + e) = U.filter (fun i => 0 ≤ b i + e - c)

theorem M98_1_iff {ι : Type*} (U : Finset ι) (b : ι → ℝ) (c e : ℝ) : M98_1 U b c e ↔ True :=
  iff_true_intro (Health.subsidy_implements U b c e)

def M98_2 {ι : Type*} (U : Finset ι) (f : ι → ℝ) (E : ℝ) : Prop :=
  ∑ i ∈ U.filter (fun i => ¬ 0 ≤ f i), (-f i) < E

theorem M98_2_iff {ι : Type*} (U : Finset ι) (f : ι → ℝ) (E : ℝ) :
    M98_2 U f E ↔ ∑ i ∈ U.filter (fun i => 0 ≤ f i), f i < ∑ i ∈ U, f i + E :=
  (Health.mandate_beats_subsidy_iff U f E).symm

def M98_5 (α x y cg cw : ℝ) : Prop :=
  α * x = y → cw ≤ cg → ∀ φ, Chooser φ → φ (cw - x) + φ cg ≤ φ (cg - y) + φ cw

theorem M98_5_iff {α x y cg cw : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hx : 0 ≤ x) : M98_5 α x y cg cw ↔ True :=
  iff_true_intro fun heq hc _ hφ =>
    StatusProxies.guardian_sanction_prefers hφ hc (by rw [← heq]; exact mul_nonneg hα.le hx)
      (StatusProxies.ward_sanction_dearer hα hα1 hx heq)

def M99_2 (σ k d h n : ℝ) : Prop := (n - σ * k) * d < (1 - σ) * k * h

theorem M99_2_iff (σ k d h n : ℝ) : M99_2 σ k d h n ↔ Health.costQuarantine n d < Health.costIsolate σ k d h :=
  Health.quarantine_better_iff.symm

def M99_3 (u : ℝ → ℝ) (w d p : ℝ) : Prop := (1 - p) * u w + p * u (w - d) ≤ u (w - p * d)

theorem M99_3_iff {u : ℝ → ℝ} (hu : ConcaveOn ℝ Set.univ u) {w d p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    M99_3 u w d p ↔ True :=
  iff_true_intro (Health.compensation_preferred hu hp0 hp1)

def M99_5 (π H L : ℝ) : Prop := L ≤ π * H

theorem M99_5_iff {w π H L : ℝ} (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) :
    M99_5 π H L ↔ ∀ φ : ℝ → ℝ, Chooser φ → VeilRanked.valFines φ w π H ≤ VeilRanked.valConf φ w L :=
  (VeilRanked.confinement_iff hπ0 hπ1).symm

def M99_5n (π H L : ℝ) : Prop := π = 0 ∨ H ≤ L

theorem M99_5n_iff {w π H L : ℝ} (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) (hL : 0 ≤ L) :
    M99_5n π H L ↔ ∀ φ : ℝ → ℝ, Chooser φ → VeilRanked.valConf φ w L ≤ VeilRanked.valFines φ w π H :=
  (VeilRanked.fines_iff hπ0 hπ1 hL).symm

def M99_5s (π H L : ℝ) : Prop := π * H < L ∧ L < H ∧ 0 < π

theorem M99_5s_iff {w π H L : ℝ} (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) (hL : 0 ≤ L) :
    M99_5s π H L ↔ (¬ (∀ φ : ℝ → ℝ, Chooser φ → VeilRanked.valFines φ w π H ≤ VeilRanked.valConf φ w L) ∧
        ¬ (∀ φ : ℝ → ℝ, Chooser φ → VeilRanked.valConf φ w L ≤ VeilRanked.valFines φ w π H)) :=
  (VeilRanked.confinement_split_iff hπ0 hπ1 hL).symm

def M99_5m {ι : Type*} (s : Finset ι) (L : ℝ) (π H : ι → ℝ) : Prop := L ≤ ∑ i ∈ s, π i * H i

theorem M99_5m_iff {ι : Type*} (s : Finset ι) {w L : ℝ} (π H : ι → ℝ) (hπ : ∀ i ∈ s, 0 ≤ π i) (hL : 0 ≤ L)
    (hH : ∀ i ∈ s, L ≤ H i) (hpos : ∀ i ∈ s, 0 < H i) :
    M99_5m s L π H ↔ ∀ φ : ℝ → ℝ, Chooser φ → φ w + ∑ i ∈ s, (π i * φ (w - H i) + (1 - π i) * φ w) ≤
      φ (w - L) + ∑ _i ∈ s, φ w :=
  (ChoicesSettled.confinement_many s π H hπ hL hH hpos).symm

end Market
end Clauses
end Lex
