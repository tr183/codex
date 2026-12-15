import Lex.Clauses.Qual.FeaturesCivil
import Lex.Associations
import Lex.Regulation
import Lex.PropertyII

open Finset

namespace Lex
namespace Clauses
namespace Qual
namespace Civil

variable {W : World} {C : Contract W}

section V193

def V193_2 (C : Contract W) : Prop :=
  ∀ (lN lE : C.Law) (R : Finset W.Being) (e : ℝ) (base loss : C.State → W.Being → ℝ),
    Contract.ExitCap C lN lE R e base loss → lE ∈ C.feasible → (∃ s, ∃ r ∈ R, e < loss s r) → ¬ C.Justified lN

theorem V193_2_iff (C : Contract W) : V193_2 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ h hE hgap => Associations.noResignation_not_justified h hE hgap

def V193_2w (C : Contract W) : Prop :=
  ∀ (lN lE : C.Law) (R : Finset W.Being) (e : ℝ) (base loss : C.State → W.Being → ℝ),
    Contract.ExitCap C lN lE R e base loss → C.Prefers lE lN

theorem V193_2w_iff (C : Contract W) : V193_2w C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ h => h.prefers

def V193_2s (C : Contract W) : Prop :=
  ∀ (lN lE : C.Law) (R : Finset W.Being) (e : ℝ) (base loss : C.State → W.Being → ℝ),
    Contract.ExitCap C lN lE R e base loss → ∀ g, W.actor g → R.Nonempty →
      (∀ s, C.bad s g → ∀ r ∈ R, e < loss s r) → C.Superior lE lN

theorem V193_2s_iff (C : Contract W) : V193_2s C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ h _ hg hR hbad => Associations.resign_superior h hg hR hbad

end V193

section V194

open Associations

def V194_1 (v c n : ℝ) : Prop := ∃ f, 0 ≤ v - f ∧ 0 ≤ f / n - c

theorem V194_1_iff {v c n : ℝ} (hn : 0 < n) : V194_1 v c n ↔ c * n ≤ v := fee_admits_iff hn

def V194_1r (C : Contract W) [Nonempty C.State] : Prop :=
  ∀ (G : Finset W.Being) (k0 : C.State → ℝ) (lA lE : C.Law) (v c n x0 : ℝ), Contract.SharesGain C G lA lE →
    SurplusGap C G k0 lA lE (x0 + entrySurplus v c n) x0 → v < c * n → ¬ C.Justified lA

theorem V194_1r_iff (C : Contract W) [Nonempty C.State] : V194_1r C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ hS h hw => forcedAdmission_not_justified_of_sharesGain hS h.1 h.2.1 h.2.2 hw

def V194_2 (C : Contract W) : Prop :=
  ∀ (D : Disapproval C) (lX lF : C.Law) (b : W.Being), lF ∈ C.feasible → DisapprovalOnly D lX lF b →
    ¬ C.Justified lX

theorem V194_2_iff (C : Contract W) : V194_2 C ↔ True :=
  iff_true_intro fun D _ _ _ hF h => exclusionByDisapproval_not_justified D hF h.1 h.2.1 h.2.2

def V194_3 (C : Contract W) [Nonempty C.State] : Prop :=
  ∀ (G : Finset W.Being) (k0 : C.State → ℝ) (lN lD : C.Law) (g V e x0 : ℝ), Contract.SharesGain C G lN lD →
    SurplusGap C G k0 lN lD x0 (x0 + (min V e - g)) → g < min V e → ¬ C.Justified lN

theorem V194_3_iff (C : Contract W) [Nonempty C.State] : V194_3 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ hS h hlt => noDuty_not_justified_of_sharesGain hS h.1 h.2.1 h.2.2 hlt

theorem V194_3_line {g V e : ℝ} : 0 < min V e - g ↔ g < min V e := admitDuty_iff

def V194_4 (C : Contract W) [Nonempty C.State] : Prop :=
  ∀ (G : Finset W.Being) (k0 : C.State → ℝ) (lN lD : C.Law) (g V e x0 : ℝ), Contract.SharesGain C G lD lN →
    SurplusGap C G k0 lD lN (x0 + (min V e - g)) x0 → e < g → ¬ C.Justified lD

theorem V194_4_iff (C : Contract W) [Nonempty C.State] : V194_4 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ hS h he =>
    duty_not_justified_of_sharesGain hS h.2.1 h.1 h.2.2 (lt_of_le_of_lt (min_le_right _ _) he)

end V194

section V195

open Associations

def V195_1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (w : V → ℝ) (E : Finset V), (∀ v, v ∉ E → w v = 0) →
    ∀ (μ : Finset V → ℝ), (∀ S, 0 ≤ μ S) → ∀ φ : ℝ → ℝ, Monotone φ → ∀ f : Majority.Decision V,
      Majority.veilValue w μ φ f ≤ Majority.veilValue w μ φ (Majority.majorityOn w E)

theorem V195_1_iff : V195_1 ↔ True :=
  iff_true_intro fun w E hE _ hμ _ hφ f => votes_by_stake_best (w := w) E hE hμ hφ f

def V195_2 (C : Contract W) [Nonempty C.State] : Prop :=
  ∀ (G : Finset W.Being) (k0 : C.State → ℝ) (lQ lC : C.Law) (Δ x0 : ℝ), Contract.SharesGain C G lQ lC →
    SurplusGap C G k0 lQ lC (x0 + Δ) x0 → Δ < 0 → ¬ C.Justified lQ

theorem V195_2_iff (C : Contract W) [Nonempty C.State] : V195_2 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ hS h hΔ => nonuniform_not_justified_of_sharesGain hS h.1 h.2.1 h.2.2 hΔ

theorem V195_2_every_quota {q : ℝ} (hq : q < 1) : ∃ n : ℕ, 2 ≤ n ∧ q * n < n - 1 := quota_takes hq

def V195_3 (C : Contract W) : Prop :=
  ∀ (D : Disapproval C) (lX lF : C.Law) (b : W.Being), lF ∈ C.feasible → DisapprovalOnly D lX lF b →
    ¬ C.Justified lX

theorem V195_3_iff (C : Contract W) : V195_3 C ↔ True :=
  iff_true_intro fun D _ _ _ hF h => useRestriction_not_justified D hF h.1 h.2.1 h.2.2

def V195_3d (C : Contract W) : Prop :=
  ∀ (D : Disapproval C) (lP lM : C.Law) (h : W.Being), lM ∈ C.feasible → DisapprovalOnly D lP lM h →
    ¬ C.Justified lP

theorem V195_3d_iff (C : Contract W) : V195_3d C ↔ True :=
  iff_true_intro fun D _ _ _ hM h => PropertyII.perpetual_not_justified D hM h.1 h.2.1 h.2.2

end V195

section V196

open Associations

def V196_1 (C : Contract W) [Nonempty C.State] : Prop :=
  ∀ (G : Finset W.Being) (k0 : C.State → ℝ) (lS lH : C.Law) (e₀ e₁ V h x0 : ℝ), Contract.SharesGain C G lS lH →
    SurplusGap C G k0 lS lH (x0 - e₀ * V) (x0 - (e₁ * V + h)) → ¬ C.Justified lS

def V196_1_fix (C : Contract W) [Nonempty C.State] : Prop :=
  ∀ (G : Finset W.Being) (k0 : C.State → ℝ) (lS lH : C.Law) (e₀ e₁ V h x0 : ℝ), Contract.SharesGain C G lS lH →
    SurplusGap C G k0 lS lH (x0 - e₀ * V) (x0 - (e₁ * V + h)) → h < (e₀ - e₁) * V → ¬ C.Justified lS

theorem V196_1_fix_iff (C : Contract W) [Nonempty C.State] : V196_1_fix C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ _ hS h hlt => summaryExpulsion_not_justified_of_sharesGain hS h.1 h.2.1 h.2.2 hlt

theorem V196_1_gap [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lS lH : C.Law} {e₀ e₁ V h x0 : ℝ}
    (hS : Contract.SharesGain C G lH lS) (hg : SurplusGap C G k0 lH lS (x0 - (e₁ * V + h)) (x0 - e₀ * V))
    (hlt : (e₀ - e₁) * V < h) : ¬ C.Justified lH :=
  hg.not_justified hS (by linarith)

theorem V196_1_gap_instance : ¬ Courts.mathewsLoss 0 10 10 < Courts.mathewsLoss (1 / 2) 10 0 := by
  unfold Courts.mathewsLoss; norm_num

def V196_1s : Prop :=
  ∀ p β e : ℝ, p < 1 → 0 < β → e < 1 → Courts.finalErr p e < Courts.finalErr (p + (1 - p) * β) e

theorem V196_1s_iff : V196_1s ↔ True :=
  iff_true_intro fun _ _ _ hp hβ he => Regulation.separation_lowers_error hp hβ he

def V196_2 : Prop :=
  ∀ q r L e h : ℝ, 0 ≤ q → 0 ≤ r → q * r * e ≤ h → ¬ Courts.withReview q r L e h < Courts.noReview q L e

theorem V196_2_iff : V196_2 ↔ True :=
  iff_true_intro fun _ _ _ _ _ hq hr h => Courts.cheap_exit_review_idle hq hr h

end V196

section V197

open Associations

def V197_1 (C : Contract W) [Nonempty C.State] : Prop :=
  ∀ (G : Finset W.Being) (k0 : C.State → ℝ) (lD lR : C.Law) (q r L e h x0 : ℝ), Contract.SharesGain C G lD lR →
    SurplusGap C G k0 lD lR (x0 - Courts.noReview q L e) (x0 - Courts.withReview q r L e h) →
    h < q * r * min L e → ¬ C.Justified lD

theorem V197_1_iff (C : Contract W) [Nonempty C.State] : V197_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ _ _ hS h hlt => noReview_not_justified_of_sharesGain hS h.1 h.2.1 h.2.2 hlt

theorem V197_1_converse [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lD lR : C.Law}
    {q r L e h x0 : ℝ} (hS : Contract.SharesGain C G lR lD)
    (hD : Contract.Surplus C G k0 lD (x0 - Courts.noReview q L e))
    (hR : Contract.Surplus C G k0 lR (x0 - Courts.withReview q r L e h))
    (hout : ∀ s b, b ∉ G → C.welfare lR s b ≤ C.welfare lD s b) (hlt : q * r * min L e < h) : ¬ C.Justified lR :=
  review_not_justified_of_sharesGain hS hD hR hout hlt

def V197_2 (q r L e h : ℝ) : Prop := Courts.withReview q r L e h < Courts.noReview q L e

theorem V197_2_iff {q r L e h : ℝ} (he : L ≤ e) : V197_2 q r L e h ↔ h < q * r * L :=
  Courts.sole_gate_review_iff he

theorem V197_2_mono {q r L e e' : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r) (he : e ≤ e') :
    q * r * min L e ≤ q * r * min L e' :=
  Courts.review_value_mono_exit hq hr he

end V197

section V198

open Associations

def V198_1 (C : Contract W) [Nonempty C.State] : Prop :=
  ∀ (G : Finset W.Being) (k0 : C.State → ℝ) (lV lC : C.Law) (E k x0 : ℝ), Contract.SharesGain C G lV lC →
    SurplusGap C G k0 lV lC x0 (x0 + (E - k)) → k < E → ¬ C.Justified lV

theorem V198_1_iff (C : Contract W) [Nonempty C.State] : V198_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ hS h hk => vetoByStake_not_justified_of_sharesGain hS h.1 h.2.1 h.2.2 hk

def V198_2 (α b : ℝ) : Prop := ∀ E, 0 < fedGain α b E ↔ 0 < E

theorem V198_2_iff {α b : ℝ} (hα : 0 < α) (hb : 0 ≤ b) : V198_2 α b ↔ b = 0 := fed_aligned_iff hα hb

def V198_3 (q r L e h : ℝ) : Prop := V197_2 q r L e h

theorem V198_3_iff {q r L e h : ℝ} (he : L ≤ e) : V198_3 q r L e h ↔ h < q * r * L := V197_2_iff he

def V198_4 (C : Contract W) : Prop :=
  ∀ (lR lB : C.Law) (u : W.Being), lB ∈ C.feasible → Dominates C lR lB u → ¬ C.Justified lR

theorem V198_4_iff (C : Contract W) : V198_4 C ↔ True :=
  iff_true_intro fun _ _ _ hB h => dopingRace_not_justified hB h.1 h.2

def V198_4b (C : Contract W) : Prop :=
  ∀ (compt : C.State → W.Being → Prop) (l l' : C.Law) (b : W.Being) (t : ℝ), (∀ s c, t ≤ C.welfare l s c) →
    (∃ s c, c ≠ b ∧ C.welfare l' s c < t) → ¬ C.PrefersP (C.judged compt l l' b) (C.welfare l)

theorem V198_4b_iff (C : Contract W) : V198_4b C ↔ True :=
  iff_true_intro fun _ _ _ _ _ hfl hlow => dopingBan_stands hfl hlow

end V198

section V199

def V199_voice (q r L e h : ℝ) : Prop := V197_2 q r L e h

theorem V199_voice_iff {q r L e h : ℝ} (he : L ≤ e) : V199_voice q r L e h ↔ h < q * r * L := V197_2_iff he

end V199

end Civil
end Qual
end Clauses
end Lex
