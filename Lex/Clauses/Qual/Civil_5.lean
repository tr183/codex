import Lex.Clauses.Qual.FeaturesCivil
import Lex.Employment
import Lex.EqualityII
import Lex.Contracts
import Lex.CivilGaps
import Lex.CivilGapsII

open Finset

namespace Lex
namespace Clauses
namespace Qual
namespace Civil

variable {W : World} {C : Contract W}

section V176

open Employment

def V176_1 (C : Contract W) : Prop :=
  ∀ (D : Disapproval C) (lX lF : C.Law) (b : W.Being), lF ∈ C.feasible → DisapprovalOnly D lX lF b →
    ¬ C.Justified lX

theorem V176_1_iff (C : Contract W) : V176_1 C ↔ True :=
  iff_true_intro fun D _ _ _ hF h => offDuty_not_justified D hF h.1 h.2.1 h.2.2

def V176_2 (C : Contract W) : Prop :=
  ∀ (o a : W.Being) (lU lP : C.Law), o ≠ a → C.chance o = C.chance a →
    (∀ s, C.welfare lU s a ≤ C.welfare lP s o ∧ C.welfare lU s a ≤ C.welfare lP s a) →
    (∀ s, C.welfare lU s o + C.welfare lU s a ≤ C.welfare lP s o + C.welfare lP s a) →
    (∀ s b, b ≠ o → b ≠ a → C.welfare lU s b ≤ C.welfare lP s b) →
    (∃ s, C.welfare lU s o + C.welfare lU s a < C.welfare lP s o + C.welfare lP s a) → C.Superior lP lU

theorem V176_2_iff (C : Contract W) : V176_2 C ↔ True :=
  iff_true_intro fun _ _ _ _ hne hch hlow htot hrest hlt => paid_superior hne hch hlow htot hrest hlt

def V176_2k (C : Contract W) : Prop :=
  ∀ (l : C.Law) (b b' : W.Being), EqualRights.Interchangeable C b b' → C.expWelfare l b ≠ C.expWelfare l b' →
    ¬ C.Justified l

theorem V176_2k_iff (C : Contract W) : V176_2k C ↔ True :=
  iff_true_intro fun _ _ _ hp hne => kindPay_not_justified hp hne

def V176_3 (C : Contract W) : Prop :=
  ∀ (x y : W.Being) (v p : ℝ) (cost : C.State → ℝ) (z : W.Liberty) (lS lD : C.Law),
    Contracts.Surrender C x y v p cost z lS lD → x ≠ y → W.actor x → (∀ s, C.bad s x → v < cost s) →
    lD ∈ C.feasible → ¬ C.Justified lS

theorem V176_3_iff (C : Contract W) : V176_3 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ h hxy hx habuse hlD => h.not_justified hxy hx habuse hlD

end V176

section V177

open Employment

def V177_2 (C : Contract W) [Nonempty C.State] : Prop :=
  ∀ (G : Finset W.Being) (k0 : C.State → ℝ) (lA lP : C.Law) (β g k D x0 : ℝ), Contract.SharesGain C G lA lP →
    SurplusGap C G k0 lA lP (x0 + gainAt β g k 0) (x0 + (gainAt β g k ((1 - β) * g) - D)) →
    β ≤ 1 → 0 ≤ g → 0 ≤ D → β * g < k → D < g - k → ¬ C.Justified lA

theorem V177_2_iff (C : Contract W) [Nonempty C.State] : V177_2 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ _ hS h hβ hg hD hheld hgain =>
    atWill_not_justified_of_sharesGain hS h.1 h.2.1 h.2.2 hβ hg hD hheld hgain

theorem V177_2_line {β g k D : ℝ} (hβ1 : β ≤ 1) (hg : 0 ≤ g) (hD : 0 ≤ D) :
    gainAt β g k 0 < gainAt β g k ((1 - β) * g) - D ↔ β * g < k ∧ D < g - k :=
  protection_better_iff hβ1 hg hD

theorem V177_2_measure (β w0 v g k : ℝ) :
    nashWage β w0 ((1 - β) * g) (v + g) - k - nashWage β w0 0 v = g - k := severance_aligns β w0 v g k

def V177_4 (C : Contract W) [Nonempty C.State] : Prop :=
  ∀ (G : Finset W.Being) (k0 : C.State → ℝ) (lA lP : C.Law) (β g k D x0 : ℝ), Contract.SharesGain C G lP lA →
    SurplusGap C G k0 lP lA (x0 + (gainAt β g k ((1 - β) * g) - D)) (x0 + gainAt β g k 0) →
    β ≤ 1 → 0 ≤ g → 0 < D → (k ≤ β * g ∨ g < k) → ¬ C.Justified lP

theorem V177_4_iff (C : Contract W) [Nonempty C.State] : V177_4 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ _ hS h hβ hg hD hno =>
    protection_not_justified_of_sharesGain hS h.2.1 h.1 h.2.2 hβ hg hD hno

theorem V177_5_line {R e q P : ℝ} : R * e - q * P ≤ 0 ↔ R * e ≤ q * P := CivilGapsII.false_report_iff

theorem V177_5_keeps {R c q q' r : ℝ} (hq : q' ≤ q) (hr : 0 ≤ r) (h : CivilGapsII.Reports R c q r) :
    CivilGapsII.Reports R c q' r := CivilGapsII.protection_keeps_reports hq hr h

end V177

section V178

open Employment

def V178_2 (C : Contract W) : Prop :=
  ∀ (x y : W.Being) (v p : ℝ) (cost : C.State → ℝ) (z : W.Liberty) (lS lD : C.Law),
    Contracts.Surrender C x y v p cost z lS lD → x ≠ y → W.actor x → (∀ s, C.bad s x → v < cost s) →
    lD ∈ C.feasible → ¬ C.Justified lS

theorem V178_2_iff (C : Contract W) : V178_2 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ h hxy hx habuse hlD => noncompete_compelled_not_justified h hxy hx habuse hlD

theorem V178_1_paid {V r : ℝ} : (0 ≤ V - r ↔ r ≤ V) := (restraint_enforced (V := V) (r := r)).1

def V178_3 (C : Contract W) [Nonempty C.State] : Prop :=
  ∀ (G : Finset W.Being) (k0 : C.State → ℝ) (lN lR : C.Law) (a t x0 : ℝ), Contract.SharesGain C G lN lR →
    SurplusGap C G k0 lN lR x0 (x0 + (a - t)) → t < a → ¬ C.Justified lN

theorem V178_3_iff (C : Contract W) [Nonempty C.State] : V178_3 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ hS h hat => noRepayment_not_justified_of_sharesGain hS h.1 h.2.1 h.2.2 hat

end V178

section V179

open Employment

def V179_2r (C : Contract W) : Prop :=
  ∀ (lR lC : C.Law) (u : W.Being), lC ∈ C.feasible → Dominates C lR lC u → ¬ C.Justified lR

theorem V179_2r_iff (C : Contract W) : V179_2r C ↔ True :=
  iff_true_intro fun _ _ _ hC h => race_not_justified hC h.1 h.2

def V179_2s (C : Contract W) : Prop :=
  ∀ (compt : C.State → W.Being → Prop) (l l' : C.Law) (b : W.Being) (t : ℝ), (∀ s c, t ≤ C.welfare l s c) →
    (∃ s c, c ≠ b ∧ C.welfare l' s c < t) → ¬ C.PrefersP (C.judged compt l l' b) (C.welfare l)

theorem V179_2s_iff (C : Contract W) : V179_2s C ↔ True :=
  iff_true_intro fun _ _ _ _ _ hfl hlow => hoursCap_stands hfl hlow

def V179_2f (C : Contract W) : Prop :=
  ∀ (G : Finset W.Being) (lf lc : C.Law) (b : W.Being) (lvl : C.Action → ℝ) (π H : ℝ → ℝ) (κ qs : ℝ),
    CivilGaps.HoursCap C G lf lc b lvl π H κ qs → Contract.TU C G → lc ∈ C.feasible → ¬ C.Justified lf

theorem V179_2f_iff (C : Contract W) : V179_2f C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ _ hC hTU hlc => hC.not_justified hTU hlc

def V179_3 (C : Contract W) : Prop :=
  ∀ (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law) (l : C.Law) (b : W.Being)
    (x : W.Liberty), ¬ C.free l b x → lift l b x ∈ C.feasible → (∀ s, compt s b) →
    (∀ s c, c ≠ b → C.welfare (lift l b x) s c = C.welfare l s c) → ¬ C.ExAnteFreedomStrict compt lift l

theorem V179_3_iff (C : Contract W) : V179_3 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ hx hf hcompt hothers => Contract.selfMandate_breaks_rule hx hf hcompt hothers

end V179

section V180

open Employment

def V180_1 (C : Contract W) : Prop :=
  ∀ (D : Disapproval C) (lX lF : C.Law) (b : W.Being), lF ∈ C.feasible → DisapprovalOnly D lX lF b →
    ¬ C.Justified lX

theorem V180_1_iff (C : Contract W) : V180_1 C ↔ True :=
  iff_true_intro fun D _ _ _ hF h => exclusion_not_justified D hF h.1 h.2.1 h.2.2

def V180_2 (C : Contract W) [Nonempty C.State] : Prop :=
  ∀ (G : Finset W.Being) (k0 : C.State → ℝ) (lG lI : C.Law) (ι : Type) (I : Finset ι) (θ : ι → ℝ) (c x0 : ℝ)
    (d : ι → Bool), Contract.SharesGain C G lG lI →
    SurplusGap C G k0 lG lI (x0 + Lex.matchSurplus I θ c d) (x0 + Lex.matchSurplus I θ c (fun i => decide (c ≤ θ i)))
    → ∀ i₀ ∈ I, ((d i₀ = true ∧ θ i₀ < c) ∨ (d i₀ = false ∧ c < θ i₀)) → ¬ C.Justified lG

theorem V180_2_iff (C : Contract W) [Nonempty C.State] : V180_2 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ _ _ hS h _ hi₀ herr =>
    groupRule_not_justified_of_sharesGain hS h.1 h.2.1 h.2.2 hi₀ herr

def V180_3 (C : Contract W) : Prop := V176_2k C

theorem V180_3_iff (C : Contract W) : V180_3 C ↔ True := V176_2k_iff C

end V180

section V181

open EqualityII

def V181_1 (base gain cost : ℝ) : Prop := base ≤ base + gain - cost

theorem V181_1_iff (base gain cost : ℝ) : V181_1 base gain cost ↔ cost ≤ gain := reasonable_iff base gain cost

theorem V181_1_cheapest {α : Type*} {A : Finset α} (hA : A.Nonempty) (κ : α → ℝ) (gain : ℝ) :
    ∃ x₀ ∈ A, ∀ x ∈ A, gain - κ x ≤ gain - κ x₀ := cheapest_adaptation hA κ gain

def V181_1k (C : Contract W) [Nonempty C.State] : Prop :=
  ∀ (G : Finset W.Being) (k0 : C.State → ℝ) (lK lR : C.Law) (ι : Type) (I : Finset ι) (gain cost : ι → ℝ) (x0 : ℝ)
    (kindOf : ι → Kind) (D : Kind → Bool), Contract.SharesGain C G lK lR →
    SurplusGap C G k0 lK lR (x0 + Lex.matchSurplus I (fun i => gain i - cost i) 0 (fun i => D (kindOf i)))
      (x0 + Lex.matchSurplus I (fun i => gain i - cost i) 0 (fun i => decide (0 ≤ gain i - cost i))) →
    ∀ i₀ ∈ I, ((D (kindOf i₀) = true ∧ gain i₀ - cost i₀ < 0) ∨ (D (kindOf i₀) = false ∧ 0 < gain i₀ - cost i₀)) →
    ¬ C.Justified lK

theorem V181_1k_iff (C : Contract W) [Nonempty C.State] : V181_1k C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ _ kindOf D hS h _ hi₀ herr =>
    kindAccommodation_not_justified_of_sharesGain kindOf D hS h.1 h.2.1 h.2.2 hi₀ herr

def V181_2 (C : Contract W) [Nonempty C.State] : Prop :=
  ∀ {α : Type} (G : Finset W.Being) (lT lB : C.Law) (a q : ℝ) (τ : W.Being → α) (ρ : α → ℝ),
    (∀ s, ∀ b ∈ G, C.welfare lT s b = a - ρ (τ b)) → (∀ s, ∀ b ∈ G, C.welfare lB s b = a - q) →
    (∑ b ∈ G, C.chance b * q ≤ ∑ b ∈ G, C.chance b * ρ (τ b)) →
    (∀ s b, b ∉ G → C.welfare lT s b = C.welfare lB s b) → ∀ b₀ ∈ G, q < ρ (τ b₀) → lB ∈ C.feasible →
    ¬ C.Justified lT

theorem V181_2_iff (C : Contract W) [Nonempty C.State] : V181_2 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ τ ρ hT hB hbud hout _ hb₀ hdiff hf =>
    (ownCost_not_justified τ ρ hT hB hbud hout hb₀ hdiff hf).2

def V181_3 (C : Contract W) [Nonempty C.State] : Prop :=
  ∀ (lK lC : C.Law) (b₀ : W.Being) (u a : ℝ), lC ∈ C.feasible →
    (∀ s, C.welfare lK s b₀ = C.welfare lC s b₀ - a + u) → (∀ s b, b ≠ b₀ → C.welfare lK s b = C.welfare lC s b) →
    u < a → ¬ C.Justified lK

theorem V181_3_iff (C : Contract W) [Nonempty C.State] : V181_3 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ hC hK hrest hua => inKind_not_justified hC hK hrest hua

def V181_4 (C : Contract W) [Nonempty C.State] : Prop :=
  ∀ (G : Finset W.Being) (k0 : C.State → ℝ) (lU lR : C.Law) (ι : Type) (I : Finset ι) (gain cost : ι → ℝ) (x0 : ℝ),
    Contract.SharesGain C G lU lR →
    SurplusGap C G k0 lU lR (x0 + Lex.matchSurplus I (fun i => gain i - cost i) 0 (fun _ => true))
      (x0 + Lex.matchSurplus I (fun i => gain i - cost i) 0 (fun i => decide (0 ≤ gain i - cost i))) →
    ∀ i₀ ∈ I, gain i₀ < cost i₀ → ¬ C.Justified lU

theorem V181_4_iff (C : Contract W) [Nonempty C.State] : V181_4 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ _ hS h _ hi₀ hcost =>
    unconditionalDuty_not_justified_of_sharesGain hS h.1 h.2.1 h.2.2 hi₀ hcost

end V181

end Civil
end Qual
end Clauses
end Lex
