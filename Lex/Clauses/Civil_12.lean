import Lex.Family
import Lex.Population
import Lex.SettledFamilies
import Lex.Step1DefaultsA
import Lex.Freedom
import Lex.CivilGapsII
import Lex.NYDCivilTorts
import Lex.OneOffKilling
import Lex.Associations
import Lex.Courts

open Finset Set

namespace Lex
namespace Clauses
namespace Civil

section V160

variable {W : World}

def V160_4 (C : Contract W) [DecidableEq W.Being] : Prop :=
  ∀ (lO lD : C.Law) (x y : W.Being) (gain : C.State → ℝ), x ≠ y → Contract.SharesGain C {x, y} lO lD →
    (∀ s, C.welfare lD s x + C.welfare lD s y = C.welfare lO s x + C.welfare lO s y + gain s) →
    (∃ s, 0 < gain s) → (∀ s b, b ≠ x → b ≠ y → C.welfare lO s b ≤ C.welfare lD s b) → ¬ C.Justified lO

theorem V160_4_iff (C : Contract W) [DecidableEq W.Being] : V160_4 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ hxy hS ht hp hr => Family.decider_duty_of_sharesGain hxy hS ht hp hr

def V160_8 {ι : Type*} (σ : ι → ℝ) (φ : ℝ → ℝ) (z : ℝ) (P Q : Population.Prospect ι) : Prop :=
  Population.cl σ φ z Q ≤ Population.cl σ φ z P

theorem V160_8_imp {ι : Type*} [DecidableEq ι] {σ : ι → ℝ} {φ : ℝ → ℝ} {P Q : Population.Prospect ι} {x j : ι}
    (hx : x ∈ P.ex) (hj : j ∉ P.ex) (hex : Q.ex = insert j P.ex)
    (hs : ∀ i ∈ P.ex, i ≠ x → Population.mean φ Q i = Population.mean φ P i) (hσx : 0 ≤ σ x) (hσj : 0 ≤ σ j)
    (hloss : Population.mean φ Q x ≤ Population.mean φ P x) {z : ℝ} (hcc : Population.mean φ Q j ≤ φ z) :
    V160_8 σ φ z P Q :=
  Population.mandate_rejected_compelled hx hj hex hs hσx hσj hloss hcc

def V161_3 (C : Contract W) : Prop :=
  ∀ (lN lS : C.Law) (p c : W.Being) (t : C.State → ℝ), p ≠ c → C.chance p = C.chance c →
    (∀ s, C.welfare lS s p = C.welfare lN s p - t s) → (∀ s, C.welfare lS s c = C.welfare lN s c + t s) →
    (∀ s, 0 ≤ t s) → (∀ s, C.welfare lN s c ≤ C.welfare lN s p - t s) →
    (∀ s b, b ≠ p → b ≠ c → C.welfare lN s b ≤ C.welfare lS s b) →
    (∃ s, 0 < t s ∧ C.welfare lN s c + t s ≤ C.welfare lN s p - t s) → C.Superior lS lN

theorem V161_3_iff (C : Contract W) : V161_3 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ hpc hch hp hc ht hm hr hn => Family.child_support hpc hch hp hc ht hm hr hn

end V160

section V163

variable {W : World}

def V163_3 (C : Contract W) : Prop :=
  ∀ (I : Institutions C) (t : ℝ) (lI lP : C.Law), {l | C.Justified l} = {lI, lP} →
    (Contract.VeiledProtects C lI ∧ ¬ Contract.VeiledProtects C lP → C.Cascade I t = {lI}) ∧
    (Contract.VeiledProtects C lP ∧ ¬ Contract.VeiledProtects C lI → C.Cascade I t = {lP})

theorem V163_3_iff (C : Contract W) : V163_3 C ↔ True :=
  iff_true_intro fun _ _ _ _ hJ =>
    ⟨fun h => SettledFamilies.step1_settles_pair hJ h.1 h.2,
      fun h => SettledFamilies.step1_settles_pair (by rw [hJ, Set.pair_comm]) h.1 h.2⟩

def V165_1 (C : Contract W) : Prop :=
  ∀ (D : Disapproval C) (P : Finset W.Being) (l l' : C.Law), Contract.Harmless C D P l l' → l' ∈ C.feasible →
    ¬ C.Justified l

theorem V165_1_iff (C : Contract W) : V165_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ h hl' => h.not_justified hl'

def V165_2 {d c : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c)
    (I : Institutions (Suffering.contract (Step1DefaultsA.Prot.spec .human d c hd hc))) (t : ℝ) : Prop :=
  (Suffering.contract (Step1DefaultsA.Prot.spec .human d c hd hc)).Cascade I t = {true}

theorem V165_2_imp {d c : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c) (hd' : 0 < d)
    (I : Institutions (Suffering.contract (Step1DefaultsA.Prot.spec .human d c hd hc))) (t : ℝ) (hcd : c < d) :
    V165_2 hd hc I t :=
  (Step1DefaultsA.V132_V133_V150_V162_V165_protect hd hc hd' I t).2 hcd

def V165_4 (C : Contract W) : Prop :=
  ∀ (lP lI : C.Law) (p c : W.Being), p ≠ c → C.chance p = C.chance c → (∀ s, C.welfare lP s c ≤ C.welfare lI s p) →
    (∀ s, C.welfare lP s c ≤ C.welfare lI s c) →
    (∀ s, C.welfare lP s p + C.welfare lP s c ≤ C.welfare lI s p + C.welfare lI s c) →
    (∀ s b, b ≠ p → b ≠ c → C.welfare lP s b ≤ C.welfare lI s b) →
    (∃ s, C.welfare lP s c < C.welfare lI s c ∧ C.welfare lI s c ≤ C.welfare lI s p) → C.Superior lI lP

theorem V165_4_iff (C : Contract W) : V165_4 C ↔ True :=
  iff_true_intro fun _ _ _ _ hpc hch hg hget hs hr hx => Family.best_interest hpc hch hg hget hs hr hx

def V166_1 (C : Contract W) : Prop :=
  ∀ (lB lS : C.Law) (y : W.Being), (∀ s, C.welfare lB s y ≤ C.welfare lS s y) →
    (∃ s, C.welfare lB s y < C.welfare lS s y) → (∀ s c, c ≠ y → C.welfare lB s c ≤ C.welfare lS s c) →
    lS ∈ C.feasible → ¬ C.Justified lB

theorem V166_1_iff (C : Contract W) : V166_1 C ↔ True :=
  iff_true_intro fun _ _ _ hy hg hs hf => (Family.supported_decision hy hg hs).not_justified hf

def V166_3 (C : Contract W) : Prop :=
  ∀ (k t : W.Being) (lU lC : C.Law), Contract.GuardianCheck C k t lU lC → W.actor k → lC ∈ C.feasible →
    ¬ C.Justified lU

theorem V166_3_iff (C : Contract W) : V166_3 C ↔ True :=
  iff_true_intro fun _ _ _ _ h hk hf => h.not_justified hk hf

end V163

section V169

def V169_3t5 (_g k h : ℝ) : Prop := k ≤ h

theorem V169_3t5_iff {g k h : ℝ} (hk0 : 0 ≤ k) (hkg : k ≤ g) (hh : 0 < h) :
    V169_3t5 g k h ↔ (Freedom.Small.softM g k h).Superior .soft .nothing :=
  (Freedom.Small.soft_superior_nothing_iff hk0 hkg hh).symm

end V169

section V177

def V177_5 (q q' : ℝ) : Prop := q' ≤ q

theorem V177_5_imp {R c q q' r : ℝ} (hP : V177_5 q q') (hr : 0 ≤ r) (h : CivilGapsII.Reports R c q r) :
    CivilGapsII.Reports R c q' r :=
  CivilGapsII.protection_keeps_reports hP hr h

end V177

section V183

variable {W : World}

open Contract in

def V183_4n (C : Contract W) : Prop :=
  ∀ (I : Institutions C) (t : ℝ) (lK lF : C.Law) (b : W.Being) (x : W.Liberty), {l | C.Justified l} = {lK, lF} →
    ¬ C.free lK b x → I.lift lK b x = lF → lF ∈ C.feasible →
    (∀ᶠ T in Filter.atTop, C.value T id lK ≤ C.value T id lF) →
    WeighedFreedomStrict C I.competent I.lift lF → (VeiledProtects C lK ↔ VeiledProtects C lF) →
    C.Cascade I t = {lF}

theorem V183_4n_iff (C : Contract W) : V183_4n C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ hJ hx hl hf hu hF hP =>
    SettledFamilies.freedom_settles_alike hJ hx hl hf hu hF hP

end V183

section V186

def V186_1t (b t x lam : ℝ) : Prop := ∀ φ, Chooser φ → φ b + φ (t - lam * x) ≤ φ (b - x) + φ t

theorem V186_1t_imp {b t x lam : ℝ} (hx : 0 < x) (hlam : 1 ≤ lam) (hband : t - lam * x ≤ b - x) :
    V186_1t b t x lam :=
  (NYDCivilTorts.tax_every_iff hx hlam).2 hband

end V186

section V188

def V188_2 (Wp : OneOffKilling.Pop) (p : OneOffKilling.Perm) : Prop :=
  (p.t * p.s = 1 ∧ p.b = 0) ∧ Wp.Q p < Wp.P p

theorem V188_2_iff (Wp : OneOffKilling.Pop) (p : OneOffKilling.Perm) (hδ : 0 < Wp.δ) (hF : Wp.Fits p) :
    V188_2 Wp p ↔
      OneOffKilling.LSup (OneOffKilling.lv Wp.n (Wp.Q p) Wp.D (Wp.d p)) (OneOffKilling.lv Wp.n (Wp.P p) Wp.D 0) := by
  rw [OneOffKilling.Pop.perm_superior_iff Wp p hδ hF]
  have := Wp.net_eq p
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩

def V188_2a (d c : ℝ) : Prop := c < d

theorem V188_2a_iff {d c : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c) (hd' : 0 < d)
    (I : Institutions (Suffering.contract (Step1DefaultsA.Prot.spec .animal d c hd hc))) (t : ℝ) :
    V188_2a d c ↔ (Suffering.contract (Step1DefaultsA.Prot.spec .animal d c hd hc)).Cascade I t = {true} :=
  (Step1DefaultsA.V61_V110_V188_animal_level hd hc hd' I t).symm

end V188

section V196

variable {W : World}

def V196_2t5 (C : Contract W) : Prop :=
  ∀ [Nonempty C.State] (G : Finset W.Being) (k0 : C.State → ℝ) (lS lH : C.Law) (e₀ e₁ V h x0 : ℝ),
    Contract.SharesGain C G lH lS → Contract.Surplus C G k0 lH (x0 - (e₁ * V + h)) →
    Contract.Surplus C G k0 lS (x0 - e₀ * V) → (∀ s b, b ∉ G → C.welfare lH s b ≤ C.welfare lS s b) →
    (e₀ - e₁) * V < h → ¬ C.Justified lH

theorem V196_2t5_iff (C : Contract W) : V196_2t5 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ _ hS hH hSl hout hlt =>
    hS.not_justified_of_surplus hH hSl hout (by linarith)

def V196_2t5c : Prop :=
  ∀ q r L e h : ℝ, 0 ≤ q → 0 ≤ r → q * r * e ≤ h → ¬ Courts.withReview q r L e h < Courts.noReview q L e

theorem V196_2t5c_iff : V196_2t5c ↔ True :=
  iff_true_intro fun _ _ _ _ _ hq hr hc => Courts.cheap_exit_review_idle hq hr hc

end V196

end Civil
end Clauses
end Lex
