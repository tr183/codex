import Lex.Family
import Lex.Population
import Lex.StatusProxies
import Lex.SettledFamilies
import Lex.PenalOrdersChildSupport
import Lex.Evidence
import Lex.Litigation
import Lex.Contracts
import Lex.ContractsII
import Lex.Torts
import Lex.MarketFailures
import Lex.Freedom
import Lex.SingletonsII
import Lex.CommercialFinance
import Lex.CivilExactConditions
import Lex.Transport
import Lex.Employment
import Lex.CivilGaps
import Lex.CivilGapsII
import Lex.NYDCivilContracts
import Lex.EqualityII
import Lex.Succession
import Lex.DerivedCivil
import Lex.Lineages
import Lex.TaxBases
import Lex.Corporations
import Lex.CareInsured
import Lex.JointWitnessIII
import Lex.NYDCivilMixed
import Lex.TortsII
import Lex.Associations
import Lex.Courts
import Lex.Majority

open Finset Set

namespace Lex
namespace Clauses
namespace Civil

section V160

variable {W : World}

def V160_1 (C : Contract W) [DecidableEq W.Being] : Prop :=
  ∀ (lO lD : C.Law) (x y : W.Being) (gain : C.State → ℝ), x ≠ y → Contract.SharesGain C {x, y} lO lD →
    (∀ s, C.welfare lD s x + C.welfare lD s y = C.welfare lO s x + C.welfare lO s y + gain s) →
    (∃ s, 0 < gain s) → (∀ s b, b ≠ x → b ≠ y → C.welfare lO s b ≤ C.welfare lD s b) → ¬ C.Justified lO

theorem V160_1_iff (C : Contract W) [DecidableEq W.Being] : V160_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ hxy hS ht hp hr => Family.decider_duty_of_sharesGain hxy hS ht hp hr

def V160_2a (τ tc : ℝ) : Prop := τ = tc

theorem V160_2a_iff (τ tc : ℝ) : V160_2a τ tc ↔ ∀ w : ℝ, τ ≤ w ↔ tc ≤ w :=
  (StatusProxies.bound_iff_decided_iff τ tc).symm

def V160_6 : Prop :=
  ∀ (ι : Type) (f g : ι → ℝ) (i j : ι), (∀ k, f k ≤ f i) → (∀ k, g k ≤ g j) → ∀ k, f k + g k ≤ f i + g j

theorem V160_6_iff : V160_6 ↔ True := iff_true_intro fun _ _ _ _ _ hi hj k => StatusProxies.separate_ge hi hj k

def V160_7 : Prop :=
  ∀ τ tc : ℝ, (tc < τ → ∃ w, tc ≤ w ∧ ¬ τ ≤ w) ∧ (τ < tc → ∃ w, τ ≤ w ∧ ¬ tc ≤ w)

theorem V160_7_iff : V160_7 ↔ True :=
  iff_true_intro fun _ _ => ⟨StatusProxies.late_sheds, StatusProxies.early_binds_nondecider⟩

end V160

section V161

variable {W : World}

def V161_1 (C : Contract W) : Prop :=
  ∀ (lN lS : C.Law) (p c : W.Being) (t : C.State → ℝ), p ≠ c → C.chance p = C.chance c →
    (∀ s, C.welfare lS s p = C.welfare lN s p - t s) → (∀ s, C.welfare lS s c = C.welfare lN s c + t s) →
    (∀ s, 0 ≤ t s) → (∀ s, C.welfare lN s c ≤ C.welfare lN s p - t s) →
    (∀ s b, b ≠ p → b ≠ c → C.welfare lN s b ≤ C.welfare lS s b) →
    (∃ s, 0 < t s ∧ C.welfare lN s c + t s ≤ C.welfare lN s p - t s) → C.Superior lS lN

theorem V161_1_iff (C : Contract W) : V161_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ hpc hch hp hc ht hm hr hn => Family.child_support hpc hch hp hc ht hm hr hn

def V161_2 (C : Contract W) : Prop :=
  ∀ (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law) (l : C.Law) (b : W.Being)
    (x : W.Liberty), (∀ s, compt s b) → ¬ C.free l b x → lift l b x ∈ C.feasible →
    (∀ s c, c ≠ b → C.welfare l s c ≤ C.welfare (lift l b x) s c) →
    (∃ s, C.welfare l s b < C.welfare (lift l b x) s b) → ¬ Contract.ExAnteFreedom C compt lift l

theorem V161_2_iff (C : Contract W) : V161_2 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ hb hx hf ho hg => Family.guardianship_ends hb hx hf ho hg

def V161_4 (C : Contract W) : Prop :=
  ∀ (z t : ℝ) (N : Population.NeverCreated C z), t ≤ z → ∀ (lC lN : C.Law) (b : W.Being), lN ∈ C.feasible →
    ¬ N.created lN b → (∀ s, C.welfare lC s b < t) → (∀ s c, c ≠ b → C.welfare lC s c ≤ C.welfare lN s c) →
    C.State → ¬ C.Justified lC

theorem V161_4_iff (C : Contract W) : V161_4 C ↔ True :=
  iff_true_intro fun _ _ N hzt _ _ _ hN hnot hb hr s₀ =>
    Population.creation_below_floor_rejected N hzt hN hnot hb hr s₀

end V161

section V162

variable {W : World}

def V162_1 (C : Contract W) : Prop :=
  ∀ (m : ℕ) (lN lS : C.Law) (p : Fin m → W.Being) (c : W.Being) (t : Fin m → C.State → ℝ),
    Function.Injective p → (∀ i, p i ≠ c) → (∀ i, C.chance (p i) = C.chance c) →
    (∀ s i, C.welfare lS s (p i) = C.welfare lN s (p i) - t i s) →
    (∀ s, C.welfare lS s c = C.welfare lN s c + ∑ i, t i s) → (∀ i s, 0 ≤ t i s) →
    (∀ s i, C.welfare lN s c + ∑ j, t j s ≤ C.welfare lN s (p i) - t i s) →
    (∀ s b, b ≠ c → (∀ i, b ≠ p i) → C.welfare lN s b ≤ C.welfare lS s b) →
    C.Prefers lS lN ∧ ((∃ i s, 0 < t i s) → C.Superior lS lN)

theorem V162_1_iff (C : Contract W) : V162_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ hi hpc hch hp hc ht hm hr => PenalOrdersChildSupport.child_support_many hi hpc hch hp hc ht hm hr

def V162_2 (C : Contract W) : Prop :=
  ∀ (l l' : C.Law) (x y : W.Being), x ≠ y → C.chance x = C.chance y → ∀ (s₀ : C.State) (d : ℝ), 0 ≤ d →
    C.welfare l s₀ y + d ≤ C.welfare l s₀ x - d → C.welfare l' s₀ x = C.welfare l s₀ x - d →
    C.welfare l' s₀ y = C.welfare l s₀ y + d →
    (∀ s b, (s ≠ s₀ ∨ (b ≠ x ∧ b ≠ y)) → C.welfare l' s b = C.welfare l s b) → C.Prefers l' l

theorem V162_2_iff (C : Contract W) : V162_2 C ↔ True :=
  iff_true_intro fun _ _ _ _ hxy hch _ _ hd hno hx hy hr => SettledFamilies.pigou_dalton hxy hch hd hno hx hy hr

end V162

section V163

variable {W : World}

def V163_1 (C : Contract W) : Prop :=
  ∀ (lP lI : C.Law) (p c : W.Being), p ≠ c → C.chance p = C.chance c → (∀ s, C.welfare lP s c ≤ C.welfare lI s p) →
    (∀ s, C.welfare lP s c ≤ C.welfare lI s c) →
    (∀ s, C.welfare lP s p + C.welfare lP s c ≤ C.welfare lI s p + C.welfare lI s c) →
    (∀ s b, b ≠ p → b ≠ c → C.welfare lP s b ≤ C.welfare lI s b) →
    (∃ s, C.welfare lP s c < C.welfare lI s c ∧ C.welfare lI s c ≤ C.welfare lI s p) → C.Superior lI lP

theorem V163_1_iff (C : Contract W) : V163_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ hpc hch hg hget hs hr hx => Family.best_interest hpc hch hg hget hs hr hx

def V163_2 (C : Contract W) : Prop := V161_2 C

theorem V163_2_iff (C : Contract W) : V163_2 C ↔ True := V161_2_iff C

def V164_1 (C : Contract W) : Prop :=
  ∀ (k t : W.Being) (lU lC : C.Law), Contract.GuardianCheck C k t lU lC → W.actor k → lC ∈ C.feasible →
    ¬ C.Justified lU

theorem V164_1_iff (C : Contract W) : V164_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ h hk hf => h.not_justified hk hf

def V164_2 (C : Contract W) : Prop :=
  ∀ (E : Type) [DecidableEq E] (T : Evidence.CivilTrial C E), T.DefSevere → ∀ r : Finset E,
    C.Justified (T.law r) → ∀ e ∈ r, 0 ≤ T.net id e

theorem V164_2_iff (C : Contract W) : V164_2 C ↔ True :=
  iff_true_intro fun _ _ T hS _ hj _ he => Evidence.CivilTrial.floor T hS hj he

def V165_3 (C : Contract W) : Prop :=
  ∀ (D : Disapproval C) (P : Finset W.Being) (l l' : C.Law), Contract.Harmless C D P l l' → l' ∈ C.feasible →
    ¬ C.Justified l

theorem V165_3_iff (C : Contract W) : V165_3 C ↔ True :=
  iff_true_intro fun _ _ _ _ h hl' => h.not_justified hl'

def V165_5 (p c : ℝ) : Prop := p ≤ c

theorem V165_5_iff (p c : ℝ) : V165_5 p c ↔ ¬ 0 < p - c := by
  constructor
  · intro h; exact not_lt.2 (Family.compensation_costs_only.1 h)
  · intro h; by_contra h'; exact h (Family.compensation_costs_only.2 (not_le.1 h'))

def V166_2 (C : Contract W) : Prop :=
  ∀ (lB lS : C.Law) (y : W.Being), (∀ s, C.welfare lB s y ≤ C.welfare lS s y) →
    (∃ s, C.welfare lB s y < C.welfare lS s y) → (∀ s c, c ≠ y → C.welfare lB s c ≤ C.welfare lS s c) →
    lS ∈ C.feasible → ¬ C.Justified lB

theorem V166_2_iff (C : Contract W) : V166_2 C ↔ True :=
  iff_true_intro fun _ _ _ hy hg hs hf => (Family.supported_decision hy hg hs).not_justified hf

end V163

section V167

open Litigation

def V167_1 : Prop :=
  (∀ D : ℕ → ℝ, Antitone D → ∀ N, ∃ T ≤ N, ∀ t < N, (0 < D t ↔ t < T)) ∧
    (∀ (a δ L k h h' : ℝ) (e : ℕ → ℝ) (t : ℕ), 0 ≤ a → 0 ≤ δ → h ≤ h' → 0 < lateValue (a * h) δ L k e t →
      0 < lateValue (a * h') δ L k e t) ∧
    (∀ (d δ L k : ℝ) (e : ℕ → ℝ), δ < 1 → 0 < k → (∀ t, 0 ≤ L * e t) → ∃ t, lateValue d δ L k e t < 0)

theorem V167_1_iff : V167_1 ↔ True :=
  iff_true_intro ⟨fun _ hD N => best_is_period hD N,
    fun _ _ _ _ _ _ _ _ ha hδ hh hp => allowed_mono_harm ha hδ hh hp,
    fun _ _ _ _ _ hδ hk hL => period_finite hδ hk hL⟩

def V167_2 : Prop := ∀ h₀ T : ℕ, T ≤ h₀ → ¬ ∃ t, h₀ ≤ t ∧ t < T

theorem V167_2_iff : V167_2 ↔ True := iff_true_intro fun _ _ hT => hidden_escapes hT

def V167_3 : Prop :=
  ∀ (d L k : ℝ) (e : ℕ → ℝ), 0 ≤ L → (∀ t, e t ≤ 1) → L + k < d → ∀ t, 0 < lateValue d 1 L k e t

theorem V167_3_iff : V167_3 ↔ True := iff_true_intro fun _ _ _ _ hL he hd t => no_limit hL he hd t

end V167

section V168

variable {W : World}

def ByControl : Prop :=
  ∀ a₁ b₁ a₂ b₂ k₁ k₂ q₁ L₁ q₂ L₂ η : ℝ, a₁ ≤ b₁ → b₂ ≤ a₂ → (k₁ = a₁ ∨ k₁ = b₁) → (k₂ = b₂ ∨ k₂ = a₂) →
    Torts.bearerCost a₁ q₁ L₁ η + Torts.bearerCost b₂ q₂ L₂ η ≤
      Torts.bearerCost k₁ q₁ L₁ η + Torts.bearerCost k₂ q₂ L₂ η

theorem ByControl_iff : ByControl ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ _ _ _ h1 h2 hk1 hk2 => Torts.by_control h1 h2 hk1 hk2

def V168_1 (C : Contract W) : Prop :=
  ∀ (x y : W.Being) (g h : ℝ) (lA lT : C.Law), Contracts.ExploitativeTerm C x y g h lA lT → x ≠ y →
    C.chance x = C.chance y → 0 ≤ g → g < h → W.actor x → lT ∈ C.feasible → ¬ C.Justified lA

theorem V168_1_iff (C : Contract W) : V168_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ hT hxy hch hg hgh hx hf => hT.not_justified hxy hch hg hgh hx hf

def V168_1w (g h : ℝ) : Prop := ∃ ρ, h ≤ ρ ∧ ρ ≤ g

theorem V168_1w_iff (g h : ℝ) : V168_1w g h ↔ h ≤ g := Contracts.informed_agree

def V168_2 : Prop := ByControl

theorem V168_2_iff : V168_2 ↔ True := ByControl_iff

def V169_1 (C : Contract W) : Prop :=
  ∀ (b : W.Being) (lC lF : C.Law), ContractsII.CapRations C b lC lF → lF ∈ C.feasible → ¬ C.Justified lC

theorem V169_1_iff (C : Contract W) : V169_1 C ↔ True :=
  iff_true_intro fun _ _ _ h hf => h.not_justified hf

def V169_2 : Prop :=
  ∀ lam sG bG bB sB : ℝ, 0 < lam → sG < bG → (1 - lam) * (bB - sB) < lam * (bG - sG) + (1 - lam) * (bB - sB)

theorem V169_2_iff : V169_2 ↔ True :=
  iff_true_intro fun _ _ _ _ _ hl hG => MarketFailures.disclosure_gain hl hG

def V169_3_fix (_g k h : ℝ) : Prop := k ≤ h

theorem V169_3_fix_iff {g k h : ℝ} (hk0 : 0 ≤ k) (hkg : k ≤ g) (hh : 0 < h) :
    V169_3_fix g k h ↔ (Freedom.Small.softM g k h).Superior .soft .nothing :=
  (Freedom.Small.soft_superior_nothing_iff hk0 hkg hh).symm

def V169_3 (g k h : ℝ) : Prop := V169_3_fix g k h

theorem V169_3_iff {g k h : ℝ} (hk0 : 0 ≤ k) (hkg : k ≤ g) (hh : 0 < h) :
    V169_3 g k h ↔ (Freedom.Small.softM g k h).Superior .soft .nothing := V169_3_fix_iff hk0 hkg hh

theorem V169_3_gap {g k h : ℝ} (hk0 : 0 ≤ k) (hkg : k ≤ g) (hh : 0 < h) :
    ¬ (Freedom.Small.softM g k h).Superior .soft .nothing ↔ h < k := by
  rw [Freedom.Small.soft_superior_nothing_iff hk0 hkg hh, not_le]

def V169_4 (C : Contract W) : Prop :=
  ∀ (x y : W.Being) (lE lV : C.Law), Contracts.ConsentDefect C x y lE lV → x ≠ y → C.chance x = C.chance y →
    W.actor x → (∀ s, C.bad s x → C.welfare lE s x + C.welfare lE s y < C.welfare lV s x + C.welfare lV s y) →
    lV ∈ C.feasible → ¬ C.Justified lE

theorem V169_4_iff (C : Contract W) : V169_4 C ↔ True :=
  iff_true_intro fun _ _ _ _ h hxy hch hx hl hf => h.not_justified hxy hch hx hl hf

def V170_1 : Prop := ByControl

theorem V170_1_iff : V170_1 ↔ True := ByControl_iff

def V170_2 : Prop :=
  ∀ k k' q L η η' : ℝ, k ≤ k' → η ≤ η' → 0 ≤ q * L → Torts.bearerCost k q L η ≤ Torts.bearerCost k' q L η'

theorem V170_2_iff : V170_2 ↔ True := iff_true_intro fun _ _ _ _ _ _ hk hη hqL => Torts.bearerCost_le hk hη hqL

def V170_3 (ℓ dV P : ℝ) : Prop := P = min ℓ dV

theorem V170_3_iff (ℓ dV P : ℝ) :
    V170_3 ℓ dV P ↔ P ≤ ℓ ∧ (∀ V0 : ℝ, V0 ≤ V0 + dV - P) ∧ ∀ P', P' ≤ ℓ → (∀ V0 : ℝ, V0 ≤ V0 + dV - P') → P' ≤ P := by
  constructor
  · rintro rfl
    refine ⟨min_le_left _ _, fun V0 => ?_, fun P' h1 h2 => le_min h1 (by linarith [h2 0])⟩
    have := min_le_right ℓ dV; linarith
  · rintro ⟨h1, h2, h3⟩
    have h2' : P ≤ dV := by linarith [h2 0]
    exact le_antisymm (le_min h1 h2') (h3 _ (min_le_left _ _) fun V0 => by linarith [min_le_right ℓ dV])

def V170_3r (C : Contract W) : Prop :=
  ∀ (lS lN : C.Law) (d : W.Being) (κ : C.State → ℝ), Contract.Saving C lS lN d κ → lN ∈ C.feasible →
    ¬ C.Justified lS

theorem V170_3r_iff (C : Contract W) : V170_3r C ↔ True :=
  iff_true_intro fun _ _ _ _ h hf => CommercialFinance.secretLien_not_justified h hf

def V171_1 : Prop := ByControl

theorem V171_1_iff : V171_1 ↔ True := ByControl_iff

def V171_2 (Δ c K : ℝ) : Prop := c / Δ ≤ K

theorem V171_2_iff {Δ c L K : ℝ} (hΔ : 0 < Δ) (hL : c ≤ Δ * L) : V171_2 Δ c K ↔ c ≤ Δ * min L K := by
  rw [CivilExactConditions.cap_keeps_care_iff hΔ.le, V171_2, div_le_iff₀ hΔ, mul_comm K]
  exact ⟨fun h => ⟨hL, h⟩, fun h => h.2⟩

def V171_2c (C : Contract W) : Prop :=
  ∀ (D : Finset W.Being) (lN lF : C.Law) (t : W.Being → ℝ), Contract.Cut C D lN lF t → ∀ b₀ ∈ D, ∀ s₀ : C.State,
    C.welfare lN s₀ b₀ < t b₀ → C.Superior lF lN

theorem V171_2c_iff (C : Contract W) : V171_2c C ↔ True :=
  iff_true_intro fun _ _ _ _ h _ hb₀ _ hs₀ => h.superior hb₀ hs₀

def V171_3_fix (ε e φ F r : ℝ) : Prop := ε * e ≤ φ * F + (ε + φ) * r

theorem V171_3_fix_iff (ε e φ F r : ℝ) : V171_3_fix ε e φ F r ↔ -(ε * e) + (φ * F + (ε + φ) * r) ≥ 0 :=
  ContractsII.finality_cheaper_iff.symm

def V171_3 (ε e φ F r : ℝ) : Prop := V171_3_fix ε e φ F r

theorem V171_3_iff (ε e φ F r : ℝ) : V171_3 ε e φ F r ↔ -(ε * e) + (φ * F + (ε + φ) * r) ≥ 0 :=
  V171_3_fix_iff ε e φ F r

theorem V171_3_gap (ε e φ F r : ℝ) :
    ¬ -(ε * e) + (φ * F + (ε + φ) * r) ≥ 0 ↔ φ * F + (ε + φ) * r < ε * e := by
  rw [ContractsII.finality_cheaper_iff, not_le]

end V168

section V172

variable {W : World}

def V172_2 : Prop :=
  ∀ (X : Type) (c q : X → ℝ) (Ll Lh A : ℝ), Ll ≤ A → ∀ x y : X,
    (Lex.Minimizes (Corporations.cappedCost c q Ll A) x ↔ Corporations.EfficientCare c q Ll x) ∧
    (Lex.Minimizes (fun z => c z + q z * Lh) y ↔ Corporations.EfficientCare c q Lh y)

theorem V172_2_iff : V172_2 ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ hl _ _ => Transport.declaredValue_efficient hl

def V172_2d : Prop :=
  ∀ (u : ℝ → ℝ), ConcaveOn ℝ Set.univ u → ∀ w L q A : ℝ, 0 ≤ q → q ≤ 1 →
    Insurance.eu u w L q A (q * A) ≤ Insurance.eu u w L q L (q * L)

theorem V172_2d_iff : V172_2d ↔ True :=
  iff_true_intro fun _ hu _ _ _ _ h0 h1 => Transport.declare_preferred hu h0 h1

def V172_3 (C : Contract W) [DecidableEq W.Being] : Prop :=
  ∀ (x y : W.Being) (lE lL : C.Law) (κ c c' : C.State → ℝ), Contract.JointCost C x y lE lL κ c c' → x ≠ y →
    Contract.SharesGain C {x, y} lE lL → (∃ s, c' s < c s) → ¬ C.Justified lE

theorem V172_3_iff (C : Contract W) [DecidableEq W.Being] : V172_3 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ h hxy hS hlt => Transport.nauticalFault_not_justified_of_sharesGain h hxy hS hlt

def V173_1 (C : Contract W) : Prop :=
  ∀ (X : Type) (c q : X → ℝ) (h : ℝ) (xA xs : X), Corporations.EfficientCare c q h xs →
    ¬ Corporations.EfficientCare c q h xA → ∀ (lC lU : C.Law) (G : Finset W.Being) (base : W.Being → ℝ),
    Corporations.Reciprocal C G lC base (Corporations.socialCost c q h xA) →
    Corporations.Insured C G lU base (Corporations.socialCost c q h xs) →
    (∀ s b, b ∉ G → C.welfare lU s b = C.welfare lC s b) → ∀ b0 ∈ G, C.states.Nonempty → lU ∈ C.feasible →
    C.Superior lU lC ∧ ¬ C.Justified lC

theorem V173_1_iff (C : Contract W) : V173_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ hs hne _ _ _ _ hR hI hout _ hb0 hst hf =>
    Transport.passengerCap_not_justified hs hne hR hI hout hb0 hst hf

def V174_1 : Prop :=
  ∀ (X : Type) (c d : X → ℝ) (L : ℝ) (x : X),
    Lex.Minimizes (fun y => c y + d y * L) x ↔ Corporations.EfficientCare c d L x

theorem V174_1_iff : V174_1 ↔ True := iff_true_intro fun _ _ _ _ _ => Transport.delayCompensation_efficient

def V174_2 : Prop :=
  ∀ (X : Type) (c d : X → ℝ) (K d0 : ℝ), (∀ y, d y = d0) → ∀ x : X,
    Lex.Minimizes (fun y => c y + d y * K) x ↔ Lex.Minimizes c x

theorem V174_2_iff : V174_2 ↔ True :=
  iff_true_intro fun _ _ _ _ _ hd _ => Transport.uncontrollable_no_deterrence hd

def V175 (C : Contract W) : Prop :=
  ∀ (l l' : C.Law) (k : W.Being) (R : Finset W.Being) (y d : ℝ), Torts.Compensation C l l' k R y d →
    (∀ v ∈ R, C.chance v = C.chance k) →
    Contract.mass C * d < ∑ s ∈ C.states, ∑ v ∈ R, C.prob s * (C.welfare l' s v - C.welfare l s v) →
    l' ∈ C.feasible → C.Superior l' l ∧ ¬ C.Justified l

theorem V175_iff (C : Contract W) : V175 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ hC heq hg hf => Torts.controller_superior hC heq hg hf

end V172

section V176

variable {W : World}

def V176_1 (C : Contract W) : Prop :=
  ∀ (D : Disapproval C) (lX lF : C.Law) (b : W.Being), lF ∈ C.feasible → D.Only lX lF b →
    (∀ s, C.welfare lX s b ≤ C.welfare lF s b) → (∃ s, C.welfare lX s b < C.welfare lF s b) → ¬ C.Justified lX

theorem V176_1_iff (C : Contract W) : V176_1 C ↔ True :=
  iff_true_intro fun D _ _ _ hF ho hb hg => Employment.offDuty_not_justified D hF ho hb hg

def V176_2 (C : Contract W) : Prop :=
  ∀ (o a : W.Being) (lU lP : C.Law), o ≠ a → C.chance o = C.chance a →
    (∀ s, C.welfare lU s a ≤ C.welfare lP s o ∧ C.welfare lU s a ≤ C.welfare lP s a) →
    (∀ s, C.welfare lU s o + C.welfare lU s a ≤ C.welfare lP s o + C.welfare lP s a) →
    (∀ s b, b ≠ o → b ≠ a → C.welfare lU s b ≤ C.welfare lP s b) →
    (∃ s, C.welfare lU s o + C.welfare lU s a < C.welfare lP s o + C.welfare lP s a) → C.Superior lP lU

theorem V176_2_iff (C : Contract W) : V176_2 C ↔ True :=
  iff_true_intro fun _ _ _ _ hne hch hl ht hr hlt => Employment.paid_superior hne hch hl ht hr hlt

def V176_3 (C : Contract W) : Prop :=
  ∀ (x y : W.Being) (v p : ℝ) (cost : C.State → ℝ) (z : W.Liberty) (lS lD : C.Law),
    Contracts.Surrender C x y v p cost z lS lD → x ≠ y → W.actor x → (∀ s, C.bad s x → v < cost s) →
    lD ∈ C.feasible → ¬ C.Justified lS

theorem V176_3_iff (C : Contract W) : V176_3 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ h hxy hx ha hf => h.not_justified hxy hx ha hf

def V177_2 (β g S : ℝ) : Prop := S = (1 - β) * g

theorem V177_2_iff (β w0 v g k S : ℝ) :
    V177_2 β g S ↔ Employment.nashWage β w0 S (v + g) - k - Employment.nashWage β w0 0 v = g - k := by
  unfold V177_2 Employment.nashWage
  constructor
  · rintro rfl; ring
  · intro h; linear_combination h

def V177_2t : Prop :=
  ∀ ρ g : ℝ, 0 ≤ ρ → ρ ≤ 1 → 0 ≤ g → ∀ t : ℕ,
    NYDCivilContracts.stock ρ (fun _ => g) t ≤ NYDCivilContracts.stock ρ (fun _ => g) (t + 1)

theorem V177_2t_iff : V177_2t ↔ True :=
  iff_true_intro fun _ _ h0 h1 hg t => NYDCivilContracts.stock_mono_const h0 h1 hg t

def V177_2c (C : Contract W) : Prop :=
  ∀ [Nonempty C.State] (G : Finset W.Being) (k0 : C.State → ℝ) (lA lP : C.Law) (β g k D x0 : ℝ),
    Contract.SharesGain C G lA lP → Contract.Surplus C G k0 lA (x0 + Employment.gainAt β g k 0) →
    Contract.Surplus C G k0 lP (x0 + (Employment.gainAt β g k ((1 - β) * g) - D)) →
    (∀ s b, b ∉ G → C.welfare lA s b ≤ C.welfare lP s b) → β ≤ 1 → 0 ≤ g → 0 ≤ D → β * g < k → D < g - k →
    ¬ C.Justified lA

theorem V177_2c_iff (C : Contract W) : V177_2c C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ _ hS hA hP ho hβ hg hD hh hgain =>
    Employment.atWill_not_justified_of_sharesGain hS hA hP ho hβ hg hD hh hgain

def V177_4 (C : Contract W) : Prop :=
  ∀ [Nonempty C.State] (G : Finset W.Being) (k0 : C.State → ℝ) (lA lP : C.Law) (β g k D x0 : ℝ),
    Contract.SharesGain C G lP lA → Contract.Surplus C G k0 lA (x0 + Employment.gainAt β g k 0) →
    Contract.Surplus C G k0 lP (x0 + (Employment.gainAt β g k ((1 - β) * g) - D)) →
    (∀ s b, b ∉ G → C.welfare lP s b ≤ C.welfare lA s b) → β ≤ 1 → 0 ≤ g → 0 < D → (k ≤ β * g ∨ g < k) →
    ¬ C.Justified lP

theorem V177_4_iff (C : Contract W) : V177_4 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ _ hS hA hP ho hβ hg hD hno =>
    Employment.protection_not_justified_of_sharesGain hS hA hP ho hβ hg hD hno

def V178_1 : Prop := ∀ V r : ℝ, (0 ≤ V - r ↔ r ≤ V) ∧ (0 ≤ V → V < r → 0 ≤ V - 0 ∧ V < r)

theorem V178_1_iff : V178_1 ↔ True := iff_true_intro fun _ _ => Employment.restraint_enforced

def V178_3 (C : Contract W) : Prop :=
  ∀ [Nonempty C.State] (G : Finset W.Being) (k0 : C.State → ℝ) (lN lR : C.Law) (a t x0 : ℝ),
    Contract.SharesGain C G lN lR → Contract.Surplus C G k0 lN x0 → Contract.Surplus C G k0 lR (x0 + (a - t)) →
    (∀ s b, b ∉ G → C.welfare lN s b ≤ C.welfare lR s b) → t < a → ¬ C.Justified lN

theorem V178_3_iff (C : Contract W) : V178_3 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ hS hN hR ho hat => Employment.noRepayment_not_justified_of_sharesGain hS hN hR ho hat

def V179_2a (C : Contract W) : Prop :=
  ∀ (lR lC : C.Law) (u : W.Being), lC ∈ C.feasible → (∀ s b, C.welfare lR s b ≤ C.welfare lC s b) →
    (∃ s, C.welfare lR s u < C.welfare lC s u) → ¬ C.Justified lR

theorem V179_2a_iff (C : Contract W) : V179_2a C ↔ True :=
  iff_true_intro fun _ _ _ hC hle hlt => Employment.race_not_justified hC hle hlt

def V179_2b (C : Contract W) : Prop :=
  ∀ (G : Finset W.Being) (lf lc : C.Law) (b : W.Being) (lvl : C.Action → ℝ) (π H : ℝ → ℝ) (κ qs : ℝ),
    CivilGaps.HoursCap C G lf lc b lvl π H κ qs → Contract.TU C G → lc ∈ C.feasible → ¬ C.Justified lf

theorem V179_2b_iff (C : Contract W) : V179_2b C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ _ hC hTU hlc => hC.not_justified hTU hlc

def V179_3 (C : Contract W) : Prop :=
  ∀ (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law) (l : C.Law) (b : W.Being)
    (x : W.Liberty), ¬ C.free l b x → lift l b x ∈ C.feasible → (∀ s, compt s b) →
    (∀ s c, c ≠ b → C.welfare (lift l b x) s c = C.welfare l s c) → ¬ C.ExAnteFreedomStrict compt lift l

theorem V179_3_iff (C : Contract W) : V179_3 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ hx hf hc ho => Contract.selfMandate_breaks_rule hx hf hc ho

end V176

section V180

variable {W : World}

def V180_1 (C : Contract W) : Prop :=
  ∀ (D : Disapproval C) (lX lF : C.Law) (b : W.Being), lF ∈ C.feasible → D.Only lX lF b →
    (∀ s, C.welfare lX s b ≤ C.welfare lF s b) → (∃ s, C.welfare lX s b < C.welfare lF s b) → ¬ C.Justified lX

theorem V180_1_iff (C : Contract W) : V180_1 C ↔ True :=
  iff_true_intro fun D _ _ _ hF ho hb hg => Employment.exclusion_not_justified D hF ho hb hg

def V180_1p (C : Contract W) : Prop :=
  ∀ [Nonempty C.State] (G : Finset W.Being) (lK lB : C.Law) (a q : ℝ) (ρ : Kind → ℝ),
    (∀ s, ∀ b ∈ G, C.welfare lK s b = a - ρ (W.kind b)) → (∀ s, ∀ b ∈ G, C.welfare lB s b = a - q) →
    ∑ b ∈ G, C.chance b * q ≤ ∑ b ∈ G, C.chance b * ρ (W.kind b) →
    (∀ s b, b ∉ G → C.welfare lK s b = C.welfare lB s b) → ∀ b₀ ∈ G, q < ρ (W.kind b₀) → lB ∈ C.feasible →
    C.Superior lB lK ∧ ¬ C.Justified lK

theorem V180_1p_iff (C : Contract W) : V180_1p C ↔ True :=
  iff_true_intro fun _ _ _ _ _ ρ hK hB hbud hout _ hb₀ hd hf => Employment.kindWage_not_justified ρ hK hB hbud hout hb₀ hd hf

def V180_2 : Prop :=
  ∀ (ι : Type) (I : Finset ι) (θ : ι → ℝ) (c : ℝ) (d : ι → Bool),
    matchSurplus I θ c d ≤ matchSurplus I θ c (fun i => decide (c ≤ θ i)) ∧
    ∀ i₀ ∈ I, ((d i₀ = true ∧ θ i₀ < c) ∨ (d i₀ = false ∧ c < θ i₀)) →
      matchSurplus I θ c d < matchSurplus I θ c (fun i => decide (c ≤ θ i))

theorem V180_2_iff : V180_2 ↔ True :=
  iff_true_intro fun _ I θ c d => ⟨individual_beats_group I θ c d, fun _ hi herr => individual_beats_group_strict hi herr⟩

def V180_3 (C : Contract W) : Prop :=
  ∀ (l : C.Law) (b b' : W.Being), EqualRights.Interchangeable C b b' → C.expWelfare l b ≠ C.expWelfare l b' →
    ¬ C.Justified l

theorem V180_3_iff (C : Contract W) : V180_3 C ↔ True :=
  iff_true_intro fun _ _ _ hp hne => Employment.kindPay_not_justified hp hne

def V181_1 (gain cost : ℝ) : Prop := cost ≤ gain

theorem V181_1_iff (gain cost : ℝ) : V181_1 gain cost ↔ ∀ base : ℝ, base ≤ base + gain - cost :=
  ⟨fun h base => (EqualityII.reasonable_iff base gain cost).2 h,
    fun h => (EqualityII.reasonable_iff 0 gain cost).1 (h 0)⟩

def V181_1c : Prop :=
  ∀ (α : Type) (A : Finset α), A.Nonempty → ∀ (κ : α → ℝ) (gain : ℝ), ∃ x₀ ∈ A, ∀ x ∈ A, gain - κ x ≤ gain - κ x₀

theorem V181_1c_iff : V181_1c ↔ True :=
  iff_true_intro fun _ _ hA κ gain => EqualityII.cheapest_adaptation hA κ gain

def V181_2 (C : Contract W) : Prop :=
  ∀ [Nonempty C.State] (α : Type) (G : Finset W.Being) (lT lB : C.Law) (a q : ℝ) (τ : W.Being → α) (ρ : α → ℝ),
    (∀ s, ∀ b ∈ G, C.welfare lT s b = a - ρ (τ b)) → (∀ s, ∀ b ∈ G, C.welfare lB s b = a - q) →
    ∑ b ∈ G, C.chance b * q ≤ ∑ b ∈ G, C.chance b * ρ (τ b) →
    (∀ s b, b ∉ G → C.welfare lT s b = C.welfare lB s b) → ∀ b₀ ∈ G, q < ρ (τ b₀) → lB ∈ C.feasible →
    C.Superior lB lT ∧ ¬ C.Justified lT

theorem V181_2_iff (C : Contract W) : V181_2 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ τ ρ hT hB hbud hout _ hb₀ hd hf =>
    EqualityII.ownCost_not_justified τ ρ hT hB hbud hout hb₀ hd hf

def V181_3 (C : Contract W) : Prop :=
  ∀ [Nonempty C.State] (lK lC : C.Law) (b₀ : W.Being) (u a : ℝ), lC ∈ C.feasible →
    (∀ s, C.welfare lK s b₀ = C.welfare lC s b₀ - a + u) → (∀ s b, b ≠ b₀ → C.welfare lK s b = C.welfare lC s b) →
    u < a → ¬ C.Justified lK

theorem V181_3_iff (C : Contract W) : V181_3 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ hC hK hr hua => EqualityII.inKind_not_justified hC hK hr hua

def V181_4 (C : Contract W) : Prop :=
  ∀ [Nonempty C.State] (G : Finset W.Being) (k0 : C.State → ℝ) (lU lR : C.Law) (ι : Type) (I : Finset ι)
    (gain cost : ι → ℝ) (x0 : ℝ), Contract.SharesGain C G lU lR →
    Contract.Surplus C G k0 lU (x0 + matchSurplus I (fun i => gain i - cost i) 0 (fun _ => true)) →
    Contract.Surplus C G k0 lR
      (x0 + matchSurplus I (fun i => gain i - cost i) 0 (fun i => decide (0 ≤ gain i - cost i))) →
    (∀ s b, b ∉ G → C.welfare lU s b ≤ C.welfare lR s b) → ∀ i₀ ∈ I, gain i₀ < cost i₀ → ¬ C.Justified lU

theorem V181_4_iff (C : Contract W) : V181_4 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ _ hS hU hR hout _ hi hc =>
    EqualityII.unconditionalDuty_not_justified_of_sharesGain hS hU hR hout hi hc

end V180

section V182

variable {W : World}

def V182_2 {ι α : Type} [DecidableEq α] (D : Finset ι) (wish : ι → α) (d : α) : Prop :=
  ∀ d', Succession.followers D wish d' ≤ Succession.followers D wish d

theorem V182_2_iff {ι α : Type} [DecidableEq α] (D : Finset ι) (wish : ι → α) {k : ℝ} (hk : 0 < k) (d : α) :
    V182_2 D wish d ↔ ∀ d', Succession.defaultCost D wish k d ≤ Succession.defaultCost D wish k d' :=
  ⟨fun h d' => Succession.mode_minimizes hk h d', fun h d' => (Succession.defaultCost_le_iff hk).1 (h d')⟩

def V183_2 (C : Contract W) : Prop :=
  ∀ [Nonempty C.State] (G : Finset W.Being) (lN lF : C.Law) (κ : C.State → ℝ) (d : ℝ),
    Succession.ForcedShare C G lN lF κ d → Contract.SharesGain C G lF lN → ¬ C.Justified lF

theorem V183_2_iff (C : Contract W) : V183_2 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ h hS => h.not_justified_of_sharesGain hS

def V183_3 (C : Contract W) : Prop := V161_1 C

theorem V183_3_iff (C : Contract W) : V183_3 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ hpc hch hp hc ht hm hr hn => Succession.maintenance_superior hpc hch hp hc ht hm hr hn

def V183_4 (C : Contract W) : Prop := V162_2 C

theorem V183_4_iff (C : Contract W) : V183_4 C ↔ True := V162_2_iff C

def V183_5 : Prop := ∀ m n : ℝ, m = min m n + (m - min m n) ∧ 0 ≤ m - min m n

theorem V183_5_iff : V183_5 ↔ True := iff_true_intro Succession.maintenance_beyond_need

def V183_6 (R σ : ℝ) : Prop := σ = R

theorem V183_6_iff {q : ℝ} (hq : 0 < q) (R σ : ℝ) :
    V183_6 R σ ↔ ∀ k : ℝ, 0 ≤ (1 - q) * R + q * σ - k ↔ 0 ≤ R - k :=
  (StatusProxies.fixed_payment_exact_iff hq).symm

def V184_2 (q L₁ L₂ : ℝ) : Prop := L₂ / (L₁ + L₂) ≤ q

theorem V184_2_iff {q L₁ L₂ : ℝ} (hL : 0 < L₁ + L₂) : V184_2 q L₁ L₂ ↔ (1 - q) * L₂ ≤ q * L₁ :=
  (SettledFamilies.burden_on_less_likely hL).symm

def V185_2 (g q f : ℝ) : Prop := g ≤ q * (1 + f)

theorem V185_2_iff {D : ℝ} (hD : 0 < D) (g q f : ℝ) :
    V185_2 g q f ↔ ∀ x, 0 ≤ x → x ≤ D → Corporations.divert g q f x ≤ Corporations.divert g q f 0 :=
  (Succession.trustee_deterred_iff hD).symm

def V185_3 (C : Contract W) : Prop :=
  ∀ (k t : W.Being) (lU lC : C.Law), Contract.GuardianCheck C k t lU lC → W.actor k → C.Superior lC lU

theorem V185_3_iff (C : Contract W) : V185_3 C ↔ True :=
  iff_true_intro fun _ _ _ _ h hk => Succession.trustee_check_superior h hk

def V185_4 (C : Contract W) : Prop :=
  (∀ lN lR lD : C.Law, lR ∈ C.feasible → (∀ s b, C.welfare lR s b = C.welfare lD s b) →
      (∀ s b, C.welfare lN s b ≤ C.welfare lD s b) → (∃ s b, C.welfare lN s b < C.welfare lD s b) →
      ¬ C.Justified lN) ∧
    ∀ (lR lS lV : C.Law) (k t : W.Being), Succession.ShieldHarm C k t lS lV → W.actor k → lV ∈ C.feasible →
      (∀ s b, C.welfare lR s b ≤ C.welfare lS s b) → ¬ C.Justified lR

theorem V185_4_iff (C : Contract W) : V185_4 C ↔ True :=
  iff_true_intro ⟨fun _ _ _ hRf heq hle hlt => DerivedCivil.foreign_trust_recognized hRf heq hle hlt,
    fun _ _ _ _ _ h hk hVf hle => DerivedCivil.foreign_shield_not_recognized h hk hVf hle⟩

def V186_1 (C : Contract W) : Prop :=
  ∀ (k t : W.Being) (lS lV : C.Law), Succession.ShieldHarm C k t lS lV → W.actor k → lV ∈ C.feasible →
    ¬ C.Justified lS

theorem V186_1_iff (C : Contract W) : V186_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ h hk hV => h.not_justified hk hV

def V186_1m (C : Contract W) : Prop :=
  ∀ (lS lV : C.Law) (k c : W.Being) (t : C.State → ℝ), k ≠ c → C.chance k = C.chance c →
    (∀ s, C.welfare lV s k = C.welfare lS s k - t s) → (∀ s, C.welfare lV s c = C.welfare lS s c + t s) →
    (∀ s, 0 ≤ t s) → (∀ s, C.welfare lS s c ≤ C.welfare lS s k - t s) →
    (∀ s b, b ≠ k → b ≠ c → C.welfare lS s b ≤ C.welfare lV s b) →
    (∃ s, 0 < t s ∧ C.welfare lS s c + t s ≤ C.welfare lS s k - t s) → lV ∈ C.feasible → ¬ C.Justified lS

theorem V186_1m_iff (C : Contract W) : V186_1m C ↔ True :=
  iff_true_intro fun _ _ _ _ _ hkc hch hk hc ht hm hr hp hf =>
    DerivedCivil.spendthrift_pair_not_justified hkc hch hk hc ht hm hr hp hf

def V186_2 : Prop := ∀ A D t : ℝ, min (A - t + 0) D < min A D ↔ 0 < t ∧ A - t < D

theorem V186_2_iff : V186_2 ↔ True := iff_true_intro fun _ _ _ => CivilGapsII.selfSettled_harm_iff

def V187_1 (C : Contract W) : Prop :=
  ∀ (b : W.Being) (l l' : C.Law) (m : C.State → ℝ), (∀ s c, W.lineage c = W.lineage b → C.welfare l' s c = m s) →
    (∀ s, ∑ c ∈ (W.finite_lineage (W.lineage b)).toFinset, C.welfare l s c ≤ copies b * m s) →
    (∀ s c, W.lineage c ≠ W.lineage b → C.welfare l s c = C.welfare l' s c) →
    (∃ s₀ c₀, W.lineage c₀ = W.lineage b ∧ C.welfare l s₀ c₀ < m s₀) → C.Superior l' l

theorem V187_1_iff (C : Contract W) : V187_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ heq hmean hout hs => Lineages.fork_equal_shares heq hmean hout hs

def V187_3 : Prop :=
  (∀ τ : ℝ, 0 ≤ τ → τ < 1 → ∀ G : ℕ, 0 < G → ∀ r : ℝ,
      ((1 + r) * (1 - Lineages.annualRate τ G)) ^ G = (1 + r) ^ G * (1 - τ)) ∧
    (∀ (κ : Type) (s : Finset κ) (τ : ℝ) (w : κ → ℝ), ∑ i ∈ s, τ * w i = τ * ∑ i ∈ s, w i) ∧
    ∀ τ e : ℝ, 0 < τ → 0 < e → ∀ k : ℕ, 2 ≤ k → 0 < τ * ((k : ℝ) - 1) * e

theorem V187_3_iff : V187_3 ↔ True :=
  iff_true_intro ⟨fun _ h0 h1 _ hG r => TaxBases.immortal_equiv h0 h1 hG r,
    fun _ s τ w => Succession.split_invariant s τ w, fun _ _ hτ he _ hk => Succession.per_copy_exemption_pos hτ he hk⟩

end V182

section V188

variable {W : World}

def V188_1 (C : Contract W) : Prop :=
  (∀ (ι : Type) (v : ι → ℝ) (S : Finset ι), ∑ i ∈ S, v i ≠ 0 → ∀ L, ∑ j ∈ S, Transport.gaShare v S L j = L) ∧
    (∀ (ι : Type) (v : ι → ℝ) (S : Finset ι) (j : ι), 0 < v j / ∑ i ∈ S, v i → ∀ L L' : ℝ,
      Transport.gaShare v S L j ≤ Transport.gaShare v S L' j ↔ L ≤ L') ∧
    ∀ (G : Finset W.Being) (lN lGA : C.Law) (m : C.State → ℝ) (w0 : ℝ), (∀ b ∈ G, C.chance b = w0) →
      (∀ s, ∀ b ∈ G, C.welfare lGA s b = m s) → (∀ s, ∑ b ∈ G, C.welfare lN s b ≤ G.card * m s) →
      (∀ s b, b ∉ G → C.welfare lN s b = C.welfare lGA s b) → (∃ s₀, ∃ b₀ ∈ G, C.welfare lN s₀ b₀ < m s₀) →
      lGA ∈ C.feasible → ¬ C.Justified lN

theorem V188_1_iff (C : Contract W) : V188_1 C ↔ True :=
  iff_true_intro ⟨fun _ _ _ hV L => Transport.gaShare_sum hV L, fun _ _ _ _ hθ _ _ => Transport.ga_aligned hθ,
    fun _ _ _ _ _ hch hga hmean hout hloss hf => Transport.noGA_not_justified hch hga hmean hout hloss hf⟩

def V189_1 (C : Contract W) : Prop :=
  ∀ (I : Finset W.Being) (lU lL : C.Law) (w c k : ℝ) (r : C.State → ℝ), Corporations.Priced C I lU lL w c k r →
    lL ∈ C.feasible → ∀ b0 ∈ I, ∀ s0 : C.State, k < Corporations.shortfall c (r s0) → ¬ C.Justified lU

theorem V189_1_iff (C : Contract W) : V189_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ hV hf _ hb0 _ hs0 => hV.not_justified hf hb0 hs0

def V189_2 (C : Contract W) : Prop :=
  ∀ (X : Type) (c q : X → ℝ) (h : ℝ) (xA xs : X), Corporations.EfficientCare c q h xs →
    ¬ Corporations.EfficientCare c q h xA → ∀ (lG lI : C.Law) (G : Finset W.Being) (base : W.Being → ℝ),
    Corporations.Reciprocal C G lG base (Corporations.socialCost c q h xA) →
    Corporations.Insured C G lI base (Corporations.socialCost c q h xs) →
    (∀ s b, b ∉ G → C.welfare lI s b = C.welfare lG s b) → ∀ b0 ∈ G, C.states.Nonempty → lI ∈ C.feasible →
    C.Superior lI lG ∧ ¬ C.Justified lG

theorem V189_2_iff (C : Contract W) : V189_2 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ hs hne _ _ _ _ hR hI hout _ hb0 hst hf =>
    Transport.globalLimitation_not_justified hs hne hR hI hout hb0 hst hf

def V190_1 (C : Contract W) : Prop :=
  ∀ (lN lP : C.Law) (d : W.Being) (κ : C.State → ℝ), Contract.Saving C lN lP d κ → lP ∈ C.feasible →
    ¬ C.Justified lN

theorem V190_1_iff (C : Contract W) : V190_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ h hf => Transport.noPreservationPriority_not_justified h hf

def V190_2 (C : Contract W) : Prop := V170_3r C

theorem V190_2_iff (C : Contract W) : V190_2 C ↔ True :=
  iff_true_intro fun _ _ _ _ h hf => Transport.secretMaritimeLien_not_justified h hf

def V191_1 : Prop :=
  CareInsured.Ships.C.Justified (true, false) ∧ ¬ CareInsured.Ships.C.Justified (true, true) ∧
    ¬ CareInsured.Ships.C.Justified (false, false) ∧ ¬ CareInsured.Ships.C.Justified (false, true)

theorem V191_1_iff : V191_1 ↔ True := iff_true_intro CareInsured.Ships.regime_justified

def V191_1m : Prop :=
  ∀ (D cS cK : ℝ) (hD : 0 ≤ D) (hS : 0 ≤ cS) (hK : 0 ≤ cK), 0 < D → ∀ (lo hi : ℝ) (θs θ : JointWitnessIII.Mixed.Share),
    θs.1 = NYDCivilMixed.proj lo hi (NYDCivilMixed.hat D cS cK) → lo ≤ θ.1 → θ.1 ≤ hi →
    (JointWitnessIII.Mixed.MC D cS cK hD hS hK).Prefers θs θ

theorem V191_1m_iff : V191_1m ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ hDpos _ _ θs θ hθs hlo hhi => NYDCivilMixed.proj_prefers hDpos θs θ hθs hlo hhi

def V191_1e (C : Contract W) : Prop :=
  ∀ (G : Finset W.Being), G.Nonempty → ∀ c : ℝ, (∀ b ∈ G, C.chance b = c) → ∀ lS lW : C.Law,
    (∀ s, ∀ b ∈ G, C.welfare lS s b = (∑ b' ∈ G, C.welfare lW s b') / G.card) →
    (∀ s b, b ∉ G → C.welfare lS s b = C.welfare lW s b) → C.Prefers lS lW

theorem V191_1e_iff (C : Contract W) : V191_1e C ↔ True :=
  iff_true_intro fun G hG _ hc _ _ hmean hout => SettledFamilies.equalize_prefers G hG hc hmean hout

def V191_2 : Prop :=
  ∀ (α β : Type) [LinearOrder α] [LinearOrder β] (ca : α → ℝ) (cb : β → ℝ) (π : α → β → ℝ) (h : ℝ),
    Monotone ca → Monotone cb → (∀ a b, 0 ≤ π a b * h) → ∀ (as : α) (bs : β), Torts.Efficient2 ca cb π h as bs →
    ∀ θ : ℝ, Torts.Nash (TortsII.jsA ca π h θ as bs) (TortsII.jsB cb π h θ as bs) as bs

theorem V191_2_iff : V191_2 ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ hca hcb hπh _ _ hE θ => TortsII.joint_nash hca hcb hπh hE θ

def V192 (C : Contract W) : Prop :=
  ∀ (J : Type) [Fintype J] [DecidableEq J] (home : W.Being → J) (σ : ℝ), σ ≠ 0 → 2 ≤ Fintype.card J →
    ∀ p : J → ℝ, Subsidiarity.LocalEquilibrium σ p → ∀ lown lmin : C.Law,
    (∀ s b, C.welfare lown s b = Subsidiarity.spill σ p (home b)) →
    (∀ s b, C.welfare lmin s b = Subsidiarity.spill σ (fun _ => Subsidiarity.joint (J := J) σ) (home b)) →
    lmin ∈ C.feasible → C.State → W.Being → ¬ C.Justified lown

theorem V192_iff (C : Contract W) : V192 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ hσ hJ _ hp _ _ hown hmin hf s₀ b₀ =>
    Transport.flagRace_rejected hσ hJ hp hown hmin hf s₀ b₀

end V188

section V193

variable {W : World}

def V193_2 (C : Contract W) : Prop :=
  ∀ (lN lE : C.Law) (R : Finset W.Being) (e : ℝ) (base loss : C.State → W.Being → ℝ),
    Contract.ExitCap C lN lE R e base loss → lE ∈ C.feasible → (∃ s, ∃ r ∈ R, e < loss s r) → ¬ C.Justified lN

theorem V193_2_iff (C : Contract W) : V193_2 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ h hE hgap => Associations.noResignation_not_justified h hE hgap

def V194_1 : Prop := ∀ v c n : ℝ, 0 < n → ((∃ f, 0 ≤ v - f ∧ 0 ≤ f / n - c) ↔ c * n ≤ v)

theorem V194_1_iff : V194_1 ↔ True := iff_true_intro fun _ _ _ hn => Associations.fee_admits_iff hn

def V194_2 (C : Contract W) : Prop := V180_1 C

theorem V194_2_iff (C : Contract W) : V194_2 C ↔ True :=
  iff_true_intro fun D _ _ _ hF ho hb hg => Associations.exclusionByDisapproval_not_justified D hF ho hb hg

def V194_3 (g V e : ℝ) : Prop := g < min V e

theorem V194_3_iff (g V e : ℝ) : V194_3 g V e ↔ 0 < min V e - g := Associations.admitDuty_iff.symm

def V194_4 : Prop := ∀ g V e : ℝ, e ≤ g → min V e - g ≤ 0

theorem V194_4_iff : V194_4 ↔ True := iff_true_intro fun _ _ _ he => Associations.substitute_no_duty he

def V195_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (w : V → ℝ) (E : Finset V), (∀ v, v ∉ E → w v = 0) →
    ∀ μ : Finset V → ℝ, (∀ S, 0 ≤ μ S) → ∀ φ : ℝ → ℝ, Monotone φ → ∀ f : Majority.Decision V,
    Majority.veilValue w μ φ f ≤ Majority.veilValue w μ φ (Majority.majorityOn w E)

theorem V195_1_iff : V195_1 ↔ True :=
  iff_true_intro fun _ _ _ _ E hE _ hμ _ hφ f => Associations.votes_by_stake_best E hE hμ hφ f

def V195_2 (C : Contract W) : Prop :=
  ∀ [Nonempty C.State] (G : Finset W.Being) (k0 : C.State → ℝ) (lQ lC : C.Law) (Δ x0 : ℝ),
    Contract.SharesGain C G lQ lC → Contract.Surplus C G k0 lQ (x0 + Δ) → Contract.Surplus C G k0 lC x0 →
    (∀ s b, b ∉ G → C.welfare lQ s b ≤ C.welfare lC s b) → Δ < 0 → ¬ C.Justified lQ

theorem V195_2_iff (C : Contract W) : V195_2 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ hS hQ hC ho hΔ => Associations.nonuniform_not_justified_of_sharesGain hS hQ hC ho hΔ

def V195_3 (C : Contract W) : Prop := V180_1 C

theorem V195_3_iff (C : Contract W) : V195_3 C ↔ True :=
  iff_true_intro fun D _ _ _ hF ho hb hg => Associations.useRestriction_not_justified D hF ho hb hg

def V196_1 (C : Contract W) : Prop :=
  ∀ [Nonempty C.State] (G : Finset W.Being) (k0 : C.State → ℝ) (lS lH : C.Law) (e₀ e₁ V h x0 : ℝ),
    Contract.SharesGain C G lS lH → Contract.Surplus C G k0 lS (x0 - e₀ * V) →
    Contract.Surplus C G k0 lH (x0 - (e₁ * V + h)) → (∀ s b, b ∉ G → C.welfare lS s b ≤ C.welfare lH s b) →
    h < (e₀ - e₁) * V → ¬ C.Justified lS

theorem V196_1_iff (C : Contract W) : V196_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ _ hSG hS hH ho hlt =>
    Associations.summaryExpulsion_not_justified_of_sharesGain hSG hS hH ho hlt

def V196_2 : Prop :=
  ∀ q r L e h : ℝ, 0 ≤ q → 0 ≤ r → q * r * e ≤ h → ¬ Courts.withReview q r L e h < Courts.noReview q L e

theorem V196_2_iff : V196_2 ↔ True := iff_true_intro fun _ _ _ _ _ hq hr hc => Courts.cheap_exit_review_idle hq hr hc

def V197_1 (C : Contract W) : Prop :=
  ∀ [Nonempty C.State] (G : Finset W.Being) (k0 : C.State → ℝ) (lD lR : C.Law) (q r L e h x0 : ℝ),
    Contract.SharesGain C G lD lR → Contract.Surplus C G k0 lD (x0 - Courts.noReview q L e) →
    Contract.Surplus C G k0 lR (x0 - Courts.withReview q r L e h) →
    (∀ s b, b ∉ G → C.welfare lD s b ≤ C.welfare lR s b) → h < q * r * min L e → ¬ C.Justified lD

theorem V197_1_iff (C : Contract W) : V197_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ _ _ hS hD hR ho hlt => Associations.noReview_not_justified_of_sharesGain hS hD hR ho hlt

def V197_2 : Prop :=
  ∀ q r L e h : ℝ, L ≤ e → (Courts.withReview q r L e h < Courts.noReview q L e ↔ h < q * r * L)

theorem V197_2_iff : V197_2 ↔ True := iff_true_intro fun _ _ _ _ _ he => Courts.sole_gate_review_iff he

def V198_1 (C : Contract W) : Prop :=
  ∀ [Nonempty C.State] (G : Finset W.Being) (k0 : C.State → ℝ) (lV lC : C.Law) (E k x0 : ℝ),
    Contract.SharesGain C G lV lC → Contract.Surplus C G k0 lV x0 → Contract.Surplus C G k0 lC (x0 + (E - k)) →
    (∀ s b, b ∉ G → C.welfare lV s b ≤ C.welfare lC s b) → k < E → ¬ C.Justified lV

theorem V198_1_iff (C : Contract W) : V198_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ hS hV hC ho hk => Associations.vetoByStake_not_justified_of_sharesGain hS hV hC ho hk

def V198_2 : Prop :=
  ∀ α b : ℝ, 0 < α → 0 ≤ b → ((∀ E, 0 < Associations.fedGain α b E ↔ 0 < E) ↔ b = 0)

theorem V198_2_iff : V198_2 ↔ True := iff_true_intro fun _ _ hα hb => Associations.fed_aligned_iff hα hb

def V198_4 (C : Contract W) : Prop := V179_2a C

theorem V198_4_iff (C : Contract W) : V198_4 C ↔ True :=
  iff_true_intro fun _ _ _ hB hle hlt => Associations.dopingRace_not_justified hB hle hlt

def V199 : Prop := V197_2

theorem V199_iff : V199 ↔ True := V197_2_iff

end V193

end Civil
end Clauses
end Lex
