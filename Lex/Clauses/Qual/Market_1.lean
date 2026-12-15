import Lex.Clauses.Qual.FeaturesMarket
import Lex.MarketFailures
import Lex.Bottlenecks
import Lex.SettledFamilies
import Lex.CostBenefit

open Finset Filter

namespace Lex
namespace Clauses
namespace Qual
namespace Market
open Contract

section M4

variable {W : World} {C : Contract W}

def M4_1h (lb : C.Law) : Prop := Void lb

theorem M4_1h_iff [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lb lp : C.Law} {π H : ℝ → ℝ} {qs : ℝ}
    (hS : SharesGain C G lb lp) (hban : Surplus C G k0 lb (π 0 - H 0)) (hpig : Surplus C G k0 lp (π qs - H qs))
    (hout : ∀ s c, c ∉ G → C.welfare lb s c ≤ C.welfare lp s c) (hs : ∀ q, π q - H q ≤ π qs - H qs)
    (hval : ∃ q, π 0 - H 0 < π q - H q) : M4_1h lb ↔ True := by
  have hlt : π 0 - H 0 < π qs - H qs := MarketFailures.pigou_beats_ban (S := fun q => π q - H q) hs hval
  refine iff_true_intro (MarketFailures.rule_required_of_sharesGain (x := π qs - H qs)
    (D := (π qs - H qs) - (π 0 - H 0)) (e := 0) hS (fun s => by rw [hban s]; ring) (fun s => by rw [hpig s]; ring)
    hout (by linarith))

def M4_1p (a b c p qc : ℝ) : Prop := ∀ q, 0 ≤ q → (min (a - b * q) p - c) * q ≤ (min (a - b * qc) p - c) * qc

theorem M4_1p_iff {a b c p qc : ℝ} (hb : 0 < b) (hcp : c ≤ p) (hpM : 2 * p ≤ a + c) (hqc : b * qc = a - p) :
    M4_1p a b c p qc ↔ True :=
  iff_true_intro (MarketFailures.price_cap hb hcp hpM hqc)

def M4_1d (ln : C.Law) : Prop := Void ln

theorem M4_1d_iff [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {ln ld : C.Law} {lam sG bG bB sB N e : ℝ}
    (hS : SharesGain C G ln ld) (hno : Surplus C G k0 ln (N * ((1 - lam) * (bB - sB))))
    (hdis : Surplus C G k0 ld (N * (lam * (bG - sG) + (1 - lam) * (bB - sB)) - e))
    (hout : ∀ s c, c ∉ G → C.welfare ln s c ≤ C.welfare ld s c) (he : e < N * (lam * (bG - sG))) :
    M4_1d ln ↔ True :=
  iff_true_intro (MarketFailures.rule_required_of_sharesGain (x := N * (lam * (bG - sG) + (1 - lam) * (bB - sB)))
    (D := N * (lam * (bG - sG))) hS (fun s => by rw [hno s]; ring) hdis hout he)

def M4_1v (lP lV : C.Law) : Prop := C.ParetoBetter lV lP ∧ Void lP

theorem M4_1v_iff {lP lV : C.Law} {v V c : ℝ} (hP : ∀ s b, C.welfare lP s b = v - V)
    (hV : ∀ s b, C.welfare lV s b = v - c) (hc : c < V) (hs : Nonempty C.State) (hVf : lV ∈ C.feasible) :
    M4_1v lP lV ↔ True :=
  iff_true_intro ⟨Bottlenecks.verification_paretoBetter hP hV hc hs,
    (Bottlenecks.prohibition_unnecessary hP hV hc hs hVf).2⟩

end M4

section M5

variable {W : World} {C : Contract W}

def M5_2 (I : Institutions C) (t : ℝ) (lI : C.Law) : Prop := KeptAlone I t lI

theorem M5_2_iff {I : Institutions C} {t : ℝ} {lI lE : C.Law}
    (h2 : Contract.stepFreedom C I {l | C.Justified l} = {lI, lE}) (hI : Independent I lI)
    (hE : ¬ Independent I lE) : M5_2 I t lI ↔ True :=
  iff_true_intro (SettledFamilies.checks_settles h2 hI hE)

theorem M5_2_needs_feature {I : Institutions C} {t : ℝ} {lI lE : C.Law} (hne : lI ≠ lE)
    (hboth : lE ∈ C.Cascade I t) : ¬ M5_2 I t lI := by
  intro h
  unfold M5_2 KeptAlone at h
  rw [h] at hboth
  exact hne (Set.mem_singleton_iff.1 hboth).symm

end M5

section M45

variable {W : World} {C : Contract W}

def M45_1 (C : Contract W) : Prop :=
  ∀ x y : W.Being, W.kind x ≠ .animal → W.kind y ≠ .animal → copies x = 1 → copies y = 1 →
    ∀ l₁ l₁' l₂ l₂' : C.Law, (∀ s, C.welfare l₁ s x = C.welfare l₂ s y) →
      (∀ s, C.welfare l₁' s x = C.welfare l₂' s y) →
        ∀ φ, Contract.delta C {x} φ l₁ l₁' = Contract.delta C {y} φ l₂ l₂'

theorem M45_1_iff : M45_1 C ↔ True :=
  iff_true_intro fun _ _ hx hy hcx hcy _ _ _ _ h h' φ => CostBenefit.delta_kind_blind hx hy hcx hcy h h' φ

def M47_1 (C : Contract W) : Prop :=
  ∀ x y : W.Being, C.chance x = C.chance y →
    ∀ l₁ l₁' l₂ l₂' : C.Law, (∀ s, C.welfare l₁ s x = C.welfare l₂ s y) →
      (∀ s, C.welfare l₁' s x = C.welfare l₂' s y) →
        ∀ φ, Contract.delta C {x} φ l₁ l₁' = Contract.delta C {y} φ l₂ l₂'

theorem M47_1_iff : M47_1 C ↔ True :=
  iff_true_intro fun _ _ hc _ _ _ _ h h' φ => CostBenefit.delta_single_eq hc h h' φ

end M45

section M49

open CostBenefit

def M49_1 (c Δb q A h p₀ p₁ k r : ℝ) : Prop := costLiab c p₀ p₁ h k (liabCare c Δb q A h) ≤ costReg c p₁ h r

theorem M49_1_iff (c Δb q A h p₀ p₁ k r : ℝ) :
    M49_1 c Δb q A h p₀ p₁ k r ↔
      ¬ ((¬ Deters c Δb q A h ∧ c + r < (p₀ - p₁) * h + p₀ * k) ∨ (Deters c Δb q A h ∧ r < p₁ * k)) := by
  unfold M49_1
  rw [← shavell, not_lt]

def M49_3 (c p₀ p₁ h k r : ℝ) : Prop :=
  costReg c p₁ h r = costReg c p₁ h 0 + r ∧
    (∀ care : Bool, costLiab c p₀ p₁ h k care = costLiab c p₀ p₁ h 0 care + (if care then p₁ else p₀) * k)

theorem M49_3_iff (c p₀ p₁ h k r : ℝ) : M49_3 c p₀ p₁ h k r ↔ True := by
  refine iff_true_intro ⟨by simp [costReg], fun care => ?_⟩
  cases care <;> simp [costLiab] <;> ring

end M49

end Market
end Qual
end Clauses
end Lex
