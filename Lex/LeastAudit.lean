import Lex.Incentive

namespace Lex.LeastAudit

open Incentive Finset

theorem floor (c : Contract) (hc : ∀ r, (c r).Within 6 1) (d : Fin 4 → ℚ) (hd : ∀ j, 0 ≤ d j) (hs : ∑ j, d j ≤ 1) (b : Bool → ℚ)
    (hom : ∀ r j, cost j + 1 / 4 ≤ (c r).audit * ((c r).pass - (c r).fail) * d j) (hlie : ∀ s, 1 / 4 ≤ (c s).truth - 3 / 4 - ((c (!s)).lie + b s)) :
    (∀ r, 7 / 24 ≤ (c r).audit) ∧ (b false + b true + 2) / 6 ≤ (c false).audit + (c true).audit := by
  have hw := fun r => (c r).truth_sub_lie_le (hc r)
  refine ⟨fun r => ?_, ?_⟩
  · have hh : 7 / 4 ≤ (c r).audit * ((c r).pass - (c r).fail) := seven_quarters d hd hs _ (hom r)
    have hr : (c r).audit * ((c r).pass - (c r).fail) = (c r).truth - (c r).lie := by simp [Rule.truth, Rule.lie]; ring
    linarith [hw r]
  · have h0 := hlie false; have h1 := hlie true
    simp only [Bool.not_false, Bool.not_true] at h0 h1
    linarith [hw false, hw true]

def design₂ : Contract
  | false => ⟨7 / 24, 6, 0, 264 / 85⟩
  | true => ⟨7 / 24, 6, 0, 294 / 85⟩

theorem numbers : (design₂ false).truth = 79 / 20 ∧ (design₂ true).truth = 21 / 5 ∧ (∀ r, (design₂ r).Within 6 1) ∧ auditRate design₂ (1 / 5) = 7 / 24 ∧ honestPay design₂ (1 / 5) = 4 := by
  refine ⟨?_, ?_, fun r => ?_, ?_, ?_⟩
  · simp [design₂, Rule.truth]; norm_num
  · simp [design₂, Rule.truth]; norm_num
  · cases r <;> simp [design₂, Rule.Within] <;> norm_num
  · simp [auditRate, design₂]; norm_num
  · simp [honestPay, design₂, Rule.truth]; norm_num

def loss₂ (s : Bool) (A : Finset (Fin 4)) (r : Bool) : ℚ :=
  let c := design₂ r
  ((design₂ s).truth - 3 / 4) -
    ((if r = s then c.audit * (c.pass * (1 - ∑ j ∈ A, wt j) + c.fail * ∑ j ∈ A, wt j) else c.audit * c.fail + gain s) + (1 - c.audit) * c.unchecked - ∑ j ∈ Aᶜ, cost j)

theorem beats : ∀ x ∈ deviations, 1 / 4 ≤ loss₂ x.1 x.2.1 x.2.2 := by decide +kernel

theorem beats_exact : ∃ x ∈ deviations, loss₂ x.1 x.2.1 x.2.2 = 1 / 4 := by decide +kernel

theorem least (c : Contract) (hc : ∀ r, (c r).Within 6 1) (d : Fin 4 → ℚ) (hd : ∀ j, 0 ≤ d j) (hs : ∑ j, d j ≤ 1) (b : Bool → ℚ)
    (hom : ∀ r j, cost j + 1 / 4 ≤ (c r).audit * ((c r).pass - (c r).fail) * d j) (hlie : ∀ s, 1 / 4 ≤ (c s).truth - 3 / 4 - ((c (!s)).lie + b s)) {p : ℚ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    7 / 24 ≤ auditRate c p ∧ auditRate design₂ p = 7 / 24 := by
  have h := (floor c hc d hd hs b hom hlie).1
  constructor
  · unfold auditRate
    nlinarith [h false, h true, mul_nonneg h0 (sub_nonneg.2 (h true)), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 (h false))]
  · simp only [auditRate, design₂]; ring

end Lex.LeastAudit
