import Lex.Inst.ExplicitChances
import Lex.Inst.RenewalGen
import Lex.Organs

open Finset

set_option linter.unusedSectionVars false

namespace Lex

namespace Contract

open Classical

variable {W : World} {C : Contract W}

variable (C) in

def EqualBadChanceOn (S : Set W.Being) : Prop :=
  ∀ b ∈ S, ∀ b' ∈ S, pBad C b = pBad C b'

theorem EqualBadChance.on (hE : C.EqualBadChance) {S : Set W.Being} (hS : ∀ b ∈ S, W.actor b) :
    C.EqualBadChanceOn S :=
  fun b hb b' hb' => hE b b' (hS b hb) (hS b' hb')

theorem same_chance_on {S : Set W.Being} (hE : C.EqualBadChanceOn S) {x y : W.Being} (hx : x ∈ S) (hy : y ∈ S)
    (A B : ℝ) :
    ∑ s ∈ C.states, C.prob s * (if C.bad s x then A else B) =
      ∑ s ∈ C.states, C.prob s * (if C.bad s y then A else B) := by
  rw [sum_ite_bad, sum_ite_bad, hE x hx y hy]

end Contract

namespace Checks.Remedy

variable {W : World} {C : Contract W} {holder : C.Office → W.Being} {l l' : C.Law}

theorem worth_iff_indep_gen (R : Checks.Remedy C holder l l') (ha : W.actor (holder R.acting))
    (hind : Checks.Independent C (holder R.acting) (holder R.checking)) (κ : W.Being → ℝ)
    (hκ : ∀ s b, R.cost s b = κ b) :
    R.Worth ↔ ∑ b ∈ R.affected, C.chance b * κ b <
      Checks.badChance C (holder R.acting) * (1 - Checks.badChance C (holder R.checking)) * R.harmMass := by
  have hZ := Checks.total_pos (C := C) ha
  rw [R.worth_iff hZ, hind]
  have hb : R.burden = Checks.total C * ∑ b ∈ R.affected, C.chance b * κ b := by
    unfold Checks.Remedy.burden Checks.total
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hκ]; ring
  rw [hb, mul_div_cancel_left₀ _ hZ.ne']
  have e : (Checks.badChance C (holder R.acting) -
      Checks.badChance C (holder R.acting) * Checks.badChance C (holder R.checking)) * R.harmMass =
      Checks.badChance C (holder R.acting) * (1 - Checks.badChance C (holder R.checking)) * R.harmMass := by ring
  rw [e]

end Checks.Remedy

namespace Checks.Chamber

variable {W : World} {C : Contract W} {holder : C.Office → W.Being} {l l' : C.Law}

theorem not_worth_of_chance_le (R : Checks.Chamber C holder l l')
    (hp : Checks.mass C (C.bad · (holder R.acting)) ≤ Checks.mass C (C.bad · (holder R.checking)))
    (hle : R.harmMass ≤ R.lostMass) : ¬ R.Worth := by
  intro hw
  unfold Checks.Remedy.Worth at hw
  have e := Inst.ExplicitChances.Chamber.gain_sub_burden_gen R
  have hq : Checks.mass C (fun s => C.bad s (holder R.acting) ∧ C.bad s (holder R.checking)) ≤
      Checks.mass C (C.bad · (holder R.acting)) := Checks.mass_mono fun s h => h.1
  have hH := R.harmMass_nonneg
  have hD := R.delayMass_nonneg
  have hZ : 0 ≤ Checks.total C := Finset.sum_nonneg fun s _ => (C.prob_pos s).le
  have hZD := mul_nonneg hZ hD
  set Ma := Checks.mass C (C.bad · (holder R.acting))
  set Mc := Checks.mass C (C.bad · (holder R.checking))
  set Mq := Checks.mass C (fun s => C.bad s (holder R.acting) ∧ C.bad s (holder R.checking))
  have h1 : (Ma - Mq) * R.harmMass ≤ (Mc - Mq) * R.harmMass :=
    mul_le_mul_of_nonneg_right (by linarith) hH
  have h2 : (Mc - Mq) * R.harmMass ≤ (Mc - Mq) * R.lostMass :=
    mul_le_mul_of_nonneg_left hle (by linarith)
  linarith

theorem equal_stakes_not_superior_of_chance_le (R : Checks.Chamber C holder l l') (ha : W.actor (holder R.acting))
    (hp : Checks.mass C (C.bad · (holder R.acting)) ≤ Checks.mass C (C.bad · (holder R.checking)))
    (hHL : R.harmMass = R.lostMass) (hDp : 0 < R.delayMass) :
    ¬ C.Superior l' l ∧ ∀ᶠ T in Filter.atTop, C.value T id l' < C.value T id l := by
  have hZ := Checks.total_pos (C := C) ha
  have e := Inst.ExplicitChances.Chamber.gain_sub_burden_gen R
  have hH := R.harmMass_nonneg
  have hneg : R.gain - R.burden < 0 := by
    rw [e, ← hHL]
    have h1 : (Checks.mass C (C.bad · (holder R.acting)) - Checks.mass C (C.bad · (holder R.checking))) *
        R.harmMass ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hH
    have h2 := mul_pos hZ hDp
    nlinarith
  refine ⟨R.toRemedy.not_superior_of_lt (by linarith), ?_⟩
  filter_upwards [R.eventually_affected] with T hT
  have := R.toRemedy.value_id_sub hT
  linarith

end Checks.Chamber

namespace TermsEmergencies.Renewal

open Classical

variable {W : World} {C : Contract W} (R : Renewal C)

theorem q_sub_q' : R.q - R.q' = (∑ s ∈ C.states.filter (C.bad · R.exec), C.prob s) -
    ∑ s ∈ C.states.filter (C.bad · R.leg), C.prob s := by
  rw [Finset.sum_filter, Finset.sum_filter]
  unfold q q'
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h1 : C.bad s R.exec <;> by_cases h2 : C.bad s R.leg <;> simp [h1, h2]

theorem superior_of_chance_le
    (hle : ∑ s ∈ C.states.filter (C.bad · R.leg), C.prob s ≤ ∑ s ∈ C.states.filter (C.bad · R.exec), C.prob s)
    (hGH : R.G ≤ R.H) : C.Superior R.renewed R.solo := by
  refine R.superior_gen ?_
  have hqq : R.q' ≤ R.q := by have := R.q_sub_q'; linarith
  have h1 : R.q' * R.G ≤ R.q * R.G := mul_le_mul_of_nonneg_right hqq R.hG
  have h2 : R.q * R.G ≤ R.q * R.H := mul_le_mul_of_nonneg_left hGH R.q_pos.le
  linarith

end TermsEmergencies.Renewal

namespace Organs

variable {W : World} {C : Contract W}

theorem separation_sub_gen {holder : C.Office → W.Being} {l l₁ l₂ : C.Law} (R₁ : Checks.Chamber C holder l l₁)
    (R₂ : Checks.Chamber C holder l l₂) (hact : R₂.acting = R₁.acting)
    (hH : R₂.harmMass = R₁.harmMass) (hL : R₂.lostMass = R₁.lostMass) (hD : R₂.delayMass = R₁.delayMass) :
    ∀ᶠ T in Filter.atTop, C.value T id l₁ - C.value T id l₂ =
      (Checks.mass C (fun s => C.bad s (holder R₁.acting) ∧ C.bad s (holder R₂.checking)) -
        Checks.mass C (fun s => C.bad s (holder R₁.acting) ∧ C.bad s (holder R₁.checking))) *
        (R₁.harmMass - R₁.lostMass) +
      (Checks.mass C (C.bad · (holder R₂.checking)) - Checks.mass C (C.bad · (holder R₁.checking))) *
        R₁.lostMass := by
  filter_upwards [R₁.eventually_affected, R₂.eventually_affected] with T h1 h2
  have e1 := R₁.toRemedy.value_id_sub h1
  have e2 := R₂.toRemedy.value_id_sub h2
  have g1 := Inst.ExplicitChances.Chamber.gain_sub_burden_gen R₁
  have g2 := Inst.ExplicitChances.Chamber.gain_sub_burden_gen R₂
  rw [hact, hH, hL, hD] at g2
  have : C.value T id l₁ - C.value T id l₂ = (C.value T id l₁ - C.value T id l) -
      (C.value T id l₂ - C.value T id l) := by ring
  rw [this, e1, e2, g1, g2]
  ring

theorem separation_sub_pair {holder : C.Office → W.Being} {l l₁ l₂ : C.Law} (R₁ : Checks.Chamber C holder l l₁)
    (R₂ : Checks.Chamber C holder l l₂) (hact : R₂.acting = R₁.acting)
    (hH : R₂.harmMass = R₁.harmMass) (hL : R₂.lostMass = R₁.lostMass) (hD : R₂.delayMass = R₁.delayMass)
    (hc : Checks.mass C (C.bad · (holder R₂.checking)) = Checks.mass C (C.bad · (holder R₁.checking))) :
    ∀ᶠ T in Filter.atTop, C.value T id l₁ - C.value T id l₂ =
      (Checks.mass C (fun s => C.bad s (holder R₁.acting) ∧ C.bad s (holder R₂.checking)) -
        Checks.mass C (fun s => C.bad s (holder R₁.acting) ∧ C.bad s (holder R₁.checking))) *
        (R₁.harmMass - R₁.lostMass) := by
  filter_upwards [separation_sub_gen R₁ R₂ hact hH hL hD] with T hT
  rw [hT, hc, sub_self, zero_mul, add_zero]

end Organs

end Lex
