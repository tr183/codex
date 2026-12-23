import Lex.Assemble
import Lex.Axioms

open Finset

namespace Lex.Checks

open Contract (superior_irrefl gain_loss)

theorem transfer {ι : Type*} (I : Finset ι) {φ : ℝ → ℝ} (hφ : Chooser φ) (α x g d : ι → ℝ)
    (hα : ∀ i ∈ I, 0 ≤ α i) (hg : ∀ i ∈ I, 0 ≤ g i) (hd : ∀ i ∈ I, 0 ≤ d i)
    (hsum : ∑ i ∈ I, α i * d i ≤ ∑ i ∈ I, α i * g i)
    (hprog : ∀ i ∈ I, ∀ j ∈ I, 0 < g i → 0 < d j → x i ≤ x j + g j - d j ∧ x i + g i ≤ x j + g j) :
    ∑ i ∈ I, α i * φ (x i) ≤ ∑ i ∈ I, α i * φ (x i + g i - d i) := by
  have hA : ∀ i ∈ I, 0 ≤ φ (x i + g i) - φ (x i) := fun i hi =>
    sub_nonneg.2 (hφ.1 (by linarith [hg i hi]))
  have hL : ∀ j ∈ I, 0 ≤ φ (x j + g j) - φ (x j + g j - d j) := fun j hj =>
    sub_nonneg.2 (hφ.1 (by linarith [hd j hj]))
  have pair : ∀ i ∈ I, ∀ j ∈ I,
      (φ (x j + g j) - φ (x j + g j - d j)) * g i ≤ (φ (x i + g i) - φ (x i)) * d j := by
    intro i hi j hj
    rcases (hg i hi).eq_or_lt with h | h
    · have h0 : g i = 0 := h.symm
      have := mul_nonneg (hA i hi) (hd j hj)
      rw [h0, mul_zero]
      rwa [h0] at this
    rcases (hd j hj).eq_or_lt with h' | h'
    · rw [← h']; simp
    obtain ⟨h1, h2⟩ := hprog i hi j hj h h'
    exact gain_loss hφ (hg i hi) (hd j hj) h1 h2
  have key : (∑ j ∈ I, α j * (φ (x j + g j) - φ (x j + g j - d j))) * (∑ i ∈ I, α i * g i) ≤
      (∑ i ∈ I, α i * (φ (x i + g i) - φ (x i))) * (∑ j ∈ I, α j * d j) := by
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm]
    refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
    have := mul_le_mul_of_nonneg_left (pair i hi j hj) (mul_nonneg (hα i hi) (hα j hj))
    linarith
  have hSA : 0 ≤ ∑ i ∈ I, α i * (φ (x i + g i) - φ (x i)) :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hα i hi) (hA i hi)
  have hD : 0 ≤ ∑ j ∈ I, α j * d j := Finset.sum_nonneg fun j hj => mul_nonneg (hα j hj) (hd j hj)
  have hLA : ∑ j ∈ I, α j * (φ (x j + g j) - φ (x j + g j - d j)) ≤
      ∑ i ∈ I, α i * (φ (x i + g i) - φ (x i)) := by
    rcases (hD.trans hsum).eq_or_lt with hG | hG
    · have hD0 : ∑ j ∈ I, α j * d j = 0 := le_antisymm (hsum.trans hG.symm.le) hD
      have hz := (Finset.sum_eq_zero_iff_of_nonneg fun j hj => mul_nonneg (hα j hj) (hd j hj)).1 hD0
      have hL0 : ∑ j ∈ I, α j * (φ (x j + g j) - φ (x j + g j - d j)) = 0 :=
        Finset.sum_eq_zero fun j hj => by
          rcases mul_eq_zero.1 (hz j hj) with h | h
          · rw [h, zero_mul]
          · rw [h, sub_zero, sub_self, mul_zero]
      rw [hL0]; exact hSA
    · exact le_of_mul_le_mul_right (key.trans (mul_le_mul_of_nonneg_left hsum hSA)) hG
  have expand : ∀ i ∈ I, α i * φ (x i + g i - d i) =
      α i * φ (x i) + α i * (φ (x i + g i) - φ (x i)) - α i * (φ (x i + g i) - φ (x i + g i - d i)) :=
    fun i _ => by ring
  rw [Finset.sum_congr rfl expand, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  linarith

variable {W : World} {C : Contract W}

open Classical in

structure Remedy (C : Contract W) (holder : C.Office → W.Being) (l l' : C.Law) where

  acting : C.Office

  checking : C.Office
  distinct : checking ≠ acting

  affected : Finset W.Being

  harm : W.Being → ℝ

  cost : C.State → W.Being → ℝ
  harm_nonneg : ∀ b, 0 ≤ harm b
  cost_nonneg : ∀ s b, 0 ≤ cost s b
  harm_out : ∀ b, b ∉ affected → harm b = 0
  cost_out : ∀ s b, b ∉ affected → cost s b = 0

  welfare_eq : ∀ s b, C.welfare l' s b =
    C.welfare l s b + (if C.bad s (holder acting) ∧ ¬ C.bad s (holder checking) then harm b else 0) - cost s b

open Classical in

noncomputable def mass (C : Contract W) (E : C.State → Prop) : ℝ := ∑ s ∈ C.states.filter E, C.prob s

end Lex.Checks

namespace Lex.ChecksOrder

variable {W : World} {C : Contract W}

open Classical in

structure EventRemedy (C : Contract W) (l l' : C.Law) where
  stops : C.State → Prop
  affected : Finset W.Being
  harm : W.Being → ℝ
  cost : C.State → W.Being → ℝ
  harm_nonneg : ∀ b, 0 ≤ harm b
  cost_nonneg : ∀ s b, 0 ≤ cost s b
  harm_out : ∀ b, b ∉ affected → harm b = 0
  cost_out : ∀ s b, b ∉ affected → cost s b = 0
  welfare_eq : ∀ s b, C.welfare l' s b = C.welfare l s b + (if stops s then harm b else 0) - cost s b

namespace EventRemedy

variable {l l' : C.Law} (R : EventRemedy C l l')

open Classical in

noncomputable def prevented (s : C.State) (b : W.Being) : ℝ := if R.stops s then R.harm b else 0

theorem welfare_eq' (s : C.State) (b : W.Being) :
    C.welfare l' s b = C.welfare l s b + R.prevented s b - R.cost s b :=
  R.welfare_eq s b

theorem prevented_nonneg (s : C.State) (b : W.Being) : 0 ≤ R.prevented s b := by
  unfold prevented; split_ifs
  · exact R.harm_nonneg b
  · exact le_rfl

theorem prevented_out (s : C.State) {b : W.Being} (hb : b ∉ R.affected) : R.prevented s b = 0 := by
  unfold prevented; split_ifs
  · exact R.harm_out b hb
  · rfl

noncomputable def gain : ℝ := ∑ s ∈ C.states, ∑ b ∈ R.affected, C.prob s * C.chance b * R.prevented s b

noncomputable def burden : ℝ := ∑ s ∈ C.states, ∑ b ∈ R.affected, C.prob s * C.chance b * R.cost s b

noncomputable def harmMass : ℝ := ∑ b ∈ R.affected, C.chance b * R.harm b

def Worth : Prop := R.burden < R.gain

def Progressive : Prop :=
  ∀ s b s' b', 0 < R.prevented s b → 0 < R.cost s' b' →
    C.welfare l s b ≤ C.welfare l' s' b' ∧
      C.welfare l s b + R.prevented s b ≤ C.welfare l s' b' + R.prevented s' b'

theorem eventually_affected : ∀ᶠ T in Filter.atTop, R.affected ⊆ W.upto T :=
  Filter.eventually_atTop.2 ⟨R.affected.sup W.gen, fun _ hT _ hb =>
    W.mem_upto.2 ((Finset.le_sup hb).trans hT)⟩

theorem gain_upto {T : ℕ} (hT : R.affected ⊆ W.upto T) :
    R.gain = ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * R.prevented s b :=
  Finset.sum_congr rfl fun s _ => Finset.sum_subset hT fun b _ hb => by rw [R.prevented_out s hb, mul_zero]

theorem burden_upto {T : ℕ} (hT : R.affected ⊆ W.upto T) :
    R.burden = ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * R.cost s b :=
  Finset.sum_congr rfl fun s _ => Finset.sum_subset hT fun b _ hb => by rw [R.cost_out s b hb, mul_zero]

theorem value_id_sub {T : ℕ} (hT : R.affected ⊆ W.upto T) :
    C.value T id l' - C.value T id l = R.gain - R.burden := by
  rw [R.gain_upto hT, R.burden_upto hT]
  unfold Contract.value
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [id_eq, R.welfare_eq']
  ring

theorem prefers (hp : R.Progressive) (hw : R.burden ≤ R.gain) : C.Prefers l' l := by
  filter_upwards [R.eventually_affected] with T hT φ hφ
  have key := Checks.transfer (C.states ×ˢ W.upto T) hφ (fun i => C.prob i.1 * C.chance i.2)
    (fun i => C.welfare l i.1 i.2) (fun i => R.prevented i.1 i.2) (fun i => R.cost i.1 i.2)
    (fun i _ => (Contract.weight_pos i.1 i.2).le) (fun i _ => R.prevented_nonneg i.1 i.2)
    (fun i _ => R.cost_nonneg i.1 i.2)
    (by simp only [Finset.sum_product]; rw [← R.gain_upto hT, ← R.burden_upto hT]; exact hw)
    (fun i _ j _ hi hj => by
      have := hp i.1 i.2 j.1 j.2 hi hj
      rw [R.welfare_eq'] at this
      exact this)
  simp only [Finset.sum_product] at key
  simp only [Contract.value, R.welfare_eq']
  exact key

theorem superior (hp : R.Progressive) (hw : R.Worth) : C.Superior l' l := by
  refine ⟨R.prefers hp hw.le, id, chooser_id, ?_⟩
  filter_upwards [R.eventually_affected] with T hT
  have := R.value_id_sub hT
  unfold Worth at hw
  linarith

theorem prefers_iff (hp : R.Progressive) : C.Prefers l' l ↔ R.burden ≤ R.gain := by
  refine ⟨fun h => ?_, R.prefers hp⟩
  obtain ⟨T, hT, hv⟩ := (R.eventually_affected.and (h.apply id chooser_id)).exists
  have := R.value_id_sub hT
  linarith

theorem util_better (hw : R.Worth) : ∀ᶠ T in Filter.atTop, C.value T id l < C.value T id l' := by
  filter_upwards [R.eventually_affected] with T hT
  have := R.value_id_sub hT
  unfold Worth at hw
  linarith

theorem not_superior_of_lt (hw : R.gain < R.burden) : ¬ C.Superior l' l := by
  rintro ⟨hp, -⟩
  obtain ⟨T, hT, hv⟩ := (R.eventually_affected.and (hp.apply id chooser_id)).exists
  have := R.value_id_sub hT
  linarith

theorem burden_le_of_superior (hs : C.Superior l' l) : R.burden ≤ R.gain := by
  obtain ⟨T, hT, hv⟩ := (R.eventually_affected.and (hs.1.apply id chooser_id)).exists
  have := R.value_id_sub hT
  linarith

theorem gain_eq : R.gain = Checks.mass C R.stops * R.harmMass := by
  classical
  unfold gain Checks.mass harmMass
  rw [Finset.sum_filter, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : R.stops s
  · rw [ite_eq_left hs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    unfold prevented
    rw [ite_eq_left hs]
    ring
  · rw [ite_eq_right hs, zero_mul]
    refine Finset.sum_eq_zero fun b _ => ?_
    unfold prevented
    rw [ite_eq_right hs, mul_zero]

end EventRemedy

end Lex.ChecksOrder

namespace Lex.Checks

open Contract (superior_irrefl gain_loss)

variable {W : World} {C : Contract W}

namespace Remedy

variable {holder : C.Office → W.Being} {l l' : C.Law} (R : Remedy C holder l l')

def stops (s : C.State) : Prop := C.bad s (holder R.acting) ∧ ¬ C.bad s (holder R.checking)

open Classical in

noncomputable def prevented (s : C.State) (b : W.Being) : ℝ :=
  if C.bad s (holder R.acting) ∧ ¬ C.bad s (holder R.checking) then R.harm b else 0

theorem welfare_eq' (s : C.State) (b : W.Being) :
    C.welfare l' s b = C.welfare l s b + R.prevented s b - R.cost s b :=
  R.welfare_eq s b

theorem prevented_nonneg (s : C.State) (b : W.Being) : 0 ≤ R.prevented s b := by
  unfold prevented; split_ifs
  · exact R.harm_nonneg b
  · exact le_rfl

theorem prevented_out (s : C.State) {b : W.Being} (hb : b ∉ R.affected) : R.prevented s b = 0 := by
  unfold prevented; split_ifs
  · exact R.harm_out b hb
  · rfl

noncomputable def gain : ℝ :=
  ∑ s ∈ C.states, ∑ b ∈ R.affected, C.prob s * C.chance b * R.prevented s b

noncomputable def burden : ℝ :=
  ∑ s ∈ C.states, ∑ b ∈ R.affected, C.prob s * C.chance b * R.cost s b

noncomputable def harmMass : ℝ := ∑ b ∈ R.affected, C.chance b * R.harm b

def Worth : Prop := R.burden < R.gain

def Progressive : Prop :=
  ∀ s b s' b', 0 < R.prevented s b → 0 < R.cost s' b' →
    C.welfare l s b ≤ C.welfare l' s' b' ∧
      C.welfare l s b + R.prevented s b ≤ C.welfare l s' b' + R.prevented s' b'

theorem eventually_affected : ∀ᶠ T in Filter.atTop, R.affected ⊆ W.upto T :=
  Filter.eventually_atTop.2 ⟨R.affected.sup W.gen, fun _ hT _ hb =>
    W.mem_upto.2 ((Finset.le_sup hb).trans hT)⟩

theorem gain_upto {T : ℕ} (hT : R.affected ⊆ W.upto T) :
    R.gain = ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * R.prevented s b :=
  Finset.sum_congr rfl fun s _ => Finset.sum_subset hT fun b _ hb => by rw [R.prevented_out s hb, mul_zero]

theorem burden_upto {T : ℕ} (hT : R.affected ⊆ W.upto T) :
    R.burden = ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * R.cost s b :=
  Finset.sum_congr rfl fun s _ => Finset.sum_subset hT fun b _ hb => by rw [R.cost_out s b hb, mul_zero]

noncomputable def toEvent : ChecksOrder.EventRemedy C l l' where
  stops := R.stops
  affected := R.affected
  harm := R.harm
  cost := R.cost
  harm_nonneg := R.harm_nonneg
  cost_nonneg := R.cost_nonneg
  harm_out := R.harm_out
  cost_out := R.cost_out
  welfare_eq s b := by
    classical
    rw [R.welfare_eq s b]
    congr 2
    exact if_congr Iff.rfl rfl rfl

theorem toEvent_prevented (s : C.State) (b : W.Being) : R.toEvent.prevented s b = R.prevented s b := by
  classical
  unfold ChecksOrder.EventRemedy.prevented prevented
  exact if_congr Iff.rfl rfl rfl

theorem toEvent_gain : R.toEvent.gain = R.gain := by
  unfold ChecksOrder.EventRemedy.gain gain
  simp only [toEvent_prevented]
  rfl

theorem toEvent_burden : R.toEvent.burden = R.burden := rfl

theorem toEvent_worth : R.toEvent.Worth ↔ R.Worth := by
  unfold ChecksOrder.EventRemedy.Worth Worth
  rw [toEvent_gain, toEvent_burden]

theorem toEvent_progressive (h : R.Progressive) : R.toEvent.Progressive := by
  intro s b s' b' h1 h2
  rw [toEvent_prevented, toEvent_prevented]
  rw [toEvent_prevented] at h1
  exact h s b s' b' h1 h2

theorem value_id_sub {T : ℕ} (hT : R.affected ⊆ W.upto T) :
    C.value T id l' - C.value T id l = R.gain - R.burden := by
  rw [← R.toEvent_gain, ← R.toEvent_burden]; exact R.toEvent.value_id_sub hT

theorem prefers (hp : R.Progressive) (hw : R.burden ≤ R.gain) : C.Prefers l' l :=
  R.toEvent.prefers (R.toEvent_progressive hp) (by rwa [R.toEvent_gain, R.toEvent_burden])

theorem prefers_iff (hp : R.Progressive) : C.Prefers l' l ↔ R.burden ≤ R.gain := by
  rw [R.toEvent.prefers_iff (R.toEvent_progressive hp), R.toEvent_gain, R.toEvent_burden]

theorem superior (hp : R.Progressive) (hw : R.Worth) : C.Superior l' l :=
  R.toEvent.superior (R.toEvent_progressive hp) (R.toEvent_worth.2 hw)

theorem util_better (hw : R.Worth) : ∀ᶠ T in Filter.atTop, C.value T id l < C.value T id l' :=
  R.toEvent.util_better (R.toEvent_worth.2 hw)

theorem not_superior_of_lt (hw : R.gain < R.burden) : ¬ C.Superior l' l :=
  R.toEvent.not_superior_of_lt (by rwa [R.toEvent_gain, R.toEvent_burden])

theorem burden_le_of_superior (hs : C.Superior l' l) : R.burden ≤ R.gain := by
  have := R.toEvent.burden_le_of_superior hs
  rwa [R.toEvent_gain, R.toEvent_burden] at this

end Remedy

theorem prevented_zero_of_together {holder : C.Office → W.Being} {lP lW : C.Law} (R : Remedy C holder lP lW)
    (h : ∀ s, C.bad s (holder R.acting) → C.bad s (holder R.checking)) (s : C.State) (b : W.Being) :
    R.prevented s b = 0 := by
  unfold Remedy.prevented
  split_ifs with hh
  · exact absurd (h s hh.1) hh.2
  · rfl

theorem dependent_warrant_not_superior {holder : C.Office → W.Being} {lP lW : C.Law}
    (R : Remedy C holder lP lW) (h : ∀ s, C.bad s (holder R.acting) → C.bad s (holder R.checking)) :
    ¬ C.Superior lW lP :=
  Contract.not_superior_of_le fun s b => by
    rw [R.welfare_eq', prevented_zero_of_together R h s b]
    linarith [R.cost_nonneg s b]

noncomputable def total (C : Contract W) : ℝ := ∑ s ∈ C.states, C.prob s

noncomputable def badChance (C : Contract W) (b : W.Being) : ℝ := mass C (C.bad · b) / total C

noncomputable def jointBad (C : Contract W) (b b' : W.Being) : ℝ :=
  mass C (fun s => C.bad s b ∧ C.bad s b') / total C

def Independent (C : Contract W) (b b' : W.Being) : Prop :=
  jointBad C b b' = badChance C b * badChance C b'

theorem badChance_eq (hE : C.EqualBadChance) {b b' : W.Being} (hb : W.actor b) (hb' : W.actor b') : badChance C b = badChance C b' := by
  unfold badChance mass
  rw [hE b b' hb hb']

theorem total_pos {b : W.Being} (hb : W.actor b) : 0 < total C := by
  obtain ⟨s, -⟩ := (C.bad_possible b hb).1
  exact Finset.sum_pos (fun s _ => C.prob_pos s) ⟨s, C.mem_states s⟩

theorem mass_nonneg (E : C.State → Prop) : 0 ≤ mass C E :=
  Finset.sum_nonneg fun s _ => (C.prob_pos s).le

theorem jointBad_le (b b' : W.Being) : jointBad C b b' ≤ badChance C b := by
  unfold jointBad badChance mass
  apply div_le_div_of_nonneg_right _ (Finset.sum_nonneg fun s _ => (C.prob_pos s).le)
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_le_sum fun s _ => ?_
  by_cases h1 : C.bad s b
  · by_cases h2 : C.bad s b'
    · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left h1]
    · rw [ite_eq_right (fun h => h2 h.2), ite_eq_left h1]; exact (C.prob_pos s).le
  · rw [ite_eq_right (fun h => h1 h.1), ite_eq_right h1]

theorem jointBad_nonneg (b b' : W.Being) : 0 ≤ jointBad C b b' :=
  div_nonneg (mass_nonneg _) (Finset.sum_nonneg fun s _ => (C.prob_pos s).le)

namespace Remedy

variable {holder : C.Office → W.Being} {l l' : C.Law} (R : Remedy C holder l l')

theorem gain_eq : R.gain = mass C R.stops * R.harmMass := by
  rw [← R.toEvent_gain]; exact R.toEvent.gain_eq

theorem mass_stops : mass C R.stops = mass C (C.bad · (holder R.acting)) -
    mass C (fun s => C.bad s (holder R.acting) ∧ C.bad s (holder R.checking)) := by
  unfold mass stops
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h1 : C.bad s (holder R.acting)
  · by_cases h2 : C.bad s (holder R.checking)
    · rw [ite_eq_right (fun h => h.2 h2), ite_eq_left h1, ite_eq_left ⟨h1, h2⟩, sub_self]
    · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left h1, ite_eq_right (fun h => h2 h.2), sub_zero]
  · rw [ite_eq_right (fun h => h1 h.1), ite_eq_right h1, ite_eq_right (fun h => h1 h.1), sub_zero]

theorem worth_iff (hZ : 0 < total C) :
    R.Worth ↔ R.burden / total C <
      (badChance C (holder R.acting) - jointBad C (holder R.acting) (holder R.checking)) * R.harmMass := by
  unfold Worth badChance jointBad
  rw [R.gain_eq, R.mass_stops, div_lt_iff₀ hZ]
  have : (mass C (C.bad · (holder R.acting)) / total C -
      mass C (fun s => C.bad s (holder R.acting) ∧ C.bad s (holder R.checking)) / total C) * R.harmMass *
        total C = (mass C (C.bad · (holder R.acting)) -
      mass C (fun s => C.bad s (holder R.acting) ∧ C.bad s (holder R.checking))) * R.harmMass := by
    field_simp
  rw [this]

theorem worth_iff_indep (hE : C.EqualBadChance) (ha : W.actor (holder R.acting)) (hc : W.actor (holder R.checking))
    (hind : Independent C (holder R.acting) (holder R.checking)) (κ : W.Being → ℝ)
    (hκ : ∀ s b, R.cost s b = κ b) :
    R.Worth ↔ ∑ b ∈ R.affected, C.chance b * κ b <
      badChance C (holder R.acting) * (1 - badChance C (holder R.acting)) * R.harmMass := by
  have hZ := total_pos (C := C) ha
  rw [R.worth_iff hZ, hind, badChance_eq hE hc ha]
  have hb : R.burden = total C * ∑ b ∈ R.affected, C.chance b * κ b := by
    unfold burden total
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hκ]; ring
  rw [hb, mul_div_cancel_left₀ _ hZ.ne']
  have : ∀ p : ℝ, p - p * p = p * (1 - p) := fun p => by ring
  rw [this]

theorem prevented_eq_zero_of_same (h : holder R.checking = holder R.acting) (s : C.State) (b : W.Being) :
    R.prevented s b = 0 := by
  unfold prevented
  rw [ite_eq_right]
  rintro ⟨h1, h2⟩
  rw [h] at h2
  exact h2 h1

theorem same_holder_prefers_unchecked (h : holder R.checking = holder R.acting) : C.Prefers l l' :=
  Contract.prefers_of_le fun s b => by
    rw [R.welfare_eq', R.prevented_eq_zero_of_same h]
    linarith [R.cost_nonneg s b]

theorem same_holder_not_superior (h : holder R.checking = holder R.acting) : ¬ C.Superior l' l :=
  Contract.not_superior_of_le fun s b => by
    rw [R.welfare_eq', R.prevented_eq_zero_of_same h]
    linarith [R.cost_nonneg s b]

end Remedy

structure CheckPremise (C : Contract W) (holder : C.Office → W.Being) : Prop where
  holder_actor : ∀ o, W.actor (holder o)
  office : ∀ l ∈ C.feasible, ∀ o, (¬ ∃ o', o' ≠ o ∧ C.checks l o' o) →
    ∃ l' ∈ C.feasible, ∃ R : Remedy C holder l l',
      R.acting = o ∧ C.checks l' R.checking o ∧ R.Worth ∧ R.Progressive
  act : ∀ l ∈ C.feasible, ∀ a, C.coercive a → (¬ ∃ o o', o ≠ o' ∧ o ∈ C.needs l a ∧ o' ∈ C.needs l a) →
    ∃ l' ∈ C.feasible, ∃ R : Remedy C holder l l',
      R.acting ∈ C.needs l' a ∧ R.checking ∈ C.needs l' a ∧ R.Worth ∧ R.Progressive

theorem checked_of_justified {holder : C.Office → W.Being} {l : C.Law} (h : C.Justified l)
    (P : CheckPremise C holder) :
    (∀ o, ∃ o', o' ≠ o ∧ C.checks l o' o) ∧
      (∀ a, C.coercive a → ∃ o o', o ≠ o' ∧ o ∈ C.needs l a ∧ o' ∈ C.needs l a) := by
  refine ⟨fun o => ?_, fun a ha => ?_⟩
  · by_contra hn
    obtain ⟨l', hl', R, -, -, hw, hp⟩ := P.office l h.1 o hn
    exact h.2 l' hl' (R.superior hp hw)
  · by_contra hn
    obtain ⟨l', hl', R, -, -, hw, hp⟩ := P.act l h.1 a ha hn
    exact h.2 l' hl' (R.superior hp hw)

theorem justified_checked {holder : C.Office → W.Being} {l : C.Law} (h : C.Justified l)
    (P : CheckPremise C holder) : C.Checked l :=
  ⟨(checked_of_justified h P).1, (checked_of_justified h P).2, h.not_too_concentrated⟩

structure CheckPremiseH (C : Contract W) (holder : C.Office → W.Being) : Prop where
  holder_actor : ∀ o, W.actor (holder o)
  office : ∀ l ∈ C.feasible, ∀ o, (¬ ∃ o', holder o' ≠ holder o ∧ C.checks l o' o) →
    ∃ l' ∈ C.feasible, ∃ R : Remedy C holder l l',
      R.acting = o ∧ C.checks l' R.checking o ∧ R.Worth ∧ R.Progressive
  act : ∀ l ∈ C.feasible, ∀ a, C.coercive a → (¬ ∃ o o', holder o ≠ holder o' ∧ o ∈ C.needs l a ∧ o' ∈ C.needs l a) →
    ∃ l' ∈ C.feasible, ∃ R : Remedy C holder l l',
      R.acting ∈ C.needs l' a ∧ R.checking ∈ C.needs l' a ∧ R.Worth ∧ R.Progressive

theorem justified_checkedH {holder : C.Office → W.Being} {l : C.Law} (h : C.Justified l)
    (P : CheckPremiseH C holder) : C.CheckedH holder l := by
  refine ⟨fun o => ?_, fun a ha => ?_, h.not_too_concentrated⟩
  · by_contra hn
    obtain ⟨l', hl', R, -, -, hw, hp⟩ := P.office l h.1 o hn
    exact h.2 l' hl' (R.superior hp hw)
  · by_contra hn
    obtain ⟨l', hl', R, -, -, hw, hp⟩ := P.act l h.1 a ha hn
    exact h.2 l' hl' (R.superior hp hw)

theorem CheckPremise.toH {holder : C.Office → W.Being} (P : CheckPremise C holder)
    (hinj : Function.Injective holder) : CheckPremiseH C holder where
  holder_actor := P.holder_actor
  office l hl o hn := P.office l hl o fun ⟨o', hne, hc⟩ => hn ⟨o', fun e => hne (hinj e), hc⟩
  act l hl a ha hn := P.act l hl a ha fun ⟨o, o', hne, h1, h2⟩ => hn ⟨o, o', fun e => hne (hinj e), h1, h2⟩

structure CheckPremiseC (C : Contract W) (holder : C.Office → W.Being) (K : Control C) : Prop where
  holder_actor : ∀ o, W.actor (holder o)
  office : ∀ l ∈ C.feasible, ∀ o, (¬ ∃ o', ¬ K.Same (holder o') (holder o) ∧ C.checks l o' o) →
    ∃ l' ∈ C.feasible, ∃ R : Remedy C holder l l',
      R.acting = o ∧ C.checks l' R.checking o ∧ R.Worth ∧ R.Progressive
  act : ∀ l ∈ C.feasible, ∀ a, C.coercive a →
    (¬ ∃ o o', ¬ K.Same (holder o) (holder o') ∧ o ∈ C.needs l a ∧ o' ∈ C.needs l a) →
    ∃ l' ∈ C.feasible, ∃ R : Remedy C holder l l',
      R.acting ∈ C.needs l' a ∧ R.checking ∈ C.needs l' a ∧ R.Worth ∧ R.Progressive

theorem justified_checkedC {holder : C.Office → W.Being} {K : Control C} {l : C.Law} (h : C.Justified l)
    (P : CheckPremiseC C holder K) : C.CheckedC holder K l := by
  refine ⟨fun o => ?_, fun a ha => ?_, (Contract.Justified.not_too_concentratedC (K := K) h).1,
    (Contract.Justified.not_too_concentratedC (K := K) h).2⟩
  · by_contra hn
    obtain ⟨l', hl', R, -, -, hw, hp⟩ := P.office l h.1 o hn
    exact h.2 l' hl' (R.superior hp hw)
  · by_contra hn
    obtain ⟨l', hl', R, -, -, hw, hp⟩ := P.act l h.1 a ha hn
    exact h.2 l' hl' (R.superior hp hw)

theorem CheckPremiseH.toC {holder : C.Office → W.Being} {K : Control C} (P : CheckPremiseH C holder)
    (hK : ∀ o o', K.Same (holder o) (holder o') → holder o = holder o') : CheckPremiseC C holder K where
  holder_actor := P.holder_actor
  office l hl o hn := P.office l hl o fun ⟨o', hne, hc⟩ => hn ⟨o', fun hs => hne (hK o' o hs), hc⟩
  act l hl a ha hn := P.act l hl a ha fun ⟨o, o', hne, h1, h2⟩ => hn ⟨o, o', fun hs => hne (hK o o' hs), h1, h2⟩

def UtilJustified (C : Contract W) (l : C.Law) : Prop :=
  l ∈ C.feasible ∧ ∀ l' ∈ C.feasible, ¬ ∀ᶠ T in Filter.atTop, C.value T id l < C.value T id l'

structure UtilCheckPremise (C : Contract W) (holder : C.Office → W.Being) : Prop where
  holder_actor : ∀ o, W.actor (holder o)
  office : ∀ l ∈ C.feasible, ∀ o, (¬ ∃ o', o' ≠ o ∧ C.checks l o' o) →
    ∃ l' ∈ C.feasible, ∃ R : Remedy C holder l l', R.acting = o ∧ C.checks l' R.checking o ∧ R.Worth
  act : ∀ l ∈ C.feasible, ∀ a, C.coercive a → (¬ ∃ o o', o ≠ o' ∧ o ∈ C.needs l a ∧ o' ∈ C.needs l a) →
    ∃ l' ∈ C.feasible, ∃ R : Remedy C holder l l',
      R.acting ∈ C.needs l' a ∧ R.checking ∈ C.needs l' a ∧ R.Worth

theorem CheckPremise.toUtil {holder : C.Office → W.Being} (P : CheckPremise C holder) :
    UtilCheckPremise C holder where
  holder_actor := P.holder_actor
  office l hl o hn := by
    obtain ⟨l', hl', R, h1, h2, h3, -⟩ := P.office l hl o hn
    exact ⟨l', hl', R, h1, h2, h3⟩
  act l hl a ha hn := by
    obtain ⟨l', hl', R, h1, h2, h3, -⟩ := P.act l hl a ha hn
    exact ⟨l', hl', R, h1, h2, h3⟩

theorem util_checked {holder : C.Office → W.Being} {l : C.Law} (h : UtilJustified C l)
    (P : UtilCheckPremise C holder) :
    (∀ o, ∃ o', o' ≠ o ∧ C.checks l o' o) ∧
      (∀ a, C.coercive a → ∃ o o', o ≠ o' ∧ o ∈ C.needs l a ∧ o' ∈ C.needs l a) := by
  refine ⟨fun o => ?_, fun a ha => ?_⟩
  · by_contra hn
    obtain ⟨l', hl', R, -, -, hw⟩ := P.office l h.1 o hn
    exact h.2 l' hl' (R.util_better hw)
  · by_contra hn
    obtain ⟨l', hl', R, -, -, hw⟩ := P.act l h.1 a ha hn
    exact h.2 l' hl' (R.util_better hw)

theorem justified_of_util_best {l : C.Law} (hl : l ∈ C.feasible)
    (h : ∀ l' ∈ C.feasible, l' ≠ l → ∀ᶠ T in Filter.atTop, C.value T id l' < C.value T id l) :
    C.Justified l := by
  refine ⟨hl, fun l' hl' hs => ?_⟩
  by_cases he : l' = l
  · subst he; exact superior_irrefl l' hs
  · obtain ⟨T, h1, h2⟩ := ((hs.1.apply id chooser_id).and (h l' hl' he)).exists
    exact absurd h1 (not_le.2 h2)

theorem justified_of_best_for {l : C.Law} (hl : l ∈ C.feasible) {φ : ℝ → ℝ} (hφ : Chooser φ)
    (h : ∀ l' ∈ C.feasible, l' ≠ l → ∀ᶠ T in Filter.atTop, C.value T φ l' < C.value T φ l) :
    C.Justified l := by
  refine ⟨hl, fun l' hl' hs => ?_⟩
  by_cases he : l' = l
  · subst he; exact superior_irrefl l' hs
  · obtain ⟨T, h1, h2⟩ := ((hs.1.apply φ hφ).and (h l' hl' he)).exists
    exact absurd h1 (not_le.2 h2)

namespace TwoOffices

abbrev B := Fin 5

def kindT : B → Kind := ![.human, .ai, .human, .merged, .human]

def substrateT : B → Substrate := ![.body, .cyber, .body, .cyber, .body]

abbrev world : World where
  Being := B
  Entity := Unit
  kind := kindT
  substrate := substrateT
  place _ := .earth
  gen _ := 0
  sentient _ := True
  party _ := True
  actor _ := True
  members _ := Set.univ
  Right := Unit
  capable _ _ := True
  Liberty := Unit
  Lineage := B
  lineage b := b
  lives := fun b => by fin_cases b <;> simp [kindT, substrateT, Kind.Lives]
  entity_backed := fun _ => ⟨0, trivial⟩
  animal_sentient := fun _ _ => trivial
  animal_not_party := fun b hb => by fin_cases b <;> simp [kindT] at hb
  earth_now := fun _ _ => rfl
  finite_upto := fun _ => Set.toFinite _
  lineage_kind := fun b b' h => by rw [show b = b' from h]
  finite_lineage := fun _ => Set.toFinite _
  lineage_single := fun _ _ h _ => h

abbrev S := Bool × Bool

def badT (s : S) (b : B) : Prop :=
  (b = 0 ∧ s.1 = true) ∨ (b = 1 ∧ s.2 = true) ∨ (b = 2 ∧ s.1 = false) ∨ (b = 3 ∧ s.2 = false) ∨
    (b = 4 ∧ s.1 ≠ s.2)

instance (s : S) (b : B) : Decidable (badT s b) := by unfold badT; infer_instance

def checkedT (l : S) (o : Fin 2) : Bool := if o = 0 then l.1 else l.2

def payT (r : Bool) (o : Fin 2) : B := if r then (if o = 0 then 2 else 3) else 4

def harmed0 (l s : S) : Bool := s.1 && !(l.1 && !s.2)

def harmed1 (l s : S) : Bool := s.2 && !(l.2 && !s.1)

noncomputable def sufferingT (H c : ℝ) (r : Bool) (l s : S) (b : B) : ℝ :=
  (if b = 2 ∧ harmed0 l s = true then H else 0) + (if b = 3 ∧ harmed1 l s = true then H else 0) +
    (if b = payT r 0 ∧ l.1 = true then c else 0) + (if b = payT r 1 ∧ l.2 = true then c else 0)

noncomputable def shareT (b : B) : ℝ := if b = 4 then 1 else 0

theorem shareT_nonneg (b : B) : 0 ≤ shareT b := by unfold shareT; split_ifs <;> norm_num

def holderT : Fin 2 → B := ![0, 1]

noncomputable abbrev cm (H c : ℝ) (hH : 0 ≤ H) (hc : 0 ≤ c) (r : Bool) : Contract world :=
  Assemble.assemble S Set.univ
    { State := S, states := Finset.univ, bad := badT
      some_bad := fun s => ⟨if s.1 then 0 else 2, by rcases s with ⟨_ | _, _ | _⟩ <;> decide⟩
      some_good := fun s => ⟨if s.1 then 2 else 0, trivial, by rcases s with ⟨_ | _, _ | _⟩ <;> decide⟩
      bad_possible := fun b _ => by fin_cases b <;> decide
      animal_lower := fun b _ hb _ => by apply le_of_lt; fin_cases b <;> simp [kindT] at hb }
    { welfare := fun l s b => shareT b + 1 - sufferingT H c r l s b, suffering := fun l s b => sufferingT H c r l s b
      share := fun _ _ b => shareT b, good := fun _ x e => x + e, env := fun _ _ _ _ => 1, use := fun _ _ _ _ => 1
      regen := fun _ x => x + 1, suffering_nonneg := fun l s b => by unfold sufferingT; split_ifs <;> linarith
      welfare_eq := fun _ _ _ => rfl, good_mono_share := fun _ _ _ _ h => by simpa using h
      good_mono_env := fun _ _ _ _ h => by simpa using h, regen_mono := fun _ _ _ h => by simpa using h
      share_nonneg := fun _ _ b => shareT_nonneg b
      budget := fun _ _ _ _ g _ => by
        calc ∑ b ∈ g, shareT b ≤ ∑ b, shareT b := Finset.sum_le_univ_sum_of_nonneg shareT_nonneg
          _ = 1 := by simp [shareT] }
    (N := { Office := Fin 2, Act := Fin 2, coercive := fun _ => True
            checks := fun l o' o => o' ≠ o ∧ checkedT l o = true
            needs := fun l a => if checkedT l a = true then Set.univ else {a} })

variable {H c : ℝ} {hH : 0 ≤ H} {hc : 0 ≤ c} {r : Bool}

theorem cm_equalBadChance (H c : ℝ) (hH : 0 ≤ H) (hc : 0 ≤ c) (r : Bool) : (cm H c hH hc r).EqualBadChance := by
  intro b b' _ _
  rw [Finset.sum_filter, Finset.sum_filter]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  fin_cases b <;> fin_cases b' <;> simp [badT]

theorem upto_eq (T : ℕ) : world.upto T = Finset.univ := by
  ext b
  simp only [Finset.mem_univ, iff_true]
  exact world.mem_upto.2 (Nat.zero_le T)

theorem holders_independent : Independent (cm H c hH hc r) (holderT 0) (holderT 1) := by
  unfold Independent jointBad badChance mass total
  simp only [Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_bool]
  norm_num [holderT, badT]

noncomputable def rem0 (H c : ℝ) (hH : 0 ≤ H) (hc : 0 ≤ c) (r : Bool) (x : Bool) :
    Remedy (cm H c hH hc r) holderT (false, x) (true, x) where
  acting := 0
  checking := 1
  distinct := (by decide : (1 : Fin 2) ≠ 0)
  affected := Finset.univ
  harm b := if b = 2 then H else 0
  cost _ b := if b = payT r 0 then c else 0
  harm_nonneg b := by split_ifs <;> linarith
  cost_nonneg _ b := by split_ifs <;> linarith
  harm_out b hb := absurd (Finset.mem_univ b) hb
  cost_out _ b hb := absurd (Finset.mem_univ b) hb
  welfare_eq s b := by
    rcases s with ⟨_ | _, _ | _⟩ <;> cases x <;> cases r <;> fin_cases b <;>
      simp [sufferingT, shareT, payT, holderT, badT, harmed0, harmed1] <;> ring

noncomputable def rem1 (H c : ℝ) (hH : 0 ≤ H) (hc : 0 ≤ c) (r : Bool) (x : Bool) :
    Remedy (cm H c hH hc r) holderT (x, false) (x, true) where
  acting := 1
  checking := 0
  distinct := (by decide : (0 : Fin 2) ≠ 1)
  affected := Finset.univ
  harm b := if b = 3 then H else 0
  cost _ b := if b = payT r 1 then c else 0
  harm_nonneg b := by split_ifs <;> linarith
  cost_nonneg _ b := by split_ifs <;> linarith
  harm_out b hb := absurd (Finset.mem_univ b) hb
  cost_out _ b hb := absurd (Finset.mem_univ b) hb
  welfare_eq s b := by
    rcases s with ⟨_ | _, _ | _⟩ <;> cases x <;> cases r <;> fin_cases b <;>
      simp [sufferingT, shareT, payT, holderT, badT, harmed0, harmed1] <;> ring

theorem gain_rem0 (x : Bool) : (rem0 H c hH hc r x).gain = H := by
  simp [Remedy.gain, Remedy.prevented, rem0, Fintype.sum_prod_type, holderT, badT]

theorem burden_rem0 (x : Bool) : (rem0 H c hH hc r x).burden = 4 * c := by
  cases r <;> simp [Remedy.burden, rem0, payT]

theorem gain_rem1 (x : Bool) : (rem1 H c hH hc r x).gain = H := by
  simp [Remedy.gain, Remedy.prevented, rem1, Fintype.sum_prod_type, holderT, badT]

theorem burden_rem1 (x : Bool) : (rem1 H c hH hc r x).burden = 4 * c := by
  cases r <;> simp [Remedy.burden, rem1, payT]

theorem badChance_holder (o : Fin 2) : badChance (cm H c hH hc r) (holderT o) = 1 / 2 := by
  unfold badChance mass total
  simp only [Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_bool]
  fin_cases o <;> norm_num [holderT, badT]

theorem worth_rem0_iff (x : Bool) : (rem0 H c hH hc r x).Worth ↔ c < 1 / 2 * (1 - 1 / 2) * H := by
  rw [(rem0 H c hH hc r x).worth_iff_indep (cm_equalBadChance H c hH hc r) trivial trivial holders_independent
    (fun b => if b = payT r 0 then c else 0) (fun _ _ => rfl)]
  have h1 : (rem0 H c hH hc r x).harmMass = H := by simp [Remedy.harmMass, rem0]
  have h2 : ∑ b ∈ (rem0 H c hH hc r x).affected,
      (cm H c hH hc r).chance b * (if b = payT r 0 then c else 0) = c := by simp [rem0]
  have h3 : badChance (cm H c hH hc r) (holderT (rem0 H c hH hc r x).acting) = 1 / 2 := badChance_holder 0
  rw [h1, h2, h3]

theorem value_check0 (T : ℕ) (x : Bool) :
    (cm H c hH hc r).value T id (true, x) = (cm H c hH hc r).value T id (false, x) + (H - 4 * c) := by
  have := (rem0 H c hH hc r x).value_id_sub (T := T) (by rw [upto_eq]; exact Finset.subset_univ _)
  rw [gain_rem0, burden_rem0] at this
  linarith

theorem value_check1 (T : ℕ) (x : Bool) :
    (cm H c hH hc r).value T id (x, true) = (cm H c hH hc r).value T id (x, false) + (H - 4 * c) := by
  have := (rem1 H c hH hc r x).value_id_sub (T := T) (by rw [upto_eq]; exact Finset.subset_univ _)
  rw [gain_rem1, burden_rem1] at this
  linarith

def nChecks (l : S) : ℝ := (if l.1 then 1 else 0) + (if l.2 then 1 else 0)

theorem value_id_eq (T : ℕ) (l : S) :
    (cm H c hH hc r).value T id l = (cm H c hH hc r).value T id (false, false) + (H - 4 * c) * nChecks l := by
  rcases l with ⟨_ | _, _ | _⟩
  · simp [nChecks]
  · rw [value_check1]; simp [nChecks]
  · rw [value_check0]; simp [nChecks]
  · rw [value_check1, value_check0]; simp [nChecks]; ring

theorem checked_justified (h : 4 * c < H) : (cm H c hH hc r).Justified (true, true) := by
  refine justified_of_util_best (Set.mem_univ _) fun l' _ hne => Filter.Eventually.of_forall fun T => ?_
  rw [value_id_eq T l', value_id_eq T (true, true)]
  have hn : nChecks l' < nChecks (true, true) := by
    rcases l' with ⟨_ | _, _ | _⟩ <;> simp_all [nChecks]
  have : 0 < H - 4 * c := by linarith
  nlinarith

theorem unchecked_justified (h : H < 4 * c) : (cm H c hH hc r).Justified (false, false) := by
  refine justified_of_util_best (Set.mem_univ _) fun l' _ hne => Filter.Eventually.of_forall fun T => ?_
  rw [value_id_eq T l']
  have hn : 0 < nChecks l' := by
    rcases l' with ⟨_ | _, _ | _⟩ <;> simp_all [nChecks]
  have : H - 4 * c < 0 := by linarith
  nlinarith

theorem unchecked_not_checked :
    ¬ (∀ o, ∃ o', o' ≠ o ∧ (cm H c hH hc r).checks (false, false) o' o) ∧
      ¬ (∀ a, (cm H c hH hc r).coercive a →
        ∃ o o', o ≠ o' ∧ o ∈ (cm H c hH hc r).needs (false, false) a ∧ o' ∈ (cm H c hH hc r).needs (false, false) a) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨o', -, -, h2⟩ := h 0
    simp [checkedT] at h2
  · obtain ⟨o, o', hne, h1, h2⟩ := h 0 trivial
    simp [checkedT] at h1 h2
    exact hne (h1.trans h2.symm)

theorem checked_checked :
    (∀ o, ∃ o', o' ≠ o ∧ (cm H c hH hc r).checks (true, true) o' o) ∧
      (∀ a, (cm H c hH hc r).coercive a →
        ∃ o o', o ≠ o' ∧ o ∈ (cm H c hH hc r).needs (true, true) a ∧ o' ∈ (cm H c hH hc r).needs (true, true) a) := by
  refine ⟨fun o => ?_, fun a _ => ⟨0, 1, (by decide : (0 : Fin 2) ≠ 1), ?_, ?_⟩⟩
  · fin_cases o
    · exact ⟨1, (by decide : (1 : Fin 2) ≠ 0), (by decide : (1 : Fin 2) ≠ 0),
        (by decide : checkedT (true, true) 0 = true)⟩
    · exact ⟨0, (by decide : (0 : Fin 2) ≠ 1), (by decide : (0 : Fin 2) ≠ 1),
        (by decide : checkedT (true, true) 1 = true)⟩
  · fin_cases a <;> simp [checkedT]
  · fin_cases a <;> simp [checkedT]

theorem prevented_pos_rem0 {x : Bool} {s : S} {b : B} (h : 0 < (rem0 H c hH hc r x).prevented s b) :
    b = 2 ∧ s = (true, false) := by
  unfold Remedy.prevented at h
  rcases s with ⟨_ | _, _ | _⟩ <;> fin_cases b <;> simp [rem0, holderT, badT] at h ⊢

theorem prevented_pos_rem1 {x : Bool} {s : S} {b : B} (h : 0 < (rem1 H c hH hc r x).prevented s b) :
    b = 3 ∧ s = (false, true) := by
  unfold Remedy.prevented at h
  rcases s with ⟨_ | _, _ | _⟩ <;> fin_cases b <;> simp [rem1, holderT, badT] at h ⊢

theorem cost_pos_rem0 {x : Bool} {s : S} {b : B} (h : 0 < (rem0 H c hH hc r x).cost s b) : b = payT r 0 := by
  by_contra hb
  simp [rem0, hb] at h

theorem cost_pos_rem1 {x : Bool} {s : S} {b : B} (h : 0 < (rem1 H c hH hc r x).cost s b) : b = payT r 1 := by
  by_contra hb
  simp [rem1, hb] at h

theorem prog_rem0 (hc2 : c ≤ 1 / 2) (x : Bool) : (rem0 H c hH hc false x).Progressive := by
  intro s b s' b' hg hd
  obtain ⟨rfl, rfl⟩ := prevented_pos_rem0 hg
  have hb' := cost_pos_rem0 hd
  simp only [payT] at hb'
  subst hb'
  rcases s' with ⟨_ | _, _ | _⟩ <;> cases x <;>
    simp [Remedy.prevented, rem0, sufferingT, shareT, payT, holderT, badT, harmed0, harmed1] <;>
    first | exact ⟨by linarith, by linarith⟩ | linarith

theorem prog_rem1 (hc2 : c ≤ 1 / 2) (x : Bool) : (rem1 H c hH hc false x).Progressive := by
  intro s b s' b' hg hd
  obtain ⟨rfl, rfl⟩ := prevented_pos_rem1 hg
  have hb' := cost_pos_rem1 hd
  simp only [payT] at hb'
  subst hb'
  rcases s' with ⟨_ | _, _ | _⟩ <;> cases x <;>
    simp [Remedy.prevented, rem1, sufferingT, shareT, payT, holderT, badT, harmed0, harmed1] <;>
    first | exact ⟨by linarith, by linarith⟩ | linarith

theorem premise (h : 4 * c < H) (hc2 : c ≤ 1 / 2) : CheckPremise (cm H c hH hc false) holderT where
  holder_actor _ := trivial
  office l _ o hn := by
    obtain ⟨l1, l2⟩ := l
    fin_cases o
    · cases l1
      · refine ⟨(true, l2), Set.mem_univ _, rem0 H c hH hc false l2, rfl, ⟨(by decide : (1 : Fin 2) ≠ 0), by simp [checkedT]⟩, ?_,
          prog_rem0 hc2 l2⟩
        show Remedy.burden _ < Remedy.gain _
        rw [gain_rem0, burden_rem0]; exact h
      · exact absurd ⟨1, (by decide : (1 : Fin 2) ≠ 0), (by decide : (1 : Fin 2) ≠ 0), by simp [checkedT]⟩ hn
    · cases l2
      · refine ⟨(l1, true), Set.mem_univ _, rem1 H c hH hc false l1, rfl, ⟨(by decide : (0 : Fin 2) ≠ 1), by simp [checkedT]⟩, ?_,
          prog_rem1 hc2 l1⟩
        show Remedy.burden _ < Remedy.gain _
        rw [gain_rem1, burden_rem1]; exact h
      · exact absurd ⟨0, (by decide : (0 : Fin 2) ≠ 1), (by decide : (0 : Fin 2) ≠ 1), by simp [checkedT]⟩ hn
  act l _ a _ hn := by
    obtain ⟨l1, l2⟩ := l
    fin_cases a
    · cases l1
      · refine ⟨(true, l2), Set.mem_univ _, rem0 H c hH hc false l2, by simp [rem0, checkedT],
          by simp [rem0, checkedT], ?_, prog_rem0 hc2 l2⟩
        show Remedy.burden _ < Remedy.gain _
        rw [gain_rem0, burden_rem0]; exact h
      · exact absurd ⟨0, 1, (by decide : (0 : Fin 2) ≠ 1), by simp [checkedT], by simp [checkedT]⟩ hn
    · cases l2
      · refine ⟨(l1, true), Set.mem_univ _, rem1 H c hH hc false l1, by simp [rem1, checkedT],
          by simp [rem1, checkedT], ?_, prog_rem1 hc2 l1⟩
        show Remedy.burden _ < Remedy.gain _
        rw [gain_rem1, burden_rem1]; exact h
      · exact absurd ⟨0, 1, (by decide : (0 : Fin 2) ≠ 1), by simp [checkedT], by simp [checkedT]⟩ hn

theorem checked_of_justified (h : 4 * c < H) (hc2 : c ≤ 1 / 2) :
    (cm H c hH hc false).Justified (true, true) ∧
      ∀ l, (cm H c hH hc false).Justified l → (cm H c hH hc false).Checked l :=
  ⟨checked_justified h, fun _ hl => justified_checked hl (premise h hc2)⟩

theorem holderT_injective : Function.Injective holderT := by
  unfold Function.Injective
  decide

theorem premiseH (h : 4 * c < H) (hc2 : c ≤ 1 / 2) : CheckPremiseH (cm H c hH hc false) holderT :=
  (premise h hc2).toH holderT_injective

theorem checkedH_of_justified (h : 4 * c < H) (hc2 : c ≤ 1 / 2) :
    (cm H c hH hc false).Justified (true, true) ∧
      ∀ l, (cm H c hH hc false).Justified l → (cm H c hH hc false).CheckedH holderT l :=
  ⟨checked_justified h, fun _ hl => justified_checkedH hl (premiseH h hc2)⟩

def ctrlT (H c : ℝ) (hH : 0 ≤ H) (hc : 0 ≤ c) (r : Bool) : Control (cm H c hH hc r) where
  owner h := h.elim id fun _ => 0
  owner_member _ := Set.mem_univ _

theorem ctrlT_same {b b' : B} (h : (ctrlT H c hH hc r).Same b b') : b = b' :=
  h.elim id id

theorem premiseC (h : 4 * c < H) (hc2 : c ≤ 1 / 2) :
    CheckPremiseC (cm H c hH hc false) holderT (ctrlT H c hH hc false) :=
  (premiseH h hc2).toC fun _ _ hs => ctrlT_same hs

theorem checkedC_of_justified (h : 4 * c < H) (hc2 : c ≤ 1 / 2) :
    (cm H c hH hc false).Justified (true, true) ∧
      ∀ l, (cm H c hH hc false).Justified l → (cm H c hH hc false).CheckedC holderT (ctrlT H c hH hc false) l :=
  ⟨checked_justified h, fun _ hl => justified_checkedC hl (premiseC h hc2)⟩

theorem welfare_unchecked_ge (hH : 0 ≤ H) (s : S) (b : B) :
    1 - H ≤ shareT b + 1 - sufferingT H c r (false, false) s b := by
  rcases s with ⟨_ | _, _ | _⟩ <;> fin_cases b <;>
    simp [sufferingT, shareT, harmed0, harmed1] <;> linarith

theorem regressive_worst (l : S) (hl : l ≠ (false, false)) :
    shareT (if l.1 then 2 else 3) + 1 - sufferingT H c true l (true, true) (if l.1 then 2 else 3) = 1 - H - c := by
  rcases l with ⟨_ | _, _ | _⟩
  · exact absurd rfl hl
  all_goals simp [sufferingT, shareT, payT, harmed0, harmed1]; ring

theorem regressive_unchecked_justified (hc0 : 0 < c) :
    (cm H c hH hc true).Justified (false, false) := by
  refine justified_of_best_for (Set.mem_univ _) (chooser_min (1 - H)) fun l' _ hne =>
    Filter.Eventually.of_forall fun T => ?_
  simp only [Contract.value, upto_eq, one_mul]
  apply Finset.sum_lt_sum (fun s _ => Finset.sum_le_sum fun b _ => by
    rw [min_eq_right (welfare_unchecked_ge hH s b)]; exact min_le_right _ _)
  refine ⟨(true, true), Finset.mem_univ _, ?_⟩
  apply Finset.sum_lt_sum (fun b _ => by
    rw [min_eq_right (welfare_unchecked_ge hH _ b)]; exact min_le_right _ _)
  refine ⟨if l'.1 then 2 else 3, Finset.mem_univ _, ?_⟩
  rw [min_eq_right (welfare_unchecked_ge hH _ _), regressive_worst l' hne, min_eq_left (by linarith)]
  linarith

theorem regressive_both_justified (h : 4 * c < H) (hc0 : 0 < c) :
    (cm H c hH hc true).Justified (true, true) ∧ (cm H c hH hc true).Justified (false, false) :=
  ⟨checked_justified h, regressive_unchecked_justified hc0⟩

theorem suffering_checked_le (hH : 0 ≤ H) (l s : S) (b : B) (hb : b ≠ 4) :
    sufferingT H c false (true, true) s b ≤ sufferingT H c false l s b := by
  rcases l with ⟨_ | _, _ | _⟩ <;> rcases s with ⟨_ | _, _ | _⟩ <;> fin_cases b <;>
    simp [sufferingT, payT, harmed0, harmed1, hH] at hb ⊢

theorem taxpayer_ge (hc2 : c ≤ 1 / 2) (l s : S) :
    1 ≤ shareT 4 + 1 - sufferingT H c false l s 4 := by
  rcases l with ⟨_ | _, _ | _⟩ <;> rcases s with ⟨_ | _, _ | _⟩ <;>
    simp [sufferingT, shareT, payT, harmed0, harmed1] <;> linarith

theorem min1_le (hH : 0 ≤ H) (hc2 : c ≤ 1 / 2) (l s : S) (b : B) :
    min (shareT b + 1 - sufferingT H c false l s b) 1 ≤
      min (shareT b + 1 - sufferingT H c false (true, true) s b) 1 := by
  by_cases hb : b = 4
  · subst hb
    rw [min_eq_right (taxpayer_ge hc2 l s), min_eq_right (taxpayer_ge hc2 _ s)]
  · exact min_le_min (by linarith [suffering_checked_le (c := c) hH l s b hb]) le_rfl

theorem spared (l : S) (hl : l ≠ (true, true)) :
    shareT (if l.1 then 3 else 2) + 1 -
        sufferingT H c false l (if l.1 then (false, true) else (true, false)) (if l.1 then 3 else 2) = 1 - H ∧
      shareT (if l.1 then 3 else 2) + 1 -
        sufferingT H c false (true, true) (if l.1 then (false, true) else (true, false)) (if l.1 then 3 else 2) = 1 := by
  rcases l with ⟨_ | _, _ | _⟩
  · simp [sufferingT, shareT, payT, harmed0, harmed1]
  · simp [sufferingT, shareT, payT, harmed0, harmed1]
  · simp [sufferingT, shareT, payT, harmed0, harmed1]
  · exact absurd rfl hl

theorem checked_justified_risk_averse (hH0 : 0 < H) (hc2 : c ≤ 1 / 2) :
    (cm H c hH hc false).Justified (true, true) := by
  refine justified_of_best_for (Set.mem_univ _) (chooser_min 1) fun l' _ hne =>
    Filter.Eventually.of_forall fun T => ?_
  simp only [Contract.value, upto_eq, one_mul]
  apply Finset.sum_lt_sum (fun s _ => Finset.sum_le_sum fun b _ => min1_le hH hc2 l' s b)

  refine ⟨if l'.1 then (false, true) else (true, false), Finset.mem_univ _, ?_⟩
  apply Finset.sum_lt_sum (fun b _ => min1_le hH hc2 l' _ b)
  refine ⟨if l'.1 then 3 else 2, Finset.mem_univ _, ?_⟩
  obtain ⟨e1, e2⟩ := spared (H := H) (c := c) l' hne
  rw [e1, e2, min_eq_left (by linarith), min_self]
  linarith

theorem progressive_both_justified (hH0 : 0 < H) (h : H < 4 * c) (hc2 : c ≤ 1 / 2) :
    (cm H c hH hc false).Justified (true, true) ∧ (cm H c hH hc false).Justified (false, false) :=
  ⟨checked_justified_risk_averse hH0 hc2, unchecked_justified h⟩

theorem not_progressive_regressive (hc0 : 0 < c) (hH0 : 0 < H) (x : Bool) :
    ¬ (rem0 H c hH hc true x).Progressive := by
  intro hp
  have hg : 0 < (rem0 H c hH hc true x).prevented (true, false) 2 := by
    simp [Remedy.prevented, rem0, holderT, badT]; exact hH0
  have hd : 0 < (rem0 H c hH hc true x).cost (true, true) 2 := by
    simp [rem0, payT]; exact hc0
  have := (hp _ _ _ _ hg hd).1
  revert this
  cases x <;> simp [sufferingT, shareT, payT, harmed0, harmed1] <;> linarith

end TwoOffices

open Classical in

theorem mass_mono {E F : C.State → Prop} (h : ∀ s, E s → F s) : Checks.mass C E ≤ Checks.mass C F := by
  unfold Checks.mass
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun s hs => Finset.mem_filter.2
    ⟨(Finset.mem_filter.1 hs).1, h s (Finset.mem_filter.1 hs).2⟩) fun s _ _ => (C.prob_pos s).le

open Classical in

structure Chamber (C : Contract W) (holder : C.Office → W.Being) (l l' : C.Law) extends
    Checks.Remedy C holder l l' where

  lost : W.Being → ℝ

  delay : W.Being → ℝ
  lost_nonneg : ∀ b, 0 ≤ lost b
  delay_nonneg : ∀ b, 0 ≤ delay b
  lost_out : ∀ b, b ∉ affected → lost b = 0
  delay_out : ∀ b, b ∉ affected → delay b = 0

  cost_eq : ∀ s b, cost s b =
    (if C.bad s (holder checking) ∧ ¬ C.bad s (holder acting) then lost b else 0) + delay b

namespace Chamber

variable {holder : C.Office → W.Being} {l l' : C.Law} (R : Chamber C holder l l')

def obstructs (s : C.State) : Prop := C.bad s (holder R.checking) ∧ ¬ C.bad s (holder R.acting)

noncomputable def lostMass : ℝ := ∑ b ∈ R.affected, C.chance b * R.lost b

noncomputable def delayMass : ℝ := ∑ b ∈ R.affected, C.chance b * R.delay b

theorem delayMass_nonneg : 0 ≤ R.delayMass :=
  Finset.sum_nonneg fun b _ => mul_nonneg (C.chance_pos b).le (R.delay_nonneg b)

theorem harmMass_nonneg : 0 ≤ R.harmMass :=
  Finset.sum_nonneg fun b _ => mul_nonneg (C.chance_pos b).le (R.harm_nonneg b)

open Classical in

theorem burden_eq : R.burden = Checks.mass C R.obstructs * R.lostMass + Checks.total C * R.delayMass := by
  unfold Checks.Remedy.burden Checks.mass Checks.total lostMass delayMass
  rw [Finset.sum_filter, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hc : ∀ b, C.prob s * C.chance b * R.cost s b = (if R.obstructs s then C.prob s else 0) *
      (C.chance b * R.lost b) + C.prob s * (C.chance b * R.delay b) := by
    intro b
    rw [R.cost_eq]
    by_cases h : R.obstructs s
    · have h' : C.bad s (holder R.checking) ∧ ¬ C.bad s (holder R.acting) := h
      rw [ite_eq_left h, ite_eq_left h']
      ring
    · have h' : ¬ (C.bad s (holder R.checking) ∧ ¬ C.bad s (holder R.acting)) := h
      rw [ite_eq_right h, ite_eq_right h']
      ring
  rw [Finset.sum_congr rfl fun b _ => hc b, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

theorem mass_obstructs : Checks.mass C R.obstructs = Checks.mass C (C.bad · (holder R.checking)) -
    Checks.mass C (fun s => C.bad s (holder R.acting) ∧ C.bad s (holder R.checking)) := by
  classical
  unfold Checks.mass obstructs
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h1 : C.bad s (holder R.checking)
  · by_cases h2 : C.bad s (holder R.acting)
    · rw [ite_eq_right (fun h => h.2 h2), ite_eq_left h1, ite_eq_left ⟨h2, h1⟩, sub_self]
    · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left h1, ite_eq_right (fun h => h2 h.1), sub_zero]
  · rw [ite_eq_right (fun h => h1 h.1), ite_eq_right h1, ite_eq_right (fun h => h1 h.2), sub_zero]

theorem mass_obstructs_eq (hE : C.EqualBadChance) (ha : W.actor (holder R.acting)) (hc : W.actor (holder R.checking)) :
    Checks.mass C R.obstructs = Checks.mass C R.stops := by
  rw [R.mass_obstructs, Checks.Remedy.mass_stops]
  have e1 : Checks.mass C (C.bad · (holder R.checking)) = Checks.mass C (C.bad · (holder R.acting)) := by
    unfold Checks.mass
    exact hE _ _ hc ha
  rw [e1]

theorem value_id_sub (hE : C.EqualBadChance) (ha : W.actor (holder R.acting)) (hc : W.actor (holder R.checking)) {T : ℕ}
    (hT : R.affected ⊆ W.upto T) :
    C.value T id l' - C.value T id l =
      Checks.mass C R.stops * (R.harmMass - R.lostMass) - Checks.total C * R.delayMass := by
  rw [R.toRemedy.value_id_sub hT, Checks.Remedy.gain_eq, R.burden_eq, R.mass_obstructs_eq hE ha hc]
  ring

theorem gain_sub_burden (hE : C.EqualBadChance) (ha : W.actor (holder R.acting)) (hc : W.actor (holder R.checking)) :
    R.gain - R.burden = Checks.total C * ((Checks.badChance C (holder R.acting) -
      Checks.jointBad C (holder R.acting) (holder R.checking)) * (R.harmMass - R.lostMass) - R.delayMass) := by
  have hZ := (Checks.total_pos (C := C) ha).ne'
  rw [Checks.Remedy.gain_eq, R.burden_eq, R.mass_obstructs_eq hE ha hc, Checks.Remedy.mass_stops]
  unfold Checks.badChance Checks.jointBad
  field_simp
  ring

theorem worth_iff (hE : C.EqualBadChance) (ha : W.actor (holder R.acting)) (hc : W.actor (holder R.checking)) :
    R.Worth ↔ R.delayMass < (Checks.badChance C (holder R.acting) -
      Checks.jointBad C (holder R.acting) (holder R.checking)) * (R.harmMass - R.lostMass) := by
  have hZ := Checks.total_pos (C := C) ha
  unfold Checks.Remedy.Worth
  rw [← sub_pos, R.gain_sub_burden hE ha hc, mul_pos_iff_of_pos_left hZ, sub_pos]

theorem worth_iff_indep (hE : C.EqualBadChance) (ha : W.actor (holder R.acting)) (hc : W.actor (holder R.checking))
    (hind : Checks.Independent C (holder R.acting) (holder R.checking)) :
    R.Worth ↔ R.delayMass < Checks.badChance C (holder R.acting) *
      (1 - Checks.badChance C (holder R.acting)) * (R.harmMass - R.lostMass) := by
  rw [R.worth_iff hE ha hc, hind, Checks.badChance_eq hE hc ha]
  constructor <;> intro h <;> nlinarith

theorem not_worth_of_le (hE : C.EqualBadChance) (ha : W.actor (holder R.acting)) (hc : W.actor (holder R.checking))
    (hle : R.harmMass ≤ R.lostMass) : ¬ R.Worth := by
  rw [R.worth_iff hE ha hc]
  have h1 := Checks.jointBad_le (C := C) (holder R.acting) (holder R.checking)
  have h2 := R.delayMass_nonneg
  intro h
  nlinarith

theorem not_superior_of_lt (hE : C.EqualBadChance) (ha : W.actor (holder R.acting)) (hc : W.actor (holder R.checking))
    (hlt : (Checks.badChance C (holder R.acting) - Checks.jointBad C (holder R.acting) (holder R.checking)) *
      (R.harmMass - R.lostMass) < R.delayMass) : ¬ C.Superior l' l := by
  refine R.toRemedy.not_superior_of_lt ?_
  have hZ := Checks.total_pos (C := C) ha
  have h := R.gain_sub_burden hE ha hc
  have : Checks.total C * ((Checks.badChance C (holder R.acting) -
      Checks.jointBad C (holder R.acting) (holder R.checking)) * (R.harmMass - R.lostMass) - R.delayMass) < 0 :=
    mul_neg_of_pos_of_neg hZ (by linarith)
  linarith

theorem equal_stakes_not_superior (hE : C.EqualBadChance) (ha : W.actor (holder R.acting)) (hc : W.actor (holder R.checking))
    (hHL : R.harmMass = R.lostMass) (hD : 0 < R.delayMass) : ¬ C.Superior l' l ∧
      ∀ᶠ T in Filter.atTop, C.value T id l' < C.value T id l := by
  refine ⟨R.not_superior_of_lt hE ha hc (by rw [hHL, sub_self, mul_zero]; exact hD), ?_⟩
  filter_upwards [R.eventually_affected] with T hT
  have h := R.value_id_sub hE ha hc hT
  rw [hHL, sub_self, mul_zero, zero_sub] at h
  have hZ := Checks.total_pos (C := C) ha
  nlinarith

theorem superior (hp : R.Progressive) (hw : R.Worth) : C.Superior l' l :=
  R.toRemedy.superior hp hw

theorem not_justified (hl' : l' ∈ C.feasible) (hp : R.Progressive) (hw : R.Worth) : ¬ C.Justified l :=
  fun hj => hj.2 l' hl' (R.superior hp hw)

theorem alike_prefers_without (halike : ∀ s, C.bad s (holder R.checking) ↔ C.bad s (holder R.acting)) :
    C.Prefers l l' :=
  Contract.prefers_of_le fun s b => by
    have hp : R.prevented s b = 0 := by
      unfold Checks.Remedy.prevented
      rw [ite_eq_right]
      rintro ⟨h1, h2⟩
      exact h2 ((halike s).2 h1)
    rw [R.welfare_eq', hp]
    linarith [R.cost_nonneg s b]

theorem alike_not_superior (halike : ∀ s, C.bad s (holder R.checking) ↔ C.bad s (holder R.acting)) :
    ¬ C.Superior l' l :=
  Contract.not_superior_of_le fun s b => by
    have hp : R.prevented s b = 0 := by
      unfold Checks.Remedy.prevented
      rw [ite_eq_right]
      rintro ⟨h1, h2⟩
      exact h2 ((halike s).2 h1)
    rw [R.welfare_eq', hp]
    linarith [R.cost_nonneg s b]

end Chamber

end Lex.Checks

namespace Lex.Checks

open Finset
open Contract (prefers_of_le not_superior_of_le not_justified_of_better)
variable {W : World} {C : Contract W} {holder : C.Office → W.Being} {l l' : C.Law}

theorem within_prevented_zero (R : Remedy C holder l l')
    (h : Contract.BadTogether C (holder R.acting) (holder R.checking)) (s : C.State) (b : W.Being) :
    R.prevented s b = 0 := by
  unfold Remedy.prevented
  rw [ite_eq_right]
  rintro ⟨h1, h2⟩
  exact h2 (h s h1)

theorem within_gain_zero (R : Remedy C holder l l')
    (h : Contract.BadTogether C (holder R.acting) (holder R.checking)) : R.gain = 0 := by
  unfold Remedy.gain
  exact Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun b _ => by
    rw [within_prevented_zero R h s b, mul_zero]

theorem within_welfare_le (R : Remedy C holder l l')
    (h : Contract.BadTogether C (holder R.acting) (holder R.checking)) (s : C.State) (b : W.Being) :
    C.welfare l' s b ≤ C.welfare l s b := by
  rw [R.welfare_eq', within_prevented_zero R h s b]
  linarith [R.cost_nonneg s b]

theorem within_prefers_none (R : Remedy C holder l l')
    (h : Contract.BadTogether C (holder R.acting) (holder R.checking)) : C.Prefers l l' :=
  prefers_of_le (within_welfare_le R h)

theorem within_not_superior (R : Remedy C holder l l')
    (h : Contract.BadTogether C (holder R.acting) (holder R.checking)) : ¬ C.Superior l' l :=
  not_superior_of_le (within_welfare_le R h)

theorem within_rejected (R : Remedy C holder l l')
    (h : Contract.BadTogether C (holder R.acting) (holder R.checking)) (hl : l ∈ C.feasible)
    (hc : ∃ s b, 0 < R.cost s b) : ¬ C.Justified l' := by
  obtain ⟨s, b, hsb⟩ := hc
  refine not_justified_of_better hl (within_welfare_le R h) ⟨s, b, ?_⟩
  rw [R.welfare_eq', within_prevented_zero R h s b]
  linarith

end Lex.Checks
