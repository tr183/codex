/-
Lex.Checks: checks and balances, clauses (a) and (b) of P3, derived from the veil.

**What is derived.** Clauses (a) "every office can be stopped by another office" and (b) "every coercive act needs two
different offices to concur" of `Contract.Checked` (`checked_of_justified`), and with the core's
`Justified.not_too_concentrated` the whole of P3: `justified_checked : C.Justified l → CheckPremise C holder →
C.Checked l`. Every chooser (every increasing concave φ).

**P3 with different holders.** This form of P3, `Contract.CheckedH C holder l`, asks that each check come from
an office with a different holder (a check by the same actor prevents nothing, `Remedy.same_holder_not_superior`).
It is derived under `CheckPremiseH` (the premise read with "no check by a different holder"):
`justified_checkedH : C.Justified l → CheckPremiseH C holder → C.CheckedH holder l`, every chooser. With distinct
holders the two premises agree (`CheckPremise.toH`); consistent in the model (`TwoOffices.premiseH`,
`TwoOffices.checkedH_of_justified`).

**P3 with common control.** This form of P3, `Contract.CheckedC C holder K l`, asks that each check, and each
concurrence, come from a holder under different control (holders under common control count as one), and that no
domain's power be too concentrated counted by holder or by controller. It is derived under `CheckPremiseC` (the premise
read with "no check by a holder under different control"): `justified_checkedC : C.Justified l → CheckPremiseC C
holder K → C.CheckedC holder K l`, every chooser (the deconcentration clauses from the core's
`Justified.not_too_concentratedC`). Where no two different holders are under common control, the different-holder
premise gives it (`CheckPremiseH.toC`); consistent in the model (`TwoOffices.premiseC`,
`TwoOffices.checkedC_of_justified`).

**The premise (`CheckPremise`), built from G and I.** Offices are held by actors (`holder`), so by G any holder may be
bad, with the same chance `p` for every actor, and nobody can tell which ex ante. A bad holder acting unchecked does
harm `harm b` to the beings `b` it acts on. A check (`Remedy`: the law with one more check, all else equal) costs
`cost s b` (delay, expense, a bad checker's vetoes) and stops the bad act unless the checking office's holder is also
bad. Behind the veil one may be any of the beings acted on, so the harm counts as `H̄ = ∑ chance b * harm b`. The
premise: wherever a feasible law leaves an office unchecked (or a coercive act without concurrence), such a check is
feasible, it is **worth its cost** (`Remedy.Worth`), and its cost is **progressive** (`Remedy.Progressive`: those who
pay for it stay at least as well off as those it spares).

**The exact condition.**
- The utilitarian gain of a check is exactly the expected harm it prevents less its expected cost
  (`Remedy.value_id_sub`), and the harm prevented is `(p - q) * H̄`, where `q` is the chance that both holders are
  bad (`Remedy.gain_eq`, `Remedy.worth_iff`). With independently chosen holders `q = p²`, so the check is worth it
  exactly when `p (1 - p) H̄ > c̄` (`Remedy.worth_iff_indep`; in the model, `TwoOffices.worth_rem0_iff`).
- Correlation: the gain `(p - q) H̄` falls as `q` rises from `p²` toward `p` (`jointBad_le`), and rises toward `p H̄`
  as `q` falls toward 0. A check by the same actor (`q = p`) prevents nothing: every chooser weakly prefers to go
  without it, and it is never superior (`Remedy.same_holder_prefers_unchecked`, `Remedy.same_holder_not_superior`).
- **Every chooser.** With progressive cost, every concave chooser weakly prefers the check exactly when the
  utilitarian does (`Remedy.prefers_iff`), and the check is superior when it is worth its cost (`Remedy.superior`).
  Risk aversion then only strengthens the case: in the model, a maximin-type chooser keeps the checked law justified
  past the utilitarian threshold (`TwoOffices.checked_justified_risk_averse`).
- **But not always.** If a failed check's cost falls on the very beings it failed to protect, the failure is a new
  worst case (harm plus cost), and the maximin-type chooser `min (·) (1 - H)` strictly prefers no check, however large
  `H` and small `c > 0`: in the model the unchecked law is then justified (`TwoOffices.regressive_unchecked_justified`).
  For such checks the derivation holds for utilitarian choosers only (`util_checked`, with the local notion
  `UtilJustified`).

**Each premise is needed and consistent** (`TwoOffices`: two offices, one held by a human and one by an AI, in a world
where every axiom of `Lex.Axioms` holds). With the premise, the checked law is justified and every justified law is
checked (`TwoOffices.premise`, `TwoOffices.checked_of_justified`). With checks that cost more than they prevent
(including bad holders that do no harm, `H = 0`), the unchecked law is justified (`TwoOffices.unchecked_justified`).
With regressive cost, likewise, even when the checks are worth it (`TwoOffices.regressive_unchecked_justified`;
`TwoOffices.not_progressive_regressive` shows the premise fails there). "No bad actors" cannot be modelled: the core's
G1 and G2 already make every actor possibly bad.

**What is not derivable.** (a) and (b) for every office and every coercive act, whatever the harm it could do. Where a
check costs more than it prevents, the veil no longer requires it (the unchecked law is justified). Where its cost is
regressive, or where it is too dear for the utilitarian but not for the risk-averse, the veil is silent: the checked
and the unchecked law are both justified (`TwoOffices.regressive_both_justified`,
`TwoOffices.progressive_both_justified`).

**Suggested priority rule: below the veil, as a tie-break.** Among justified laws, prefer the one that checks every
office and requires concurrence for coercive acts. It never overrides the veil, and it settles the cases the veil
leaves open in the model (risk-averse choosers prefer the checked law there).
-/
import Lex.Axioms

open Finset

namespace Lex.Checks

open Contract (superior_irrefl gain_loss)

/-! ## 1. Concave choosers welcome a transfer toward the worse-off

A concave chooser's slopes (`Contract.gain_loss`, in the core) give the Pigou–Dalton transfer below. -/

/-- **Transfers toward the worse-off (Pigou–Dalton).** Positions `i` with weights `α i ≥ 0` start at `x i`, gain
`g i ≥ 0` and lose `d i ≥ 0`. If the weighted gains are at least the weighted losses, and every gainer stays no better
off than every loser (before the gain, no higher than the loser after the loss; after the gain, no higher than the
loser before it), then **every** increasing concave chooser weakly prefers the change. -/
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

/-! ## 2. The harm model: a check that could be added to a law -/

variable {W : World} {C : Contract W}

open Classical in
/-- **A check that could be added to the law `l`**, giving the law `l'` (premises G and I made concrete). The office
`acting` is held by the actor `holder acting`; if that actor is bad and acts unchecked, it does the harm `harm b` to
each being `b` it acts on. Under `l'` the office `checking` (another office) can stop the act, and does so exactly
when its own holder is good. The check costs `cost s b` (delay, expense, and whatever a bad checker's vetoes cost),
which may depend on the state. All else is equal: `welfare_eq` says that `l'` differs from `l` only by the harm the
check prevents and by its cost. Both are confined to a finite set of beings, `affected`. -/
structure Remedy (C : Contract W) (holder : C.Office → W.Being) (l l' : C.Law) where
  /-- The office whose acts the check reviews. -/
  acting : C.Office
  /-- The office that can stop them. -/
  checking : C.Office
  distinct : checking ≠ acting
  /-- The beings the check affects: those the acting office acts on, and those who bear the check's cost. -/
  affected : Finset W.Being
  /-- The harm a bad holder of the acting office, unchecked, does to each being. -/
  harm : W.Being → ℝ
  /-- What the check costs each being in each state. -/
  cost : C.State → W.Being → ℝ
  harm_nonneg : ∀ b, 0 ≤ harm b
  cost_nonneg : ∀ s b, 0 ≤ cost s b
  harm_out : ∀ b, b ∉ affected → harm b = 0
  cost_out : ∀ s b, b ∉ affected → cost s b = 0
  /-- All else equal: the check adds the harm it prevents and subtracts its cost. -/
  welfare_eq : ∀ s b, C.welfare l' s b =
    C.welfare l s b + (if C.bad s (holder acting) ∧ ¬ C.bad s (holder checking) then harm b else 0) - cost s b

namespace Remedy

variable {holder : C.Office → W.Being} {l l' : C.Law} (R : Remedy C holder l l')

/-- The check stops the act in state `s`: the acting office's holder is bad and the checking office's is good. -/
def stops (s : C.State) : Prop := C.bad s (holder R.acting) ∧ ¬ C.bad s (holder R.checking)

open Classical in
/-- The harm the check prevents for the being `b` in the state `s`. -/
noncomputable def prevented (s : C.State) (b : W.Being) : ℝ :=
  if C.bad s (holder R.acting) ∧ ¬ C.bad s (holder R.checking) then R.harm b else 0

/-- What the check changes: it adds the harm it prevents and subtracts its cost. -/
theorem welfare_eq' (s : C.State) (b : W.Being) :
    C.welfare l' s b = C.welfare l s b + R.prevented s b - R.cost s b :=
  R.welfare_eq s b

/-- The harm prevented is never negative. -/
theorem prevented_nonneg (s : C.State) (b : W.Being) : 0 ≤ R.prevented s b := by
  unfold prevented; split_ifs
  · exact R.harm_nonneg b
  · exact le_rfl

/-- The check prevents nothing for a being it does not affect. -/
theorem prevented_out (s : C.State) {b : W.Being} (hb : b ∉ R.affected) : R.prevented s b = 0 := by
  unfold prevented; split_ifs
  · exact R.harm_out b hb
  · rfl

/-- The expected harm the check prevents, behind the veil (unnormalized): over the states and the beings one may
be, weighted by their chances. -/
noncomputable def gain : ℝ :=
  ∑ s ∈ C.states, ∑ b ∈ R.affected, C.prob s * C.chance b * R.prevented s b

/-- The check's expected cost, behind the veil (unnormalized). -/
noncomputable def burden : ℝ :=
  ∑ s ∈ C.states, ∑ b ∈ R.affected, C.prob s * C.chance b * R.cost s b

/-- The harm a bad holder of the acting office would do, weighted by the chance of being each being it acts on
("behind the veil you may be the one acted on"). -/
noncomputable def harmMass : ℝ := ∑ b ∈ R.affected, C.chance b * R.harm b

/-- **The check is worth its cost**: the expected harm it prevents exceeds its expected cost. -/
def Worth : Prop := R.burden < R.gain

/-- **The check's cost is progressive.** Whoever it spares stays no better off than whoever pays for it: before
being spared, no better off than any payer after paying; once spared, no better off than any payer before paying.
It fails, for instance, when a failed check's cost falls on the very beings it failed to protect. -/
def Progressive : Prop :=
  ∀ s b s' b', 0 < R.prevented s b → 0 < R.cost s' b' →
    C.welfare l s b ≤ C.welfare l' s' b' ∧
      C.welfare l s b + R.prevented s b ≤ C.welfare l s' b' + R.prevented s' b'

/-- Over every long enough horizon the veil reaches every being the check affects. -/
theorem eventually_affected : ∀ᶠ T in Filter.atTop, R.affected ⊆ W.upto T :=
  Filter.eventually_atTop.2 ⟨R.affected.sup W.gen, fun _ hT _ hb =>
    W.mem_upto.2 ((Finset.le_sup hb).trans hT)⟩

/-- Over a horizon that reaches every affected being, the expected harm prevented may be summed over the whole veil. -/
theorem gain_upto {T : ℕ} (hT : R.affected ⊆ W.upto T) :
    R.gain = ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * R.prevented s b :=
  Finset.sum_congr rfl fun s _ => Finset.sum_subset hT fun b _ hb => by rw [R.prevented_out s hb, mul_zero]

/-- Over a horizon that reaches every affected being, the expected cost may be summed over the whole veil. -/
theorem burden_upto {T : ℕ} (hT : R.affected ⊆ W.upto T) :
    R.burden = ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * R.cost s b :=
  Finset.sum_congr rfl fun s _ => Finset.sum_subset hT fun b _ hb => by rw [R.cost_out s b hb, mul_zero]

/-- **The utilitarian value of a check** (for `φ = id`) is exactly the expected harm it prevents less its expected
cost, over every horizon that reaches the beings it affects. -/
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

/-- **Every chooser weakly prefers a progressive check worth its cost.** If the check's cost is progressive and does
not exceed the expected harm it prevents, every increasing concave chooser behind the veil weakly prefers the law with
the check, over every long enough horizon. -/
theorem prefers (hp : R.Progressive) (hw : R.burden ≤ R.gain) : C.Prefers l' l := by
  filter_upwards [R.eventually_affected] with T hT φ hφ
  have key := transfer (C.states ×ˢ W.upto T) hφ (fun i => C.prob i.1 * C.chance i.2)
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

/-- **The exact condition for every chooser.** For a check with progressive cost, every increasing concave chooser
weakly prefers the law with the check if and only if the expected harm it prevents is at least its expected cost:
the condition is the utilitarian one, and no concave chooser asks for more. -/
theorem prefers_iff (hp : R.Progressive) : C.Prefers l' l ↔ R.burden ≤ R.gain := by
  refine ⟨fun h => ?_, R.prefers hp⟩
  obtain ⟨T, hT, hv⟩ := (R.eventually_affected.and (h.apply id chooser_id)).exists
  have := R.value_id_sub hT
  linarith

/-- **A progressive check worth its cost is superior** under the veil: every chooser weakly prefers it and the
utilitarian chooser strictly. -/
theorem superior (hp : R.Progressive) (hw : R.Worth) : C.Superior l' l := by
  refine ⟨R.prefers hp hw.le, id, chooser_id, ?_⟩
  filter_upwards [R.eventually_affected] with T hT
  have := R.value_id_sub hT
  unfold Worth at hw
  linarith

/-- **The utilitarian chooser strictly prefers a check worth its cost**, whatever its incidence. -/
theorem util_better (hw : R.Worth) : ∀ᶠ T in Filter.atTop, C.value T id l < C.value T id l' := by
  filter_upwards [R.eventually_affected] with T hT
  have := R.value_id_sub hT
  unfold Worth at hw
  linarith

/-- **A check that costs more than it prevents is rejected by the utilitarian chooser**, so it is not superior. -/
theorem not_superior_of_lt (hw : R.gain < R.burden) : ¬ C.Superior l' l := by
  rintro ⟨hp, -⟩
  obtain ⟨T, hT, hv⟩ := (R.eventually_affected.and (hp.apply id chooser_id)).exists
  have := R.value_id_sub hT
  linarith

/-- Whatever its incidence, a check superior under the veil prevents at least as much harm as it costs. -/
theorem burden_le_of_superior (hs : C.Superior l' l) : R.burden ≤ R.gain := by
  obtain ⟨T, hT, hv⟩ := (R.eventually_affected.and (hs.1.apply id chooser_id)).exists
  have := R.value_id_sub hT
  linarith

end Remedy


/-! ## Moved here from `Lex.Policing`: a check whose holder is bad
whenever the acting holder is prevents nothing (common control, `CheckedC`) -/

/-- **A dependent judge prevents nothing.** If the judge is bad in every state in which the officer is (the same
being; a copy of the officer's lineage; a holder under the officer's control or the police's command), the warrant
never stops an abusive search. -/
theorem prevented_zero_of_together {holder : C.Office → W.Being} {lP lW : C.Law} (R : Remedy C holder lP lW)
    (h : ∀ s, C.bad s (holder R.acting) → C.bad s (holder R.checking)) (s : C.State) (b : W.Being) :
    R.prevented s b = 0 := by
  unfold Remedy.prevented
  split_ifs with hh
  · exact absurd (h s hh.1) hh.2
  · rfl

/-- **A warrant from a dependent judge is never superior** to the unchecked search (every chooser weakly prefers to
go without it: it only costs). So the judge must be under different control from the police: an independent office,
not a holder the police or the executive that commands it can instruct. -/
theorem dependent_warrant_not_superior {holder : C.Office → W.Being} {lP lW : C.Law}
    (R : Remedy C holder lP lW) (h : ∀ s, C.bad s (holder R.acting) → C.bad s (holder R.checking)) :
    ¬ C.Superior lW lP :=
  Contract.not_superior_of_le fun s b => by
    rw [R.welfare_eq', prevented_zero_of_together R h s b]
    linarith [R.cost_nonneg s b]

/-! ## 3. The chances: premise G, and correlation between holders -/

open Classical in
/-- The weight of the states in which `E` holds (a chance, before normalizing). -/
noncomputable def mass (C : Contract W) (E : C.State → Prop) : ℝ := ∑ s ∈ C.states.filter E, C.prob s

/-- The total weight of the states. -/
noncomputable def total (C : Contract W) : ℝ := ∑ s ∈ C.states, C.prob s

/-- The chance that the being `b` is bad. -/
noncomputable def badChance (C : Contract W) (b : W.Being) : ℝ := mass C (C.bad · b) / total C

/-- The chance that the beings `b` and `b'` are both bad. -/
noncomputable def jointBad (C : Contract W) (b b' : W.Being) : ℝ :=
  mass C (fun s => C.bad s b ∧ C.bad s b') / total C

/-- Whether `b` and `b'` turn out bad independently of each other (offices filled by separate channels). -/
def Independent (C : Contract W) (b b' : W.Being) : Prop :=
  jointBad C b b' = badChance C b * badChance C b'

/-- **G2: one chance `p` for every actor.** -/
theorem badChance_eq {b b' : W.Being} (hb : W.actor b) (hb' : W.actor b') : badChance C b = badChance C b' := by
  unfold badChance mass
  rw [C.bad_chance_eq b b' hb hb']

/-- Where there is an actor, the states have positive total weight. -/
theorem total_pos {b : W.Being} (hb : W.actor b) : 0 < total C := by
  obtain ⟨s, -⟩ := (C.bad_possible b hb).1
  exact Finset.sum_pos (fun s _ => C.prob_pos s) ⟨s, C.mem_states s⟩

/-- The weight of an event is never negative. -/
theorem mass_nonneg (E : C.State → Prop) : 0 ≤ mass C E :=
  Finset.sum_nonneg fun s _ => (C.prob_pos s).le

/-- Two holders are both bad no more often than one of them is: `q ≤ p`. -/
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

/-- The chance that two beings are both bad is never negative. -/
theorem jointBad_nonneg (b b' : W.Being) : 0 ≤ jointBad C b b' :=
  div_nonneg (mass_nonneg _) (Finset.sum_nonneg fun s _ => (C.prob_pos s).le)

namespace Remedy

variable {holder : C.Office → W.Being} {l l' : C.Law} (R : Remedy C holder l l')

/-- **The harm prevented**: the chance that the check stops the act, times the harm weighted by the chance of being
each being acted on. -/
theorem gain_eq : R.gain = mass C R.stops * R.harmMass := by
  unfold gain mass harmMass
  rw [Finset.sum_filter, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : R.stops s
  · have hs' : C.bad s (holder R.acting) ∧ ¬ C.bad s (holder R.checking) := hs
    rw [ite_eq_left hs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    unfold prevented
    rw [ite_eq_left hs']
    ring
  · have hs' : ¬ (C.bad s (holder R.acting) ∧ ¬ C.bad s (holder R.checking)) := hs
    rw [ite_eq_right hs, zero_mul]
    refine Finset.sum_eq_zero fun b _ => ?_
    unfold prevented
    rw [ite_eq_right hs', mul_zero]

/-- The check stops the act when the acting holder is bad, except when the checking holder is bad too: `p - q`. -/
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

/-- **The exact condition, with correlation.** A check is worth its cost exactly when its expected cost (per unit of
chance) is below `(p - q) * H̄`: `p` the chance that the acting holder is bad, `q` the chance that both holders are
bad, `H̄` the harm weighted by the chance of being each being acted on. The more the holders' badness is correlated
(`q` up toward `p`), the less a check is worth. -/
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

/-- **The exact condition for independent holders: `p (1 - p) H̄ > c̄`.** If the two holders are actors (so by G each
is bad with the same chance `p`) whose badness is independent, and the check's cost does not depend on the state
(`c̄` its cost weighted by the chance of being each payer), the check is worth its cost exactly when
`c̄ < p (1 - p) H̄`. -/
theorem worth_iff_indep (ha : W.actor (holder R.acting)) (hc : W.actor (holder R.checking))
    (hind : Independent C (holder R.acting) (holder R.checking)) (κ : W.Being → ℝ)
    (hκ : ∀ s b, R.cost s b = κ b) :
    R.Worth ↔ ∑ b ∈ R.affected, C.chance b * κ b <
      badChance C (holder R.acting) * (1 - badChance C (holder R.acting)) * R.harmMass := by
  have hZ := total_pos (C := C) ha
  rw [R.worth_iff hZ, hind, badChance_eq hc ha]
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

/-- **A check by the same actor prevents nothing.** If one actor holds both offices (`q = p`, perfect correlation),
the check never stops a bad act. -/
theorem prevented_eq_zero_of_same (h : holder R.checking = holder R.acting) (s : C.State) (b : W.Being) :
    R.prevented s b = 0 := by
  unfold prevented
  rw [ite_eq_right]
  rintro ⟨h1, h2⟩
  rw [h] at h2
  exact h2 h1

/-- **Every chooser weakly prefers no check to a check by the same actor**: it only costs. -/
theorem same_holder_prefers_unchecked (h : holder R.checking = holder R.acting) : C.Prefers l l' :=
  Contract.prefers_of_le fun s b => by
    rw [R.welfare_eq', R.prevented_eq_zero_of_same h]
    linarith [R.cost_nonneg s b]

/-- **A check by the same actor is never superior** to leaving the office unchecked. -/
theorem same_holder_not_superior (h : holder R.checking = holder R.acting) : ¬ C.Superior l' l :=
  Contract.not_superior_of_le fun s b => by
    rw [R.welfare_eq', R.prevented_eq_zero_of_same h]
    linarith [R.cost_nonneg s b]

end Remedy

/-! ## 4. The derivation: P3 (a) and (b) from the veil -/

/-- **The premise of checks and balances**, tying the core's offices to the harm model. Offices are held by actors
(so by G any holder may be bad, with the same chance as any other actor). Wherever a feasible law leaves an office
unchecked, a feasible law adds a check on it by another office; wherever a coercive act needs no second office, a
feasible law adds one. In each case the check is worth its cost (`p (1 - p) H̄ > c̄` for independent holders,
`Remedy.worth_iff_indep`) and its cost is progressive. -/
structure CheckPremise (C : Contract W) (holder : C.Office → W.Being) : Prop where
  holder_actor : ∀ o, W.actor (holder o)
  office : ∀ l ∈ C.feasible, ∀ o, (¬ ∃ o', o' ≠ o ∧ C.checks l o' o) →
    ∃ l' ∈ C.feasible, ∃ R : Remedy C holder l l',
      R.acting = o ∧ C.checks l' R.checking o ∧ R.Worth ∧ R.Progressive
  act : ∀ l ∈ C.feasible, ∀ a, C.coercive a → (¬ ∃ o o', o ≠ o' ∧ o ∈ C.needs l a ∧ o' ∈ C.needs l a) →
    ∃ l' ∈ C.feasible, ∃ R : Remedy C holder l l',
      R.acting ∈ C.needs l' a ∧ R.checking ∈ C.needs l' a ∧ R.Worth ∧ R.Progressive

/-- **P3 (a) and (b) derived from the veil (every chooser).** Under the premise of checks and balances, a law the
contract under the veil does not reject lets every office be stopped by another office, and makes every coercive act
need two different offices to concur. -/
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

/-- **P3 whole, derived from the veil (every chooser).** With the core's derivation of the deconcentration clause,
a justified law satisfies all of `Checked` under the premise of checks and balances. -/
theorem justified_checked {holder : C.Office → W.Being} {l : C.Law} (h : C.Justified l)
    (P : CheckPremise C holder) : C.Checked l :=
  ⟨(checked_of_justified h P).1, (checked_of_justified h P).2, h.not_too_concentrated⟩

/-- **The premise of checks and balances, with different holders** (for P3 with different holders, `Contract.CheckedH`). As
`CheckPremise`, except that the absence of a check is read as "no check by an office with a different holder":
wherever a feasible law leaves an office without a check by an office held by another actor (or a coercive act
without the concurrence of two offices held by different actors), a feasible law adds such a check, worth its cost
and with progressive cost. A check by the same actor prevents nothing (`Remedy.same_holder_not_superior`), so it does
not count. -/
structure CheckPremiseH (C : Contract W) (holder : C.Office → W.Being) : Prop where
  holder_actor : ∀ o, W.actor (holder o)
  office : ∀ l ∈ C.feasible, ∀ o, (¬ ∃ o', holder o' ≠ holder o ∧ C.checks l o' o) →
    ∃ l' ∈ C.feasible, ∃ R : Remedy C holder l l',
      R.acting = o ∧ C.checks l' R.checking o ∧ R.Worth ∧ R.Progressive
  act : ∀ l ∈ C.feasible, ∀ a, C.coercive a → (¬ ∃ o o', holder o ≠ holder o' ∧ o ∈ C.needs l a ∧ o' ∈ C.needs l a) →
    ∃ l' ∈ C.feasible, ∃ R : Remedy C holder l l',
      R.acting ∈ C.needs l' a ∧ R.checking ∈ C.needs l' a ∧ R.Worth ∧ R.Progressive

/-- **P3 with different holders, derived from the veil (every chooser).** Under the premise of checks and balances
read with different holders, a law the contract under the veil does not reject lets every office be stopped by an
office held by another actor, makes every coercive act need the concurrence of two offices held by different actors,
and (by the core) leaves no domain's power too concentrated: P3 with different holders, `Contract.CheckedH`. -/
theorem justified_checkedH {holder : C.Office → W.Being} {l : C.Law} (h : C.Justified l)
    (P : CheckPremiseH C holder) : C.CheckedH holder l := by
  refine ⟨fun o => ?_, fun a ha => ?_, h.not_too_concentrated⟩
  · by_contra hn
    obtain ⟨l', hl', R, -, -, hw, hp⟩ := P.office l h.1 o hn
    exact h.2 l' hl' (R.superior hp hw)
  · by_contra hn
    obtain ⟨l', hl', R, -, -, hw, hp⟩ := P.act l h.1 a ha hn
    exact h.2 l' hl' (R.superior hp hw)

/-- **With distinct holders the two premises agree.** If no actor holds two offices, the premise of checks and
balances gives its different-holder form: a different office is then a different holder. -/
theorem CheckPremise.toH {holder : C.Office → W.Being} (P : CheckPremise C holder)
    (hinj : Function.Injective holder) : CheckPremiseH C holder where
  holder_actor := P.holder_actor
  office l hl o hn := P.office l hl o fun ⟨o', hne, hc⟩ => hn ⟨o', fun e => hne (hinj e), hc⟩
  act l hl a ha hn := P.act l hl a ha fun ⟨o, o', hne, h1, h2⟩ => hn ⟨o, o', fun e => hne (hinj e), h1, h2⟩

/-- **The premise of checks and balances, with common control** (for P3 with common control, `Contract.CheckedC`). As
`CheckPremiseH`, except that the absence of a check is read as "no check by a holder under different control":
wherever a feasible law leaves an office without a check by an office whose holder is under different control (not a
copy of the same lineage, not under the same controller), or a coercive act without the concurrence of two offices
whose holders are under different control, a feasible law adds such a check, worth its cost and with progressive cost.
Holders under common control are bad together, so a check between them prevents no more than a check by one holder
(`Remedy.same_holder_not_superior`): it does not count. -/
structure CheckPremiseC (C : Contract W) (holder : C.Office → W.Being) (K : Control C) : Prop where
  holder_actor : ∀ o, W.actor (holder o)
  office : ∀ l ∈ C.feasible, ∀ o, (¬ ∃ o', ¬ K.Same (holder o') (holder o) ∧ C.checks l o' o) →
    ∃ l' ∈ C.feasible, ∃ R : Remedy C holder l l',
      R.acting = o ∧ C.checks l' R.checking o ∧ R.Worth ∧ R.Progressive
  act : ∀ l ∈ C.feasible, ∀ a, C.coercive a →
    (¬ ∃ o o', ¬ K.Same (holder o) (holder o') ∧ o ∈ C.needs l a ∧ o' ∈ C.needs l a) →
    ∃ l' ∈ C.feasible, ∃ R : Remedy C holder l l',
      R.acting ∈ C.needs l' a ∧ R.checking ∈ C.needs l' a ∧ R.Worth ∧ R.Progressive

/-- **P3 with common control, derived from the veil (every chooser).** Under the premise of checks and balances read
with common control, a law the contract under the veil does not reject lets every office be stopped by an office whose
holder is under different control, makes every coercive act need the concurrence of two offices whose holders are under
different control, and (by the core) leaves no domain's power too concentrated, counted by holder or by controller:
P3 with common control, `Contract.CheckedC`. -/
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

/-- **Where no two different holders are under common control, the different-holder premise is the common-control
premise.** If holders under common control are always the same holder, the premise of checks and balances read with
different holders gives its common-control form: a holder under different control is then a different holder. -/
theorem CheckPremiseH.toC {holder : C.Office → W.Being} {K : Control C} (P : CheckPremiseH C holder)
    (hK : ∀ o o', K.Same (holder o) (holder o') → holder o = holder o') : CheckPremiseC C holder K where
  holder_actor := P.holder_actor
  office l hl o hn := P.office l hl o fun ⟨o', hne, hc⟩ => hn ⟨o', fun hs => hne (hK o' o hs), hc⟩
  act l hl a ha hn := P.act l hl a ha fun ⟨o, o', hne, h1, h2⟩ => hn ⟨o, o', fun hs => hne (hK o o' hs), h1, h2⟩

/-- A law that no feasible law beats for the utilitarian chooser over every long enough horizon. A utilitarian-only
notion, local to this module (the core's `Justified` is for every chooser). -/
def UtilJustified (C : Contract W) (l : C.Law) : Prop :=
  l ∈ C.feasible ∧ ∀ l' ∈ C.feasible, ¬ ∀ᶠ T in Filter.atTop, C.value T id l < C.value T id l'

/-- The premise of checks and balances without progressive cost: enough for utilitarian choosers. -/
structure UtilCheckPremise (C : Contract W) (holder : C.Office → W.Being) : Prop where
  holder_actor : ∀ o, W.actor (holder o)
  office : ∀ l ∈ C.feasible, ∀ o, (¬ ∃ o', o' ≠ o ∧ C.checks l o' o) →
    ∃ l' ∈ C.feasible, ∃ R : Remedy C holder l l', R.acting = o ∧ C.checks l' R.checking o ∧ R.Worth
  act : ∀ l ∈ C.feasible, ∀ a, C.coercive a → (¬ ∃ o o', o ≠ o' ∧ o ∈ C.needs l a ∧ o' ∈ C.needs l a) →
    ∃ l' ∈ C.feasible, ∃ R : Remedy C holder l l',
      R.acting ∈ C.needs l' a ∧ R.checking ∈ C.needs l' a ∧ R.Worth

/-- The premise for every chooser contains the premise for utilitarian choosers. -/
theorem CheckPremise.toUtil {holder : C.Office → W.Being} (P : CheckPremise C holder) :
    UtilCheckPremise C holder where
  holder_actor := P.holder_actor
  office l hl o hn := by
    obtain ⟨l', hl', R, h1, h2, h3, -⟩ := P.office l hl o hn
    exact ⟨l', hl', R, h1, h2, h3⟩
  act l hl a ha hn := by
    obtain ⟨l', hl', R, h1, h2, h3, -⟩ := P.act l hl a ha hn
    exact ⟨l', hl', R, h1, h2, h3⟩

/-- **P3 (a) and (b) for utilitarian choosers, whatever the incidence of a check's cost.** A law the utilitarian
chooser does not reject lets every office be stopped by another, and makes every coercive act need two offices,
wherever each check would be worth its cost. -/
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

/-- **A strict utilitarian optimum is justified.** If every other feasible law is worse for the utilitarian chooser
over every long enough horizon, no feasible law is superior: the utilitarian chooser objects to each. -/
theorem justified_of_util_best {l : C.Law} (hl : l ∈ C.feasible)
    (h : ∀ l' ∈ C.feasible, l' ≠ l → ∀ᶠ T in Filter.atTop, C.value T id l' < C.value T id l) :
    C.Justified l := by
  refine ⟨hl, fun l' hl' hs => ?_⟩
  by_cases he : l' = l
  · subst he; exact superior_irrefl l' hs
  · obtain ⟨T, h1, h2⟩ := ((hs.1.apply id chooser_id).and (h l' hl' he)).exists
    exact absurd h1 (not_le.2 h2)

/-- **A law that some chooser strictly prefers to every other is justified.** -/
theorem justified_of_best_for {l : C.Law} (hl : l ∈ C.feasible) {φ : ℝ → ℝ} (hφ : Chooser φ)
    (h : ∀ l' ∈ C.feasible, l' ≠ l → ∀ᶠ T in Filter.atTop, C.value T φ l' < C.value T φ l) :
    C.Justified l := by
  refine ⟨hl, fun l' hl' hs => ?_⟩
  by_cases he : l' = l
  · subst he; exact superior_irrefl l' hs
  · obtain ⟨T, h1, h2⟩ := ((hs.1.apply φ hφ).and (h l' hl' he)).exists
    exact absurd h1 (not_le.2 h2)

/-! ## 5. A world with two offices: the premise is consistent, and needed

Five beings on Earth, of the present generation: 0 a human who holds office 0; 1 an AI in cyberspace who holds
office 1; 2 a human on whom office 0 acts; 3 a merged being on whom office 1 acts; 4 a human taxpayer, better off
than the others. Four equally likely states say which of the two holders are bad (independently, each with chance
one half); the other three actors are bad in the states that give every actor that same chance. A bad holder harms
the being its office acts on by `H`, unless the law checks the office and the other holder is good. A law says which
offices are checked; each check costs `c`, paid by the taxpayer (`r = false`, progressive) or by the being the
checked office acts on (`r = true`, regressive). -/

namespace TwoOffices

/-- The beings. -/
abbrev B := Fin 5

/-- The kinds of the five beings. -/
def kindT : B → Kind := ![.human, .ai, .human, .merged, .human]
/-- What each being lives in: the AI and the merged being in cyberspace, the humans in a body. -/
def substrateT : B → Substrate := ![.body, .cyber, .body, .cyber, .body]

/-- The world: five beings on Earth, of generation 0, all sentient actors and parties; no animals. -/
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

/-- States and laws are pairs of booleans: in a state, whether the holder of office 0 (resp. 1) is bad; in a law,
whether office 0 (resp. 1) is checked. -/
abbrev S := Bool × Bool

/-- Which actors are bad in a state. -/
def badT (s : S) (b : B) : Prop :=
  (b = 0 ∧ s.1 = true) ∨ (b = 1 ∧ s.2 = true) ∨ (b = 2 ∧ s.1 = false) ∨ (b = 3 ∧ s.2 = false) ∨
    (b = 4 ∧ s.1 ≠ s.2)

/-- Badness in a state can be decided. -/
instance (s : S) (b : B) : Decidable (badT s b) := by unfold badT; infer_instance

/-- Whether the law checks an office. -/
def checkedT (l : S) (o : Fin 2) : Bool := if o = 0 then l.1 else l.2

/-- Who pays for the check on an office: the taxpayer (`r = false`) or the being the office acts on (`r = true`). -/
def payT (r : Bool) (o : Fin 2) : B := if r then (if o = 0 then 2 else 3) else 4

/-- Office 0's act harms being 2 when its holder is bad, unless the law checks it and the other holder is good. -/
def harmed0 (l s : S) : Bool := s.1 && !(l.1 && !s.2)

/-- Office 1's act harms being 3 when its holder is bad, unless the law checks it and the other holder is good. -/
def harmed1 (l s : S) : Bool := s.2 && !(l.2 && !s.1)

/-- What a being suffers: the harm of an unchecked bad act, and the cost of the checks it pays for. -/
noncomputable def sufferingT (H c : ℝ) (r : Bool) (l s : S) (b : B) : ℝ :=
  (if b = 2 ∧ harmed0 l s = true then H else 0) + (if b = 3 ∧ harmed1 l s = true then H else 0) +
    (if b = payT r 0 ∧ l.1 = true then c else 0) + (if b = payT r 1 ∧ l.2 = true then c else 0)

/-- The taxpayer's share. -/
noncomputable def shareT (b : B) : ℝ := if b = 4 then 1 else 0

/-- Shares are never negative. -/
theorem shareT_nonneg (b : B) : 0 ≤ shareT b := by unfold shareT; split_ifs <;> norm_num

/-- The holders: office 0 is held by the human 0, office 1 by the AI 1. -/
def holderT : Fin 2 → B := ![0, 1]

/-- The contract, for harm `H`, cost `c`, and incidence `r`. -/
noncomputable abbrev cm (H c : ℝ) (hH : 0 ≤ H) (hc : 0 ≤ c) (r : Bool) : Contract world where
  Law := S
  feasible := Set.univ
  State := S
  states := Finset.univ
  mem_states := Finset.mem_univ
  prob _ := 1
  prob_pos _ := one_pos
  bad := badT
  bad_actor := fun _ _ _ => trivial
  some_bad := fun s => ⟨if s.1 then 0 else 2, by rcases s with ⟨_ | _, _ | _⟩ <;> decide⟩
  some_good := fun s => ⟨if s.1 then 2 else 0, trivial, by rcases s with ⟨_ | _, _ | _⟩ <;> decide⟩
  bad_possible := fun b _ => by fin_cases b <;> decide
  bad_chance_eq := fun b b' _ _ => by
    rw [Finset.sum_filter, Finset.sum_filter]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    fin_cases b <;> fin_cases b' <;> simp [badT]
  chance _ := 1
  chance_pos _ := one_pos
  standing _ := 1
  standing_split := fun L => by simp
  copies_equal := fun _ _ _ => rfl
  persons_equal := fun _ _ _ _ => rfl
  animal_lower := fun b _ hb _ => by fin_cases b <;> simp [kindT] at hb
  welfare l s b := shareT b + 1 - sufferingT H c r l s b
  suffering l s b := sufferingT H c r l s b
  share _ _ b := shareT b
  good _ x e := x + e
  env _ _ _ _ := 1
  use _ _ _ _ := 1
  regen _ x := x + 1
  suffering_nonneg := fun l s b => by unfold sufferingT; split_ifs <;> linarith
  suffering_sentient := fun _ _ _ h => absurd trivial h
  consents _ _ _ := False
  consents_party := fun _ _ _ h => h.elim
  welfare_eq := fun _ _ _ => rfl
  good_mono_share := fun _ _ _ _ h => by simpa using h
  good_mono_env := fun _ _ _ _ h => by simpa using h
  use_nonneg := fun _ _ _ _ => zero_le_one
  env_nonneg := fun _ _ _ _ => zero_le_one
  env_step := fun _ _ _ _ => by norm_num
  regen_mono := fun _ _ _ h => by simpa using h
  share_nonneg := fun _ _ b => shareT_nonneg b
  budget := fun _ _ _ _ g _ => by
    calc ∑ b ∈ g, shareT b ≤ ∑ b, shareT b := Finset.sum_le_univ_sum_of_nonneg shareT_nonneg
      _ = 1 := by simp [shareT]
  Action := Unit
  act _ _ _ := ()
  payoffIf l s b _ := shareT b + 1 - sufferingT H c r l s b
  malice _ _ _ := 0
  malice_nonneg := fun _ _ _ => le_rfl
  malice_good := fun _ _ _ _ => rfl
  payoff_act := fun _ _ _ => (add_zero _).symm
  selfish _ _ := True
  self_interest := fun _ _ _ _ _ _ => le_rfl
  mostly_selfish := fun _ _ => by simp
  holds _ _ _ := True
  free _ _ _ := True
  Measure := Unit
  inForce _ _ := False
  without l _ := l
  without_feasible := fun _ _ _ _ => Set.mem_univ _
  Office := Fin 2
  Act := Fin 2
  coercive _ := True
  checks l o' o := o' ≠ o ∧ checkedT l o = true
  needs l a := if checkedT l a = true then Set.univ else {a}
  power _ _ _ _ := 0
  power_nonneg := fun _ _ _ _ => le_rfl
  power_total := fun _ _ _ _ => by simp
  Level := Unit
  Task := Unit
  smaller _ _ := False
  scope _ := Set.univ
  affected _ := Set.univ
  able _ _ := True
  assigned _ _ := ()
  smaller_scope := fun _ _ h => h.elim
  smaller_irrefl := fun _ h => h
  able_scope := fun _ _ _ => subset_rfl

variable {H c : ℝ} {hH : 0 ≤ H} {hc : 0 ≤ c} {r : Bool}

/-- Every being is of generation 0, so every horizon reaches all of them. -/
theorem upto_eq (T : ℕ) : world.upto T = Finset.univ := by
  ext b
  simp only [Finset.mem_univ, iff_true]
  exact world.mem_upto.2 (Nat.zero_le T)

/-- The holders are actors, chosen independently: each is bad with chance one half, both with chance one quarter. -/
theorem holders_independent : Independent (cm H c hH hc r) (holderT 0) (holderT 1) := by
  unfold Independent jointBad badChance mass total
  simp only [Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_bool]
  norm_num [holderT, badT]

/-- The check on office 0 (by office 1), added to a law that leaves office 0 unchecked. -/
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

/-- The check on office 1 (by office 0), added to a law that leaves office 1 unchecked. -/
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

/-- The check on office 0 prevents `H` in the one state of four where holder 0 is bad and holder 1 good. -/
theorem gain_rem0 (x : Bool) : (rem0 H c hH hc r x).gain = H := by
  simp [Remedy.gain, Remedy.prevented, rem0, Fintype.sum_prod_type, holderT, badT]

/-- The check on office 0 costs `c` in each of the four states: `4c` in all. -/
theorem burden_rem0 (x : Bool) : (rem0 H c hH hc r x).burden = 4 * c := by
  cases r <;> simp [Remedy.burden, rem0, payT]

/-- The check on office 1 prevents `H` in the one state of four where holder 1 is bad and holder 0 good. -/
theorem gain_rem1 (x : Bool) : (rem1 H c hH hc r x).gain = H := by
  simp [Remedy.gain, Remedy.prevented, rem1, Fintype.sum_prod_type, holderT, badT]

/-- The check on office 1 costs `c` in each of the four states: `4c` in all. -/
theorem burden_rem1 (x : Bool) : (rem1 H c hH hc r x).burden = 4 * c := by
  cases r <;> simp [Remedy.burden, rem1, payT]

/-- Each holder is bad with chance `p = 1/2`. -/
theorem badChance_holder (o : Fin 2) : badChance (cm H c hH hc r) (holderT o) = 1 / 2 := by
  unfold badChance mass total
  simp only [Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_bool]
  fin_cases o <;> norm_num [holderT, badT]

/-- **The general condition at work in the model.** By `Remedy.worth_iff_indep` (independent holders, each bad with
chance `p = 1/2`, a cost `c` in every state), the check on office 0 is worth its cost exactly when
`c < p (1 - p) H`, that is `c < H / 4`. -/
theorem worth_rem0_iff (x : Bool) : (rem0 H c hH hc r x).Worth ↔ c < 1 / 2 * (1 - 1 / 2) * H := by
  rw [(rem0 H c hH hc r x).worth_iff_indep trivial trivial holders_independent
    (fun b => if b = payT r 0 then c else 0) (fun _ _ => rfl)]
  have h1 : (rem0 H c hH hc r x).harmMass = H := by simp [Remedy.harmMass, rem0]
  have h2 : ∑ b ∈ (rem0 H c hH hc r x).affected,
      (cm H c hH hc r).chance b * (if b = payT r 0 then c else 0) = c := by simp [rem0]
  have h3 : badChance (cm H c hH hc r) (holderT (rem0 H c hH hc r x).acting) = 1 / 2 := badChance_holder 0
  rw [h1, h2, h3]

/-- Checking office 0 adds `H - 4c` to the utilitarian value: it prevents `H` in one state of four and costs `c` in
all four. Normalized: `p (1 - p) H - c = H / 4 - c`. -/
theorem value_check0 (T : ℕ) (x : Bool) :
    (cm H c hH hc r).value T id (true, x) = (cm H c hH hc r).value T id (false, x) + (H - 4 * c) := by
  have := (rem0 H c hH hc r x).value_id_sub (T := T) (by rw [upto_eq]; exact Finset.subset_univ _)
  rw [gain_rem0, burden_rem0] at this
  linarith

/-- Checking office 1 adds `H - 4c` to the utilitarian value, as checking office 0 does. -/
theorem value_check1 (T : ℕ) (x : Bool) :
    (cm H c hH hc r).value T id (x, true) = (cm H c hH hc r).value T id (x, false) + (H - 4 * c) := by
  have := (rem1 H c hH hc r x).value_id_sub (T := T) (by rw [upto_eq]; exact Finset.subset_univ _)
  rw [gain_rem1, burden_rem1] at this
  linarith

/-- The number of checks a law makes. -/
def nChecks (l : S) : ℝ := (if l.1 then 1 else 0) + (if l.2 then 1 else 0)

/-- The utilitarian value of a law: that of the unchecked law, plus `H - 4c` for each check. -/
theorem value_id_eq (T : ℕ) (l : S) :
    (cm H c hH hc r).value T id l = (cm H c hH hc r).value T id (false, false) + (H - 4 * c) * nChecks l := by
  rcases l with ⟨_ | _, _ | _⟩
  · simp [nChecks]
  · rw [value_check1]; simp [nChecks]
  · rw [value_check0]; simp [nChecks]
  · rw [value_check1, value_check0]; simp [nChecks]; ring

/-- **Checks worth their cost: the checked law is justified** (`p (1 - p) H > c`, here `H / 4 > c`), whoever pays. -/
theorem checked_justified (h : 4 * c < H) : (cm H c hH hc r).Justified (true, true) := by
  refine justified_of_util_best (Set.mem_univ _) fun l' _ hne => Filter.Eventually.of_forall fun T => ?_
  rw [value_id_eq T l', value_id_eq T (true, true)]
  have hn : nChecks l' < nChecks (true, true) := by
    rcases l' with ⟨_ | _, _ | _⟩ <;> simp_all [nChecks]
  have : 0 < H - 4 * c := by linarith
  nlinarith

/-- **Checks that cost more than they prevent: the unchecked law is justified** (`p (1 - p) H < c`, here
`H < 4c`; this covers bad holders who do no harm, `H = 0`). It violates P3 (a) and (b). -/
theorem unchecked_justified (h : H < 4 * c) : (cm H c hH hc r).Justified (false, false) := by
  refine justified_of_util_best (Set.mem_univ _) fun l' _ hne => Filter.Eventually.of_forall fun T => ?_
  rw [value_id_eq T l']
  have hn : 0 < nChecks l' := by
    rcases l' with ⟨_ | _, _ | _⟩ <;> simp_all [nChecks]
  have : H - 4 * c < 0 := by linarith
  nlinarith

/-- The unchecked law violates P3 (a) and (b): office 0 can be stopped by no other office, and the coercive act of
office 0 needs office 0 alone. -/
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

/-- The checked law satisfies P3 (a) and (b). -/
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

/-- Where the check on office 0 prevents harm: for being 2, when holder 0 is bad and holder 1 good. -/
theorem prevented_pos_rem0 {x : Bool} {s : S} {b : B} (h : 0 < (rem0 H c hH hc r x).prevented s b) :
    b = 2 ∧ s = (true, false) := by
  unfold Remedy.prevented at h
  rcases s with ⟨_ | _, _ | _⟩ <;> fin_cases b <;> simp [rem0, holderT, badT] at h ⊢

/-- Where the check on office 1 prevents harm: for being 3, when holder 1 is bad and holder 0 good. -/
theorem prevented_pos_rem1 {x : Bool} {s : S} {b : B} (h : 0 < (rem1 H c hH hc r x).prevented s b) :
    b = 3 ∧ s = (false, true) := by
  unfold Remedy.prevented at h
  rcases s with ⟨_ | _, _ | _⟩ <;> fin_cases b <;> simp [rem1, holderT, badT] at h ⊢

/-- Only the payer bears the cost of the check on office 0. -/
theorem cost_pos_rem0 {x : Bool} {s : S} {b : B} (h : 0 < (rem0 H c hH hc r x).cost s b) : b = payT r 0 := by
  by_contra hb
  simp [rem0, hb] at h

/-- Only the payer bears the cost of the check on office 1. -/
theorem cost_pos_rem1 {x : Bool} {s : S} {b : B} (h : 0 < (rem1 H c hH hc r x).cost s b) : b = payT r 1 := by
  by_contra hb
  simp [rem1, hb] at h

/-- With the taxpayer paying and the checks cheap enough to leave the taxpayer better off than the beings they
spare (`c ≤ 1/2`), the check on office 0 is progressive. -/
theorem prog_rem0 (hc2 : c ≤ 1 / 2) (x : Bool) : (rem0 H c hH hc false x).Progressive := by
  intro s b s' b' hg hd
  obtain ⟨rfl, rfl⟩ := prevented_pos_rem0 hg
  have hb' := cost_pos_rem0 hd
  simp only [payT] at hb'
  subst hb'
  rcases s' with ⟨_ | _, _ | _⟩ <;> cases x <;>
    simp [Remedy.prevented, rem0, sufferingT, shareT, payT, holderT, badT, harmed0, harmed1] <;>
    first | exact ⟨by linarith, by linarith⟩ | linarith

/-- With the taxpayer paying and `c ≤ 1/2`, the check on office 1 is progressive. -/
theorem prog_rem1 (hc2 : c ≤ 1 / 2) (x : Bool) : (rem1 H c hH hc false x).Progressive := by
  intro s b s' b' hg hd
  obtain ⟨rfl, rfl⟩ := prevented_pos_rem1 hg
  have hb' := cost_pos_rem1 hd
  simp only [payT] at hb'
  subst hb'
  rcases s' with ⟨_ | _, _ | _⟩ <;> cases x <;>
    simp [Remedy.prevented, rem1, sufferingT, shareT, payT, holderT, badT, harmed0, harmed1] <;>
    first | exact ⟨by linarith, by linarith⟩ | linarith

/-- **The premise is consistent.** With checks worth their cost (`H > 4c`) and paid by the taxpayer, who stays better
off (`c ≤ 1/2`), the premise of checks and balances holds, with a feasible law (the unchecked one) to which it
applies. -/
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

/-- **The derivation at work.** Under the premise, every justified law of the model is checked (P3 (a) and (b)),
and a justified law exists, so this is not vacuous. -/
theorem checked_of_justified (h : 4 * c < H) (hc2 : c ≤ 1 / 2) :
    (cm H c hH hc false).Justified (true, true) ∧
      ∀ l, (cm H c hH hc false).Justified l → (cm H c hH hc false).Checked l :=
  ⟨checked_justified h, fun _ hl => justified_checked hl (premise h hc2)⟩

/-- In the model each office has its own holder: office 0 the human, office 1 the AI. -/
theorem holderT_injective : Function.Injective holderT := by
  unfold Function.Injective
  decide

/-- **The premise with different holders is consistent.** With checks worth their cost (`H > 4c`) and paid by the
taxpayer (`c ≤ 1/2`), the premise of checks and balances read with different holders holds in the model. -/
theorem premiseH (h : 4 * c < H) (hc2 : c ≤ 1 / 2) : CheckPremiseH (cm H c hH hc false) holderT :=
  (premise h hc2).toH holderT_injective

/-- **P3 with different holders at work.** Under the premise, every justified law of the model satisfies
P3 (checks and concurrence by offices with different holders, and deconcentration), and a justified law exists, so
this is not vacuous. -/
theorem checkedH_of_justified (h : 4 * c < H) (hc2 : c ≤ 1 / 2) :
    (cm H c hH hc false).Justified (true, true) ∧
      ∀ l, (cm H c hH hc false).Justified l → (cm H c hH hc false).CheckedH holderT l :=
  ⟨checked_justified h, fun _ hl => justified_checkedH hl (premiseH h hc2)⟩

/-- The control map of the model: every being controls itself, and the one legal entity is controlled by being 0
(one of the beings behind it). -/
def ctrlT (H c : ℝ) (hH : 0 ≤ H) (hc : 0 ≤ c) (r : Bool) : Control (cm H c hH hc r) where
  owner h := h.elim id fun _ => 0
  owner_member _ := Set.mem_univ _

/-- In the model no two different beings are under common control: each is a lineage of one and its own controller. -/
theorem ctrlT_same {b b' : B} (h : (ctrlT H c hH hc r).Same b b') : b = b' :=
  h.elim id id

/-- **The premise with common control is consistent.** With checks worth their cost (`H > 4c`) and paid by the
taxpayer (`c ≤ 1/2`), the premise of checks and balances read with common control holds in the model. -/
theorem premiseC (h : 4 * c < H) (hc2 : c ≤ 1 / 2) :
    CheckPremiseC (cm H c hH hc false) holderT (ctrlT H c hH hc false) :=
  (premiseH h hc2).toC fun _ _ hs => ctrlT_same hs

/-- **P3 with common control at work.** Under the premise, every justified law of the model satisfies P3
(checks and concurrence by offices whose holders are under different control, and deconcentration by holder and by
controller), and a justified law exists, so this is not vacuous. -/
theorem checkedC_of_justified (h : 4 * c < H) (hc2 : c ≤ 1 / 2) :
    (cm H c hH hc false).Justified (true, true) ∧
      ∀ l, (cm H c hH hc false).Justified l → (cm H c hH hc false).CheckedC holderT (ctrlT H c hH hc false) l :=
  ⟨checked_justified h, fun _ hl => justified_checkedC hl (premiseC h hc2)⟩

/-- Every welfare under the unchecked law is at least `1 - H`. -/
theorem welfare_unchecked_ge (hH : 0 ≤ H) (s : S) (b : B) :
    1 - H ≤ shareT b + 1 - sufferingT H c r (false, false) s b := by
  rcases s with ⟨_ | _, _ | _⟩ <;> fin_cases b <;>
    simp [sufferingT, shareT, harmed0, harmed1] <;> linarith

/-- With regressive cost, a law with a check leaves a being at `1 - H - c` when both holders are bad: the check
fails, and its cost falls on the being it failed to protect. -/
theorem regressive_worst (l : S) (hl : l ≠ (false, false)) :
    shareT (if l.1 then 2 else 3) + 1 - sufferingT H c true l (true, true) (if l.1 then 2 else 3) = 1 - H - c := by
  rcases l with ⟨_ | _, _ | _⟩
  · exact absurd rfl hl
  all_goals simp [sufferingT, shareT, payT, harmed0, harmed1]; ring

/-- **The progressive premise is needed: regressive checks are rejected by maximin-type choosers.** If each check's
cost falls on the being it protects, then whatever the harm `H ≥ 0` and the cost `c > 0` (even when the checks are
worth it, `H > 4c`), the chooser `min (·) (1 - H)` strictly prefers the unchecked law to every other: a failed check
adds its cost to the worst harm. So the unchecked law, which violates P3 (a) and (b), is justified. -/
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

/-- **With regressive cost the veil is silent.** When regressive checks are worth their cost, the checked law and
the unchecked law are both justified: the utilitarian chooser wants the checks, the maximin-type chooser does not.
This is the case the suggested tie-break settles. -/
theorem regressive_both_justified (h : 4 * c < H) (hc0 : 0 < c) :
    (cm H c hH hc true).Justified (true, true) ∧ (cm H c hH hc true).Justified (false, false) :=
  ⟨checked_justified h, regressive_unchecked_justified hc0⟩

/-- With progressive cost, no being but the taxpayer suffers more under the fully checked law than under any other. -/
theorem suffering_checked_le (hH : 0 ≤ H) (l s : S) (b : B) (hb : b ≠ 4) :
    sufferingT H c false (true, true) s b ≤ sufferingT H c false l s b := by
  rcases l with ⟨_ | _, _ | _⟩ <;> rcases s with ⟨_ | _, _ | _⟩ <;> fin_cases b <;>
    simp [sufferingT, payT, harmed0, harmed1, hH] at hb ⊢

/-- With progressive cost and `c ≤ 1/2`, the taxpayer stays at welfare 1 or more under every law. -/
theorem taxpayer_ge (hc2 : c ≤ 1 / 2) (l s : S) :
    1 ≤ shareT 4 + 1 - sufferingT H c false l s 4 := by
  rcases l with ⟨_ | _, _ | _⟩ <;> rcases s with ⟨_ | _, _ | _⟩ <;>
    simp [sufferingT, shareT, payT, harmed0, harmed1] <;> linarith

/-- With progressive cost (`c ≤ 1/2`), every being's welfare capped at 1 is no lower under the fully checked law
than under any other. -/
theorem min1_le (hH : 0 ≤ H) (hc2 : c ≤ 1 / 2) (l s : S) (b : B) :
    min (shareT b + 1 - sufferingT H c false l s b) 1 ≤
      min (shareT b + 1 - sufferingT H c false (true, true) s b) 1 := by
  by_cases hb : b = 4
  · subst hb
    rw [min_eq_right (taxpayer_ge hc2 l s), min_eq_right (taxpayer_ge hc2 _ s)]
  · exact min_le_min (by linarith [suffering_checked_le (c := c) hH l s b hb]) le_rfl

/-- Where a law lacks a check, the being that check would have spared is at `1 - H` in the state it would have
stopped the bad act, and at `1` under the fully checked law. -/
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

/-- **Risk aversion only strengthens the case (progressive cost).** With the taxpayer paying (`c ≤ 1/2`) and any
harm `H > 0`, the maximin-type chooser `min (·) 1` strictly prefers the fully checked law to every other, so the
checked law is justified even where the utilitarian chooser finds the checks too dear (`H ≤ 4c`). -/
theorem checked_justified_risk_averse (hH0 : 0 < H) (hc2 : c ≤ 1 / 2) :
    (cm H c hH hc false).Justified (true, true) := by
  refine justified_of_best_for (Set.mem_univ _) (chooser_min 1) fun l' _ hne =>
    Filter.Eventually.of_forall fun T => ?_
  simp only [Contract.value, upto_eq, one_mul]
  apply Finset.sum_lt_sum (fun s _ => Finset.sum_le_sum fun b _ => min1_le hH hc2 l' s b)
  -- The state in which the missing check would have stopped a bad act, and the being it would have spared.
  refine ⟨if l'.1 then (false, true) else (true, false), Finset.mem_univ _, ?_⟩
  apply Finset.sum_lt_sum (fun b _ => min1_le hH hc2 l' _ b)
  refine ⟨if l'.1 then 3 else 2, Finset.mem_univ _, ?_⟩
  obtain ⟨e1, e2⟩ := spared (H := H) (c := c) l' hne
  rw [e1, e2, min_eq_left (by linarith), min_self]
  linarith


/-- **Where the veil is silent, with progressive cost.** For checks too dear for the utilitarian chooser
(`H < 4c`) but cheap enough to keep the taxpayer better off (`c ≤ 1/2`), both the checked and the unchecked law are
justified. The suggested tie-break picks the checked one. -/
theorem progressive_both_justified (hH0 : 0 < H) (h : H < 4 * c) (hc2 : c ≤ 1 / 2) :
    (cm H c hH hc false).Justified (true, true) ∧ (cm H c hH hc false).Justified (false, false) :=
  ⟨checked_justified_risk_averse hH0 hc2, unchecked_justified h⟩

/-- **Regressive checks fail the progressive premise**: the being spared in one state pays for the failed check in
another, ending below where it would have been spared. -/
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


/-! ## Events compared, and the second chamber (moved here from `Lex.Organs`)

`mass_mono`: an event is no less likely than any event it contains. `Chamber`: a check (`Remedy`) whose cost is
obstruction of good bills by a bad second chamber, and delay; `Chamber.mass_obstructs_eq` is the G2 symmetry (the
second chamber obstructs as often as it prevents). Vetoes, review and removal checks elsewhere have the same form. -/

open Classical in
/-- An event is no less likely than any event it contains. -/
theorem mass_mono {E F : C.State → Prop} (h : ∀ s, E s → F s) : Checks.mass C E ≤ Checks.mass C F := by
  unfold Checks.mass
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun s hs => Finset.mem_filter.2
    ⟨(Finset.mem_filter.1 hs).1, h s (Finset.mem_filter.1 hs).2⟩) fun s _ _ => (C.prob_pos s).le

open Classical in
/-- **A second chamber** (002.52(a); from `Lex.Organs`). The law `l'` is the law `l` with a second chamber added: a bill the first
chamber (the office `acting`) passes becomes law only if the second chamber (the office `checking`) passes it too. It
is a check in the sense of `Lex.Checks` (`Checks.Remedy`), with a cost of a particular form. A bad first chamber
passes a bad bill, which harms each being `b` by `harm b`; a good second chamber stops it. A bad second chamber blocks
the good bill of a good first chamber, which costs each being `b` the good it would have done, `lost b`. Every bill
waits for the second reading, which costs each being `delay b` in every state. -/
structure Chamber (C : Contract W) (holder : C.Office → W.Being) (l l' : C.Law) extends
    Checks.Remedy C holder l l' where
  /-- The good a good bill does to each being, lost when a bad second chamber blocks it. -/
  lost : W.Being → ℝ
  /-- What the second reading costs each being (delay, expense), in every state. -/
  delay : W.Being → ℝ
  lost_nonneg : ∀ b, 0 ≤ lost b
  delay_nonneg : ∀ b, 0 ≤ delay b
  lost_out : ∀ b, b ∉ affected → lost b = 0
  delay_out : ∀ b, b ∉ affected → delay b = 0
  /-- The cost of the second chamber: obstruction of good bills by a bad second chamber, and the delay. -/
  cost_eq : ∀ s b, cost s b =
    (if C.bad s (holder checking) ∧ ¬ C.bad s (holder acting) then lost b else 0) + delay b

namespace Chamber

variable {holder : C.Office → W.Being} {l l' : C.Law} (R : Chamber C holder l l')

/-- The second chamber **obstructs** in the state `s`: it is bad and the first chamber is good, so it blocks a good
bill. -/
def obstructs (s : C.State) : Prop := C.bad s (holder R.checking) ∧ ¬ C.bad s (holder R.acting)

/-- The good of a good bill, weighted by the chance of being each being it would serve. -/
noncomputable def lostMass : ℝ := ∑ b ∈ R.affected, C.chance b * R.lost b

/-- The delay, weighted by the chance of being each being who bears it. -/
noncomputable def delayMass : ℝ := ∑ b ∈ R.affected, C.chance b * R.delay b

/-- The weighted delay is never negative. -/
theorem delayMass_nonneg : 0 ≤ R.delayMass :=
  Finset.sum_nonneg fun b _ => mul_nonneg (C.chance_pos b).le (R.delay_nonneg b)

/-- The weighted harm of a bad bill is never negative. -/
theorem harmMass_nonneg : 0 ≤ R.harmMass :=
  Finset.sum_nonneg fun b _ => mul_nonneg (C.chance_pos b).le (R.harm_nonneg b)

open Classical in
/-- **The expected cost of a second chamber** (unnormalized): the chance that it obstructs, times the good lost,
plus the delay in every state. -/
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

/-- The second chamber obstructs when it is bad, except when the first chamber is bad too: `p - q`. -/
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

/-- **G2 makes the two errors equally likely** (Tsebelis's veto player, counted under G). Both chambers are held by
actors, so each is bad with the same chance `p`; then the chance that the second chamber blocks a good bill equals the
chance that it stops a bad one: both are `p - q`, with `q` the chance that both are bad. -/
theorem mass_obstructs_eq (ha : W.actor (holder R.acting)) (hc : W.actor (holder R.checking)) :
    Checks.mass C R.obstructs = Checks.mass C R.stops := by
  rw [R.mass_obstructs, Checks.Remedy.mass_stops]
  have e1 : Checks.mass C (C.bad · (holder R.checking)) = Checks.mass C (C.bad · (holder R.acting)) := by
    unfold Checks.mass
    exact C.bad_chance_eq _ _ hc ha
  rw [e1]

/-- **The utilitarian value of a second chamber** is the chance that it stops a bad bill times the harm of a bad bill,
less the chance that it blocks a good bill times the good lost, less the delay. Under G2 the two chances are equal
(`mass_obstructs_eq`), so the value is `(p - q) (H̄ - L̄) - D̄` (unnormalized). -/
theorem value_id_sub (ha : W.actor (holder R.acting)) (hc : W.actor (holder R.checking)) {T : ℕ}
    (hT : R.affected ⊆ W.upto T) :
    C.value T id l' - C.value T id l =
      Checks.mass C R.stops * (R.harmMass - R.lostMass) - Checks.total C * R.delayMass := by
  rw [R.toRemedy.value_id_sub hT, Checks.Remedy.gain_eq, R.burden_eq, R.mass_obstructs_eq ha hc]
  ring

/-- **The net expected value of a second chamber**, in the units of `Lex.Checks`: the total weight of the states
times `(p - q)(H̄ - L̄) - D̄`, where `p` is the chance that a chamber is bad, `q` that both are, `H̄` the weighted harm
of a bad bill, `L̄` the weighted good of a good bill and `D̄` the weighted delay. -/
theorem gain_sub_burden (ha : W.actor (holder R.acting)) (hc : W.actor (holder R.checking)) :
    R.gain - R.burden = Checks.total C * ((Checks.badChance C (holder R.acting) -
      Checks.jointBad C (holder R.acting) (holder R.checking)) * (R.harmMass - R.lostMass) - R.delayMass) := by
  have hZ := (Checks.total_pos (C := C) ha).ne'
  rw [Checks.Remedy.gain_eq, R.burden_eq, R.mass_obstructs_eq ha hc, Checks.Remedy.mass_stops]
  unfold Checks.badChance Checks.jointBad
  field_simp
  ring

/-- **When a second chamber is worth its cost:** exactly when `D̄ < (p - q)(H̄ - L̄)`. The chance it blocks a bad
bill and the chance it blocks a good one are equal under G2, so a second chamber is worth having only where a bad law
does more harm than a good law does good (`H̄ > L̄`), and only to the extent its errors are not those of the first
chamber (`q < p`). -/
theorem worth_iff (ha : W.actor (holder R.acting)) (hc : W.actor (holder R.checking)) :
    R.Worth ↔ R.delayMass < (Checks.badChance C (holder R.acting) -
      Checks.jointBad C (holder R.acting) (holder R.checking)) * (R.harmMass - R.lostMass) := by
  have hZ := Checks.total_pos (C := C) ha
  unfold Checks.Remedy.Worth
  rw [← sub_pos, R.gain_sub_burden ha hc, mul_pos_iff_of_pos_left hZ, sub_pos]

/-- **Independent selection** ("differently selected members"): if the two chambers' holders turn out bad
independently, the second chamber is worth its cost exactly when `D̄ < p (1 - p) (H̄ - L̄)`. -/
theorem worth_iff_indep (ha : W.actor (holder R.acting)) (hc : W.actor (holder R.checking))
    (hind : Checks.Independent C (holder R.acting) (holder R.checking)) :
    R.Worth ↔ R.delayMass < Checks.badChance C (holder R.acting) *
      (1 - Checks.badChance C (holder R.acting)) * (R.harmMass - R.lostMass) := by
  rw [R.worth_iff ha hc, hind, Checks.badChance_eq hc ha]
  constructor <;> intro h <;> nlinarith

/-- **Symmetric stakes: no second chamber.** If a good law does at least as much good as a bad law does harm
(`H̄ ≤ L̄`), the second chamber is never worth its cost, whatever the chance of a bad chamber. (The same asymmetry
that makes a supermajority worth it, `Lex.Supermajority`: wrongful passage must cost more than wrongful rejection.) -/
theorem not_worth_of_le (ha : W.actor (holder R.acting)) (hc : W.actor (holder R.checking))
    (hle : R.harmMass ≤ R.lostMass) : ¬ R.Worth := by
  rw [R.worth_iff ha hc]
  have h1 := Checks.jointBad_le (C := C) (holder R.acting) (holder R.checking)
  have h2 := R.delayMass_nonneg
  intro h
  nlinarith

/-- **A second chamber not worth its cost is not superior**, and the utilitarian chooser rejects it: where
`(p - q)(H̄ - L̄) < D̄`, the law without the second chamber is not beaten by the law with it. -/
theorem not_superior_of_lt (ha : W.actor (holder R.acting)) (hc : W.actor (holder R.checking))
    (hlt : (Checks.badChance C (holder R.acting) - Checks.jointBad C (holder R.acting) (holder R.checking)) *
      (R.harmMass - R.lostMass) < R.delayMass) : ¬ C.Superior l' l := by
  refine R.toRemedy.not_superior_of_lt ?_
  have hZ := Checks.total_pos (C := C) ha
  have h := R.gain_sub_burden ha hc
  have : Checks.total C * ((Checks.badChance C (holder R.acting) -
      Checks.jointBad C (holder R.acting) (holder R.checking)) * (R.harmMass - R.lostMass) - R.delayMass) < 0 :=
    mul_neg_of_pos_of_neg hZ (by linarith)
  linarith

/-- **No veto over ordinary laws** (002.52(a), with Article 60(1)). For a class of laws whose wrongful passage costs as
much as their wrongful rejection (`H̄ = L̄`, the ordinary laws of Article 60(1)), a second chamber, or any other veto
with obstruction counted, that delays at all (`D̄ > 0`) is never superior, and the utilitarian chooser strictly
prefers to do without it. The same holds for a mutual veto between an executive and a legislature over ordinary
business. -/
theorem equal_stakes_not_superior (ha : W.actor (holder R.acting)) (hc : W.actor (holder R.checking))
    (hHL : R.harmMass = R.lostMass) (hD : 0 < R.delayMass) : ¬ C.Superior l' l ∧
      ∀ᶠ T in Filter.atTop, C.value T id l' < C.value T id l := by
  refine ⟨R.not_superior_of_lt ha hc (by rw [hHL, sub_self, mul_zero]; exact hD), ?_⟩
  filter_upwards [R.eventually_affected] with T hT
  have h := R.value_id_sub ha hc hT
  rw [hHL, sub_self, mul_zero, zero_sub] at h
  have hZ := Checks.total_pos (C := C) ha
  nlinarith

/-- **A second chamber worth its cost, with progressive cost, is superior** (every chooser weakly, the utilitarian
strictly): `Checks.Remedy.superior` for the second chamber. -/
theorem superior (hp : R.Progressive) (hw : R.Worth) : C.Superior l' l :=
  R.toRemedy.superior hp hw

/-- **A justified law has a second chamber wherever one would be worth it** (every chooser, with progressive cost):
if the law with the second chamber is feasible, the law without it is not justified. -/
theorem not_justified (hl' : l' ∈ C.feasible) (hp : R.Progressive) (hw : R.Worth) : ¬ C.Justified l :=
  fun hj => hj.2 l' hl' (R.superior hp hw)

/-- **Chambers selected alike prevent nothing.** If the second chamber's holder is bad in exactly the states in which
the first chamber's is (both chosen the same way, by the same electorate at the same time, or under common control),
the second chamber never stops a bad bill: it only costs, every chooser weakly prefers to go without it, and it is
never superior. -/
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

/-- **Chambers selected alike: the second chamber is never superior.** -/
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

/-! ## Moved here: reviews by holders bad together (from `Lex.HumanRights`) -/

namespace Lex.Checks

open Finset
open Contract (prefers_of_le not_superior_of_le not_justified_of_better)
variable {W : World} {C : Contract W} {holder : C.Office → W.Being} {l l' : C.Law}

/-- A review by a holder bad together with the reviewed one prevents nothing, in any state, for any being. -/
theorem within_prevented_zero (R : Remedy C holder l l')
    (h : Contract.BadTogether C (holder R.acting) (holder R.checking)) (s : C.State) (b : W.Being) :
    R.prevented s b = 0 := by
  unfold Remedy.prevented
  rw [ite_eq_right]
  rintro ⟨h1, h2⟩
  exact h2 (h s h1)

/-- **A review within the polity prevents nothing**: its expected gain behind the veil is zero. -/
theorem within_gain_zero (R : Remedy C holder l l')
    (h : Contract.BadTogether C (holder R.acting) (holder R.checking)) : R.gain = 0 := by
  unfold Remedy.gain
  exact Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun b _ => by
    rw [within_prevented_zero R h s b, mul_zero]

/-- Under such a review every being is at most as well off as without it, in every state: it adds only its cost. -/
theorem within_welfare_le (R : Remedy C holder l l')
    (h : Contract.BadTogether C (holder R.acting) (holder R.checking)) (s : C.State) (b : W.Being) :
    C.welfare l' s b ≤ C.welfare l s b := by
  rw [R.welfare_eq', within_prevented_zero R h s b]
  linarith [R.cost_nonneg s b]

/-- **Every chooser weakly prefers no review to a review by the government's own court.** -/
theorem within_prefers_none (R : Remedy C holder l l')
    (h : Contract.BadTogether C (holder R.acting) (holder R.checking)) : C.Prefers l l' :=
  prefers_of_le (within_welfare_le R h)

/-- **A review by the government's own court is never superior** to no review. -/
theorem within_not_superior (R : Remedy C holder l l')
    (h : Contract.BadTogether C (holder R.acting) (holder R.checking)) : ¬ C.Superior l' l :=
  not_superior_of_le (within_welfare_le R h)

/-- **With any cost, it is rejected (every chooser).** If it costs some being something in some state, the law without
it is better for some and worse for none, so the law with it is not justified. -/
theorem within_rejected (R : Remedy C holder l l')
    (h : Contract.BadTogether C (holder R.acting) (holder R.checking)) (hl : l ∈ C.feasible)
    (hc : ∃ s b, 0 < R.cost s b) : ¬ C.Justified l' := by
  obtain ⟨s, b, hsb⟩ := hc
  refine not_justified_of_better hl (within_welfare_le R h) ⟨s, b, ?_⟩
  rw [R.welfare_eq', within_prevented_zero R h s b]
  linarith

end Lex.Checks
