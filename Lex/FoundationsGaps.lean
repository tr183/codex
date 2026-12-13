/-
Lex.FoundationsGaps: three small theorems asked for by an outside review of the foundations (13 December 2026; Volume 01
Part II.B).

`Subsidiarity.containment_neutral` shows that containing a bad holder's harm to its own unit does not move the veil
by itself: each being faces the same chance of a bad holder (G2) at every level. Two mechanisms the text named as not
yet derived do move it, with no premise that harm grows with reach and no convex systemic damage:

1. **Exit** (`exit_prefers`, `exit_superior`). Under the local law a being whose unit holder is bad may lose less than
   the harm `h` (it leaves at a cost below `h`, where leaving is possible); the central holder cannot be escaped. Then
   every chooser weakly prefers the local law, over every horizon, and the utilitarian strictly where in some state
   some being under a bad holder does leave for less.
2. **Risk-sharing between units** (`pool_eq`, `pool_prefers`, `pool_superior`). Under the local law with a pool, each
   being bears the average over the units of the harm their holders do, its own harm `h b` times the share of bad
   holders. By Jensen every chooser weakly prefers it to the central law; a strictly concave chooser (`φexp`) strictly,
   where in some state some holders are bad and some are not.
3. **Equal rights with a costly rotation** (`rotation_dominated`, `rotation_cautious`, `rotation_split`,
   `rotation_every_iff`). Two positions of equal chance; the fixed assignment gives `X ≥ Y`, a rotation gives each
   `(X + Y)/2 - k`, with switching loss `k`. Every chooser weakly prefers the rotation exactly when `k ≤ 0`
   (`rotation_every_iff`); for `k > (X - Y)/2` every chooser weakly prefers the fixed assignment, the utilitarian
   strictly (`rotation_dominated`); for `0 < k < (X - Y)/2` the utilitarian prefers the fixed assignment and the
   cautious chooser `min (·, (X + Y)/2 - k)` the rotation (`rotation_split`): the veil splits, so equal rights by
   rotation are not derived there (the TIE-BREAK of Art. 63(1) step 4 decides).

Results 1 and 2 are stated for the core's `Contract.Prefers`/`Superior` (the uniform order) through
`Prefers.of_forall`; result 3 is about real numbers. Imports Lex.ContinuumExistence (for `φexp`), which imports only
Lex.Axioms.
-/
import Lex.ContinuumExistence

open Finset Filter

namespace Lex.FoundationsGaps

open Classical

variable {W : World} {C : Contract W}

/-- Splitting `φ` over a bad/good indicator. -/
theorem sum_phi_ite (φ : ℝ → ℝ) (x : W.Being) (v H : ℝ) :
    ∑ s ∈ C.states, C.prob s * φ (v - if C.bad s x then H else 0) =
      ∑ s ∈ C.states, C.prob s * (if C.bad s x then φ (v - H) else φ (v - 0)) :=
  Finset.sum_congr rfl fun s _ => by split_ifs <;> rfl

/-- **The central law, as each being expects it, is the local law without exit or pool** (G2: every actor has the
same chance of being bad). -/
theorem central_eq_local {holder ch : W.Being} (hh : W.actor holder) (hch : W.actor ch) (φ : ℝ → ℝ) (v H : ℝ) :
    ∑ s ∈ C.states, C.prob s * φ (v - if C.bad s ch then H else 0) =
      ∑ s ∈ C.states, C.prob s * φ (v - if C.bad s holder then H else 0) := by
  rw [sum_phi_ite, sum_phi_ite, Contract.same_chance hch hh]

/-! ## 1. Exit -/

/-- **Exit makes the local law weakly preferred (every chooser).** Under the central law `lcen` every being `b` loses
`h b` when the central holder `ch` is bad; under the local law `lloc` it loses `x s b ≤ h b` when its unit's holder is
bad (the cost of leaving where it can leave, `h b` where it cannot). All holders are actors. Then every chooser weakly
prefers `lloc` at every horizon. -/
theorem exit_prefers {lcen lloc : C.Law} {holder : W.Being → W.Being} {ch : W.Being} {w h : W.Being → ℝ}
    {x : C.State → W.Being → ℝ} (hact : ∀ b, W.actor (holder b)) (hch : W.actor ch)
    (hwc : ∀ s b, C.welfare lcen s b = w b - if C.bad s ch then h b else 0)
    (hwl : ∀ s b, C.welfare lloc s b = w b - if C.bad s (holder b) then x s b else 0)
    (hx : ∀ s b, x s b ≤ h b) : C.Prefers lloc lcen := by
  refine Contract.Prefers.of_forall fun T φ hφ => ?_
  rw [Contract.value_eq, Contract.value_eq]
  refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (C.chance_pos b).le
  unfold Contract.expect
  simp only [hwc, hwl]
  rw [central_eq_local (hact b) hch]
  refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hφ.1 ?_) (C.prob_pos s).le
  split_ifs
  · linarith [hx s b]
  · exact le_rfl

/-- **Exit makes the local law superior (every chooser weakly, the utilitarian strictly)**: as in `exit_prefers`, where
in some state `s₀` some being `b₀` under a bad holder loses strictly less than the harm (it leaves for less). No premise
that harm grows with reach, and no systemic damage. -/
theorem exit_superior {lcen lloc : C.Law} {holder : W.Being → W.Being} {ch : W.Being} {w h : W.Being → ℝ}
    {x : C.State → W.Being → ℝ} (hact : ∀ b, W.actor (holder b)) (hch : W.actor ch)
    (hwc : ∀ s b, C.welfare lcen s b = w b - if C.bad s ch then h b else 0)
    (hwl : ∀ s b, C.welfare lloc s b = w b - if C.bad s (holder b) then x s b else 0)
    (hx : ∀ s b, x s b ≤ h b) (hexit : ∃ s₀ b₀, C.bad s₀ (holder b₀) ∧ x s₀ b₀ < h b₀) :
    C.Superior lloc lcen := by
  refine ⟨exit_prefers hact hch hwc hwl hx, id, chooser_id, ?_⟩
  obtain ⟨s₀, b₀, hbad, hlt⟩ := hexit
  refine eventually_atTop.2 ⟨W.gen b₀, fun T hT => ?_⟩
  rw [Contract.value_eq, Contract.value_eq]
  have hle : ∀ b, Contract.expect C id lcen b ≤ Contract.expect C id lloc b := fun b => by
    unfold Contract.expect
    simp only [hwc, hwl]
    rw [central_eq_local (hact b) hch]
    refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (C.prob_pos s).le
    simp only [id]
    split_ifs
    · linarith [hx s b]
    · exact le_rfl
  have hlt₀ : Contract.expect C id lcen b₀ < Contract.expect C id lloc b₀ := by
    unfold Contract.expect
    simp only [hwc, hwl]
    rw [central_eq_local (hact b₀) hch]
    refine Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left ?_ (C.prob_pos s).le)
      ⟨s₀, C.mem_states s₀, mul_lt_mul_of_pos_left ?_ (C.prob_pos s₀)⟩
    · simp only [id]
      split_ifs
      · linarith [hx s b₀]
      · exact le_rfl
    · simp only [id, hbad, ↓reduceIte]
      linarith
  exact Finset.sum_lt_sum (fun b _ => mul_le_mul_of_nonneg_left (hle b) (C.chance_pos b).le)
    ⟨b₀, W.mem_upto.2 hT, mul_lt_mul_of_pos_left hlt₀ (C.chance_pos b₀)⟩

/-! ## 2. Risk-sharing between units -/

/-- **The pooled loss.** Averaging over the units `U` the being's outcome under each unit's holder is bearing its harm
`H` times the share of units whose holder is bad. -/
theorem pool_eq {ι : Type*} (U : Finset ι) (hU : U.Nonempty) (hu : ι → W.Being) (s : C.State) (v H : ℝ) :
    ∑ u ∈ U, (U.card : ℝ)⁻¹ * (v - if C.bad s (hu u) then H else 0) =
      v - H * ((U.filter fun u => C.bad s (hu u)).card / U.card) := by
  have hc : (U.card : ℝ) ≠ 0 := by exact_mod_cast hU.card_pos.ne'
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_ite, Finset.sum_const,
    Finset.sum_const_zero, nsmul_eq_mul]
  field_simp
  ring

/-- Each being's expectation under the central law is the average over units of its expectation under each unit's
holder (G2), written state by state. -/
theorem central_avg {ι : Type*} {U : Finset ι} (hU : U.Nonempty) {hu : ι → W.Being} {ch : W.Being}
    (hact : ∀ u, W.actor (hu u)) (hch : W.actor ch) (φ : ℝ → ℝ) (v H : ℝ) :
    ∑ s ∈ C.states, C.prob s * φ (v - if C.bad s ch then H else 0) =
      ∑ s ∈ C.states, C.prob s * ∑ u ∈ U, (U.card : ℝ)⁻¹ * φ (v - if C.bad s (hu u) then H else 0) := by
  have hc : (U.card : ℝ) ≠ 0 := by exact_mod_cast hU.card_pos.ne'
  set E := ∑ s ∈ C.states, C.prob s * φ (v - if C.bad s ch then H else 0)
  calc E = ∑ u ∈ U, (U.card : ℝ)⁻¹ * E := by
        rw [← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc, one_mul]
    _ = ∑ u ∈ U, (U.card : ℝ)⁻¹ * ∑ s ∈ C.states, C.prob s * φ (v - if C.bad s (hu u) then H else 0) :=
        Finset.sum_congr rfl fun u _ => by rw [show E = _ from central_eq_local (hact u) hch φ v H]
    _ = _ := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun u _ => by ring

theorem avg_weights {ι : Type*} {U : Finset ι} (hU : U.Nonempty) : ∑ _u ∈ U, (U.card : ℝ)⁻¹ = 1 := by
  have hc : (U.card : ℝ) ≠ 0 := by exact_mod_cast hU.card_pos.ne'
  rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc]

/-- **A pool across units is weakly preferred to the central law (every chooser).** Under `lpool` every being bears
the average over the units `U` of the outcome it would have under each unit's holder (`pool_eq`: its harm times the
share of bad holders); under `lcen` it bears its harm when the central holder is bad. All holders are actors. -/
theorem pool_prefers {ι : Type*} {U : Finset ι} (hU : U.Nonempty) {hu : ι → W.Being} {ch : W.Being}
    {lcen lpool : C.Law} {w h : W.Being → ℝ} (hact : ∀ u, W.actor (hu u)) (hch : W.actor ch)
    (hwc : ∀ s b, C.welfare lcen s b = w b - if C.bad s ch then h b else 0)
    (hwp : ∀ s b, C.welfare lpool s b = ∑ u ∈ U, (U.card : ℝ)⁻¹ * (w b - if C.bad s (hu u) then h b else 0)) :
    C.Prefers lpool lcen := by
  refine Contract.Prefers.of_forall fun T φ hφ => ?_
  rw [Contract.value_eq, Contract.value_eq]
  refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (C.chance_pos b).le
  unfold Contract.expect
  simp only [hwc, hwp]
  rw [central_avg hU hact hch]
  refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (C.prob_pos s).le
  have := hφ.2.le_map_sum (t := U) (w := fun _ => (U.card : ℝ)⁻¹)
    (p := fun u => w b - if C.bad s (hu u) then h b else 0) (fun _ _ => by positivity) (avg_weights hU)
    (fun _ _ => Set.mem_univ _)
  simpa only [smul_eq_mul] using this

/-- **A pool across units is superior to the central law (every chooser weakly, a strictly concave chooser
strictly)**: as in `pool_prefers`, where every being's harm is positive and in some state some unit holders are bad and
some are not (`hmix`). -/
theorem pool_superior {ι : Type*} {U : Finset ι} (hU : U.Nonempty) {hu : ι → W.Being} {ch : W.Being}
    {lcen lpool : C.Law} {w h : W.Being → ℝ} (hact : ∀ u, W.actor (hu u)) (hch : W.actor ch)
    (hwc : ∀ s b, C.welfare lcen s b = w b - if C.bad s ch then h b else 0)
    (hwp : ∀ s b, C.welfare lpool s b = ∑ u ∈ U, (U.card : ℝ)⁻¹ * (w b - if C.bad s (hu u) then h b else 0))
    (hh : ∀ b, 0 < h b) (hmix : ∃ s, ∃ u ∈ U, ∃ u' ∈ U, C.bad s (hu u) ∧ ¬ C.bad s (hu u')) :
    C.Superior lpool lcen := by
  refine ⟨pool_prefers hU hact hch hwc hwp, ContinuumExistence.φexp, ContinuumExistence.φexp_chooser, ?_⟩
  obtain ⟨s₀, u, hu₁, u', hu₂, hb, hnb⟩ := hmix
  have hpos : ∀ x ∈ U, (0 : ℝ) < (U.card : ℝ)⁻¹ := fun _ _ => by
    have : (0 : ℝ) < U.card := by exact_mod_cast hU.card_pos
    positivity
  have hstep : ∀ b s, ∑ u ∈ U, (U.card : ℝ)⁻¹ * ContinuumExistence.φexp (w b - if C.bad s (hu u) then h b else 0) ≤
      ContinuumExistence.φexp (∑ u ∈ U, (U.card : ℝ)⁻¹ * (w b - if C.bad s (hu u) then h b else 0)) := fun b s => by
    have := ContinuumExistence.φexp_chooser.2.le_map_sum (t := U) (w := fun _ => (U.card : ℝ)⁻¹)
      (p := fun u => w b - if C.bad s (hu u) then h b else 0) (fun x hx => (hpos x hx).le) (avg_weights hU)
      (fun _ _ => Set.mem_univ _)
    simpa only [smul_eq_mul] using this
  have hlt : ∀ b, Contract.expect C ContinuumExistence.φexp lcen b <
      Contract.expect C ContinuumExistence.φexp lpool b := fun b => by
    unfold Contract.expect
    simp only [hwc, hwp]
    rw [central_avg hU hact hch]
    refine Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left (hstep b s) (C.prob_pos s).le)
      ⟨s₀, C.mem_states s₀, mul_lt_mul_of_pos_left ?_ (C.prob_pos s₀)⟩
    have := (ContinuumExistence.φexp_strictConcave.lt_map_sum_iff_of_pos (t := U) (w := fun _ => (U.card : ℝ)⁻¹)
      (p := fun u => w b - if C.bad s₀ (hu u) then h b else 0) hpos (avg_weights hU)
      (fun _ _ => Set.mem_univ _)).2 ⟨u, hu₁, u', hu₂, by simp only [hb, hnb, ↓reduceIte]; linarith [hh b]⟩
    simpa only [smul_eq_mul] using this
  refine eventually_atTop.2 ⟨W.gen ch, fun T hT => ?_⟩
  rw [Contract.value_eq, Contract.value_eq]
  exact Finset.sum_lt_sum (fun b _ => mul_le_mul_of_nonneg_left (hlt b).le (C.chance_pos b).le)
    ⟨ch, W.mem_upto.2 hT, mul_lt_mul_of_pos_left (hlt ch) (C.chance_pos ch)⟩

/-! ## 3. Equal rights with a costly rotation

Two positions of equal chance. The fixed assignment gives `X` to one and `Y` to the other (`Y ≤ X`); a rotation gives
each `(X + Y)/2 - k`, `k` the switching loss. A chooser `φ` weakly prefers the rotation when
`φ X + φ Y ≤ 2 φ ((X + Y)/2 - k)`. -/

/-- **Every chooser weakly prefers the rotation exactly when it loses nothing** (`k ≤ 0`): the utilitarian needs
`k ≤ 0`; with it, Jensen and monotonicity give every chooser. -/
theorem rotation_every_iff {X Y k : ℝ} :
    (∀ φ : ℝ → ℝ, Chooser φ → φ X + φ Y ≤ 2 * φ ((X + Y) / 2 - k)) ↔ k ≤ 0 := by
  constructor
  · intro h
    have := h id chooser_id
    simp only [id] at this
    linarith
  · intro hk φ hφ
    have hJ : (1 / 2 : ℝ) * φ X + (1 / 2) * φ Y ≤ φ ((1 / 2) * X + (1 / 2) * Y) := by
      have := hφ.2.2 (Set.mem_univ X) (Set.mem_univ Y) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simpa only [smul_eq_mul] using this
    have hm : φ ((1 / 2) * X + (1 / 2) * Y) ≤ φ ((X + Y) / 2 - k) := hφ.1 (by linarith)
    linarith

/-- **A rotation costing more than half the gap is dominated**: for `k > (X - Y)/2` the rotation gives each position
less than `Y`; every chooser weakly prefers the fixed assignment and the utilitarian strictly. -/
theorem rotation_dominated {X Y k : ℝ} (hXY : Y ≤ X) (hk : (X - Y) / 2 < k) :
    (∀ φ : ℝ → ℝ, Chooser φ → 2 * φ ((X + Y) / 2 - k) ≤ φ X + φ Y) ∧ 2 * ((X + Y) / 2 - k) < X + Y := by
  refine ⟨fun φ hφ => ?_, by linarith⟩
  have h1 : φ ((X + Y) / 2 - k) ≤ φ Y := hφ.1 (by linarith)
  have h2 : φ Y ≤ φ X := hφ.1 hXY
  linarith

/-- **The cautious chooser prefers a rotation costing less than half the gap.** For `k ≤ (X - Y)/2` the chooser
`min (·, r)`, `r = (X + Y)/2 - k`, weakly prefers the rotation, strictly when `k < (X - Y)/2`. -/
theorem rotation_cautious {X Y k : ℝ} (hk : k ≤ (X - Y) / 2) (hk0 : 0 ≤ k) :
    min X ((X + Y) / 2 - k) + min Y ((X + Y) / 2 - k) ≤ 2 * min ((X + Y) / 2 - k) ((X + Y) / 2 - k) ∧
    (k < (X - Y) / 2 →
      min X ((X + Y) / 2 - k) + min Y ((X + Y) / 2 - k) < 2 * min ((X + Y) / 2 - k) ((X + Y) / 2 - k)) := by
  rw [min_self, min_eq_right (by linarith : (X + Y) / 2 - k ≤ X), min_eq_left (by linarith : Y ≤ (X + Y) / 2 - k)]
  exact ⟨by linarith, fun h => by linarith⟩

/-- **The veil splits on a rotation costing less than half the gap**: for `0 < k < (X - Y)/2` the utilitarian
strictly prefers the fixed assignment and the cautious chooser `min (·, (X + Y)/2 - k)` strictly prefers the rotation.
Neither is superior: equal rights by rotation are not derived there. -/
theorem rotation_split {X Y k : ℝ} (hk0 : 0 < k) (hk : k < (X - Y) / 2) :
    2 * ((X + Y) / 2 - k) < X + Y ∧
      min X ((X + Y) / 2 - k) + min Y ((X + Y) / 2 - k) < 2 * min ((X + Y) / 2 - k) ((X + Y) / 2 - k) :=
  ⟨by linarith, (rotation_cautious hk.le hk0.le).2 hk⟩

end Lex.FoundationsGaps
