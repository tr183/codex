import Lex.Criminal
import Lex.Evidence

open Finset

namespace Lex.StandardsBurdens

open Contract (superior_irrefl superior_asymm)

section Deterrence

variable {W : World} {C : Contract W} {R : Type} (D : Criminal.DeterCase C R)

open Classical in

noncomputable def pCommit (r : R) : ℝ := ∑ s ∈ C.states, if D.commits r s then C.prob s else 0

noncomputable def lossA (φ : ℝ → ℝ) : ℝ := φ D.wA - φ (D.wA - D.pen)

noncomputable def lossV (φ : ℝ → ℝ) : ℝ := φ D.wV - φ (D.wV - D.harm)

open Classical in

theorem outside (r r' : R) : ∀ s b, b ∉ ({D.offender, D.victim} : Finset W.Being) →
    C.welfare (D.law r) s b = C.welfare (D.law r') s b := by
  intro s b hb
  simp only [mem_insert, mem_singleton, not_or] at hb
  rw [D.welfare_other r s b hb.1 hb.2, D.welfare_other r' s b hb.1 hb.2]

open Classical in

theorem delta_eq (φ : ℝ → ℝ) (r r' : R) :
    Contract.delta C {D.offender, D.victim} φ (D.law r) (D.law r') =
      C.chance D.victim * lossV D φ * (pCommit D r' - pCommit D r) -
        C.chance D.offender * lossA D φ * (D.pConv r - D.pConv r') := by
  classical
  have e1 : pCommit D r' - pCommit D r =
      ∑ s ∈ C.states, ((if D.commits r' s then C.prob s else 0) - if D.commits r s then C.prob s else 0) := by
    unfold pCommit; rw [sum_sub_distrib]
  have e2 : D.pConv r - D.pConv r' =
      ∑ s ∈ C.states, ((if D.convicted r s then C.prob s else 0) - if D.convicted r' s then C.prob s else 0) := by
    unfold Criminal.DeterCase.pConv; rw [sum_sub_distrib]
  rw [e1, e2, mul_sum, mul_sum, ← sum_sub_distrib]
  unfold Contract.delta
  refine sum_congr rfl fun s _ => ?_
  rw [sum_pair D.offender_ne_victim, D.welfare_offender, D.welfare_offender, D.welfare_victim,
    D.welfare_victim]
  unfold lossA lossV
  by_cases h1 : D.convicted r s <;> by_cases h2 : D.convicted r' s <;> by_cases h3 : D.commits r s <;>
    by_cases h4 : D.commits r' s <;> simp [h1, h2, h3, h4] <;> ring

structure SanctionSevere : Prop where
  start : D.wA ≤ D.wV
  finish : D.wA - D.pen ≤ D.wV - D.harm

theorem lossA_nonneg {φ : ℝ → ℝ} (hφ : Chooser φ) : 0 ≤ lossA D φ :=
  sub_nonneg.2 (hφ.1 (by linarith [D.pen_pos]))

theorem lossV_nonneg {φ : ℝ → ℝ} (hφ : Chooser φ) : 0 ≤ lossV D φ :=
  sub_nonneg.2 (hφ.1 (by linarith [D.harm_pos]))

theorem lossA_id : lossA D id = D.pen := by simp [lossA]

theorem lossV_id : lossV D id = D.harm := by simp [lossV]

theorem floor (hS : SanctionSevere D) {r r' : R} (hc : D.pConv r' ≤ D.pConv r)
    (hu : C.chance D.victim * D.harm * (pCommit D r' - pCommit D r) <
      C.chance D.offender * D.pen * (D.pConv r - D.pConv r')) :
    C.Superior (D.law r') (D.law r) := by
  have hχA := C.chance_pos D.offender
  have hχV := C.chance_pos D.victim
  have hΔ : 0 ≤ D.pConv r - D.pConv r' := sub_nonneg.2 hc
  refine Contract.superior_of_delta _ (outside D r' r) (fun φ hφ => ?_) ?_
  · rw [delta_eq]
    have hch : D.pen * lossV D φ ≤ D.harm * lossA D φ :=
      DueProcess.chord_le hφ D.pen_pos D.harm_pos hS.finish hS.start
    have hLA := lossA_nonneg D hφ
    have hLV := lossV_nonneg D hφ
    have key : C.chance D.victim * lossV D φ * (pCommit D r' - pCommit D r) ≤
        C.chance D.offender * lossA D φ * (D.pConv r - D.pConv r') := by
      rcases le_or_gt (pCommit D r' - pCommit D r) 0 with hK | hK
      · have h1 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hχV.le hLV) hK
        have h2 := mul_nonneg (mul_nonneg hχA.le hLA) hΔ
        linarith
      · have h1 := mul_le_mul_of_nonneg_left hch (mul_nonneg hχV.le hK.le)
        have h2 := mul_le_mul_of_nonneg_left hu.le hLA
        have h3 : D.pen * (C.chance D.victim * lossV D φ * (pCommit D r' - pCommit D r)) ≤
            D.pen * (C.chance D.offender * lossA D φ * (D.pConv r - D.pConv r')) := by
          nlinarith
        exact le_of_mul_le_mul_left h3 D.pen_pos
    nlinarith
  · rw [delta_eq, lossA_id, lossV_id]
    nlinarith

theorem floor_not_justified (hS : SanctionSevere D) {r r' : R} (hc : D.pConv r' ≤ D.pConv r)
    (hu : C.chance D.victim * D.harm * (pCommit D r' - pCommit D r) <
      C.chance D.offender * D.pen * (D.pConv r - D.pConv r')) :
    ¬ C.Justified (D.law r) :=
  fun hj => hj.2 _ (D.law_feasible r') (floor D hS hc hu)

theorem ceiling (hS : D.HarmSevere) {r r' : R} (hc : D.pConv r' ≤ D.pConv r)
    (hu : C.chance D.offender * D.pen * (D.pConv r - D.pConv r') <
      C.chance D.victim * D.harm * (pCommit D r' - pCommit D r)) :
    C.Superior (D.law r) (D.law r') := by
  have hχA := C.chance_pos D.offender
  have hχV := C.chance_pos D.victim
  have hΔ : 0 ≤ D.pConv r - D.pConv r' := sub_nonneg.2 hc
  have hK : 0 < pCommit D r' - pCommit D r := by
    have := mul_nonneg (mul_nonneg hχA.le D.pen_pos.le) hΔ
    have h2 : 0 < C.chance D.victim * D.harm * (pCommit D r' - pCommit D r) := by linarith
    exact (pos_iff_pos_of_mul_pos h2).1 (mul_pos hχV D.harm_pos)
  refine Contract.superior_of_delta _ (outside D r r') (fun φ hφ => ?_) ?_
  · rw [delta_eq]
    have hch : D.harm * lossA D φ ≤ D.pen * lossV D φ :=
      DueProcess.chord_le hφ D.harm_pos D.pen_pos hS.finish hS.start
    have hLA := lossA_nonneg D hφ
    have hLV := lossV_nonneg D hφ
    have h1 := mul_le_mul_of_nonneg_left hch (mul_nonneg hχA.le hΔ)
    have h2 := mul_le_mul_of_nonneg_left hu.le hLV
    have h3 : D.harm * (C.chance D.offender * lossA D φ * (D.pConv r - D.pConv r')) ≤
        D.harm * (C.chance D.victim * lossV D φ * (pCommit D r' - pCommit D r)) := by
      nlinarith
    have := le_of_mul_le_mul_left h3 D.harm_pos
    linarith
  · rw [delta_eq, lossA_id, lossV_id]
    linarith

theorem ceiling_not_justified (hS : D.HarmSevere) {r r' : R} (hc : D.pConv r' ≤ D.pConv r)
    (hu : C.chance D.offender * D.pen * (D.pConv r - D.pConv r') <
      C.chance D.victim * D.harm * (pCommit D r' - pCommit D r)) :
    ¬ C.Justified (D.law r') :=
  fun hj => hj.2 _ (D.law_feasible r) (ceiling D hS hc hu)

end Deterrence

theorem floor_model (P : Criminal.DM) (kd : Fin 2 → Kind) (hna : ∀ b, kd b ≠ .animal) (hgp : P.gain ≤ P.pen)
    (hhp : P.harm ≤ P.pen) (hnp : P.harm * P.σ < P.pen * P.ρ) :
    (P.contract kd hna).Superior (∅ : Finset Bool) ({true} : Finset Bool) := by
  have hd : P.deters {true} := P.deters_true_iff.2 hgp
  have hn := P.not_deters_empty
  have hS : SanctionSevere (P.case kd hna) :=
    ⟨le_rfl, by show (0 : ℝ) - P.pen ≤ 0 - P.harm; linarith⟩
  have c1 : (P.case kd hna).pConv {true} = P.ρ := P.pConv_true kd hna hgp
  have c0 : (P.case kd hna).pConv ∅ = 0 := by
    simp [Criminal.DeterCase.pConv, Criminal.DM.case]
  have k1 : pCommit (P.case kd hna) {true} = P.ρ := by
    simp [pCommit, Criminal.DM.case, Fintype.sum_prod_type, Criminal.DM.cm, hd, Criminal.DM.q]
  have k0 : pCommit (P.case kd hna) ∅ = P.σ + P.ρ := by
    simp [pCommit, Criminal.DM.case, Fintype.sum_prod_type, Criminal.DM.cm, hn, Criminal.DM.q]
  have h := floor (P.case kd hna) hS (r := ({true} : Finset Bool)) (r' := (∅ : Finset Bool))
    (by rw [c1, c0]; exact P.ρ_pos.le)
    (by
      rw [c1, c0, k1, k0]
      show 1 * P.harm * (P.σ + P.ρ - P.ρ) < 1 * P.pen * (P.ρ - 0)
      linarith)
  exact h

section Fine

variable {W : World}

open Classical in

structure FineCase (C : Contract W) where
  offender : W.Being
  victim : W.Being
  ne : offender ≠ victim
  law : ℝ → C.Law
  least : ℝ
  wealth : ℝ
  law_feasible : ∀ F, least ≤ F → F ≤ wealth → law F ∈ C.feasible
  w : ℝ
  harm : ℝ
  harm_pos : 0 < harm
  commits : C.State → Prop
  convicted : C.State → Prop
  chance_eq : C.chance offender = C.chance victim
  welfare_offender : ∀ F, least ≤ F → F ≤ wealth → ∀ s,
    C.welfare (law F) s offender = w - if convicted s then F else 0
  welfare_victim : ∀ F, least ≤ F → F ≤ wealth → ∀ s, C.welfare (law F) s victim =
    w - (if commits s then harm else 0) + if commits s ∧ convicted s then min F (harm / 2) else 0
  welfare_other : ∀ F F' s b, b ≠ offender → b ≠ victim → C.welfare (law F) s b = C.welfare (law F') s b

namespace FineCase

variable {C : Contract W} (P : FineCase C)

noncomputable def raised : ℝ := min P.wealth (P.harm / 2)

open Classical in

theorem outside (F F' : ℝ) : ∀ s b, b ∉ ({P.offender, P.victim} : Finset W.Being) →
    C.welfare (P.law F) s b = C.welfare (P.law F') s b := by
  intro s b hb
  simp only [mem_insert, mem_singleton, not_or] at hb
  exact P.welfare_other F F' s b hb.1 hb.2

open Classical in

theorem delta_pos {φ : ℝ → ℝ} {F F' : ℝ}
    (hO : ∀ s, φ (C.welfare (P.law F') s P.offender) ≤ φ (C.welfare (P.law F) s P.offender))
    (hV : ∀ s, φ (C.welfare (P.law F') s P.victim) ≤ φ (C.welfare (P.law F) s P.victim))
    (hs : ∃ s, φ (C.welfare (P.law F') s P.offender) < φ (C.welfare (P.law F) s P.offender) ∨
      φ (C.welfare (P.law F') s P.victim) < φ (C.welfare (P.law F) s P.victim)) :
    0 < Contract.delta C {P.offender, P.victim} φ (P.law F) (P.law F') := by
  unfold Contract.delta
  have hterm : ∀ s, 0 ≤ ∑ b ∈ ({P.offender, P.victim} : Finset W.Being),
      C.prob s * C.chance b * (φ (C.welfare (P.law F) s b) - φ (C.welfare (P.law F') s b)) := by
    intro s
    rw [sum_pair P.ne]
    have a1 := mul_nonneg (Contract.weight_pos s P.offender).le (sub_nonneg.2 (hO s))
    have a2 := mul_nonneg (Contract.weight_pos s P.victim).le (sub_nonneg.2 (hV s))
    linarith
  obtain ⟨s₀, h₀⟩ := hs
  refine sum_pos' (fun s _ => hterm s) ⟨s₀, C.mem_states s₀, ?_⟩
  rw [sum_pair P.ne]
  have a1 := mul_nonneg (Contract.weight_pos s₀ P.offender).le (sub_nonneg.2 (hO s₀))
  have a2 := mul_nonneg (Contract.weight_pos s₀ P.victim).le (sub_nonneg.2 (hV s₀))
  rcases h₀ with h | h
  · have := mul_pos (Contract.weight_pos s₀ P.offender) (sub_pos.2 h)
    linarith
  · have := mul_pos (Contract.weight_pos s₀ P.victim) (sub_pos.2 h)
    linarith

theorem fine_justified (hall : ∀ l ∈ C.feasible, ∃ F, P.least ≤ F ∧ F ≤ P.wealth ∧ l = P.law F)
    (hlo : P.least ≤ P.raised) (hcc : ∃ s, P.commits s ∧ P.convicted s) :
    C.Justified (P.law P.raised) := by
  have hrw : P.raised ≤ P.wealth := min_le_left _ _
  have hrh : P.raised ≤ P.harm / 2 := min_le_right _ _
  refine ⟨P.law_feasible _ hlo hrw, fun l hl hsup => ?_⟩
  obtain ⟨F', hF'l, hF'w, rfl⟩ := hall l hl
  have hvc : P.w - P.harm + P.raised ≤ P.w - P.raised := by linarith
  have oR := P.welfare_offender _ hlo hrw
  have oF := P.welfare_offender _ hF'l hF'w
  have vR := P.welfare_victim _ hlo hrw
  have vF := P.welfare_victim _ hF'l hF'w
  rcases lt_trichotomy F' P.raised with hlt | heq | hgt
  ·
    refine Contract.not_superior_of_delta _ (P.outside _ _) (chooser_min (P.w - P.raised)) ?_ hsup
    refine P.delta_pos ?_ ?_ ?_
    · intro s
      simp only [oR, oF]
      split_ifs
      · rw [min_self]; exact min_le_right _ _
      · exact le_rfl
    · intro s
      simp only [vR, vF]
      split_ifs with h1 h2 h2
      · rw [min_eq_left hrh, min_eq_left hvc]
        exact (min_le_left _ _).trans (by linarith [min_le_left F' (P.harm / 2)])
      · exact le_rfl
      · exact absurd h2.1 h1
      · exact le_rfl
    · obtain ⟨s, h1, h2⟩ := hcc
      refine ⟨s, Or.inr ?_⟩
      simp only [vR, vF, h1, h2, and_self, ↓reduceIte]
      rw [min_eq_left hrh, min_eq_left hvc]
      exact (min_le_left _ _).trans_lt (by linarith [min_le_left F' (P.harm / 2)])
  · exact superior_irrefl _ (heq ▸ hsup)
  ·
    have hr : P.raised = P.harm / 2 := by
      rcases min_choice P.wealth (P.harm / 2) with h | h
      · exfalso
        have : P.raised = P.wealth := h
        linarith
      · exact h
    refine Contract.not_superior_of_delta _ (P.outside _ _) (chooser_min (P.w - P.raised)) ?_ hsup
    refine P.delta_pos ?_ ?_ ?_
    · intro s
      simp only [oR, oF]
      split_ifs
      · rw [min_self]; exact min_le_right _ _
      · exact le_rfl
    · intro s
      simp only [vR, vF]
      split_ifs with h1 h2 h2
      · rw [min_eq_left hrh, min_eq_right (by linarith : P.harm / 2 ≤ F'), ← hr]
      · exact le_rfl
      · exact absurd h2.1 h1
      · exact le_rfl
    · obtain ⟨s, h1, h2⟩ := hcc
      refine ⟨s, Or.inl ?_⟩
      simp only [oR, oF, h2, ↓reduceIte]
      rw [min_self]
      exact (min_le_left _ _).trans_lt (by linarith)

theorem least_justified (hall : ∀ l ∈ C.feasible, ∃ F, P.least ≤ F ∧ F ≤ P.wealth ∧ l = P.law F)
    (hlw : P.least ≤ P.wealth) (hwc : ∃ s, P.convicted s ∧ ¬ P.commits s) :
    C.Justified (P.law P.least) := by
  classical
  refine ⟨P.law_feasible _ le_rfl hlw, fun l hl hsup => ?_⟩
  obtain ⟨F', hF'l, hF'w, rfl⟩ := hall l hl
  rcases eq_or_lt_of_le hF'l with heq | hlt
  · exact superior_irrefl _ (heq ▸ hsup)
  have oL := P.welfare_offender _ le_rfl hlw
  have oF := P.welfare_offender _ hF'l hF'w
  have vL := P.welfare_victim _ le_rfl hlw
  have vF := P.welfare_victim _ hF'l hF'w
  refine Contract.not_superior_of_delta _ (P.outside _ _) chooser_id ?_ hsup
  unfold Contract.delta
  have hterm : ∀ s, 0 ≤ ∑ b ∈ ({P.offender, P.victim} : Finset W.Being),
      C.prob s * C.chance b * (id (C.welfare (P.law P.least) s b) - id (C.welfare (P.law F') s b)) := by
    intro s
    rw [sum_pair P.ne, ← P.chance_eq]
    simp only [id, oL, oF, vL, vF]
    have hm : min F' (P.harm / 2) - min P.least (P.harm / 2) ≤ F' - P.least := by
      rcases le_total F' (P.harm / 2) with h | h
      · rw [min_eq_left h, min_eq_left (by linarith)]
      · rw [min_eq_right h]
        have := min_le_left P.least (P.harm / 2)
        have := min_le_right P.least (P.harm / 2)
        rcases le_total P.least (P.harm / 2) with h' | h'
        · rw [min_eq_left h']; linarith
        · rw [min_eq_right h']; linarith
    have hm0 : 0 ≤ min F' (P.harm / 2) - min P.least (P.harm / 2) := by
      have := min_le_min_right (P.harm / 2) hlt.le
      linarith
    have hw := Contract.weight_pos s P.offender
    split_ifs with ha hb hc <;> first | nlinarith | (exfalso; tauto)
  obtain ⟨s₀, h1, h2⟩ := hwc
  refine sum_pos' (fun s _ => hterm s) ⟨s₀, C.mem_states s₀, ?_⟩
  rw [sum_pair P.ne]
  simp only [id, oL, oF, vL, vF, h1, h2, ↓reduceIte, and_true]
  have hw := Contract.weight_pos s₀ P.offender
  have hw' := Contract.weight_pos s₀ P.victim
  nlinarith

theorem fine_not_justified_of_full_deterrence (hnone : ∀ s, ¬ (P.commits s ∧ P.convicted s))
    (hwc : ∃ s, P.convicted s ∧ ¬ P.commits s) (hlo : P.least < P.raised) :
    ¬ C.Justified (P.law P.raised) := by
  classical
  intro hj
  have hlw : P.least ≤ P.wealth := hlo.le.trans (min_le_left _ _)
  have oL := P.welfare_offender _ le_rfl hlw
  have oR := P.welfare_offender _ hlo.le (min_le_left _ _)
  have vL := P.welfare_victim _ le_rfl hlw
  have vR := P.welfare_victim _ hlo.le (min_le_left _ _)
  refine hj.2 _ (P.law_feasible _ le_rfl hlw)
    (Contract.superior_of_delta _ (P.outside _ _) (fun φ hφ => ?_) ?_)
  · unfold Contract.delta
    refine sum_nonneg fun s _ => ?_
    rw [sum_pair P.ne]
    simp only [oL, oR, vL, vR, hnone s, ↓reduceIte]
    have h1 : φ (P.w - if P.convicted s then P.raised else 0) ≤
        φ (P.w - if P.convicted s then P.least else 0) := hφ.1 (by split_ifs <;> linarith)
    have a1 := mul_nonneg (Contract.weight_pos s P.offender).le (sub_nonneg.2 h1)
    have a2 : C.prob s * C.chance P.victim * (φ (P.w - (if P.commits s then P.harm else 0) + 0) -
        φ (P.w - (if P.commits s then P.harm else 0) + 0)) = 0 := by ring
    linarith
  · exact P.delta_pos (φ := id)
      (fun s => by simp only [id, oL, oR]; split_ifs <;> linarith)
      (fun s => by simp only [id, vL, vR, hnone s, ↓reduceIte]; exact le_rfl)
      (by
        obtain ⟨s, h1, h2⟩ := hwc
        exact ⟨s, Or.inl (by simp only [id, oL, oR, h1, ↓reduceIte]; linarith)⟩)

end FineCase

end Fine

section Defence

variable {W : World} {C : Contract W}

open Classical in

theorem PV_eq_PN_of_one_aggressor (hE : C.EqualBadChance) (B : Evidence.Burden C) (hc : ∀ s, B.claim s ↔ C.bad s B.defendant)
    (hx : ∀ s, C.bad s B.claimant ↔ ¬ C.bad s B.defendant) (ha : W.actor B.claimant)
    (hd : W.actor B.defendant) : B.PV = B.PN := by
  rw [B.PV_eq_pBad hc]
  have h1 : B.PN = ∑ s ∈ C.states.filter (C.bad · B.claimant), C.prob s := by
    unfold Evidence.Burden.PN
    rw [sum_filter]
    exact sum_congr rfl fun s _ => by
      by_cases h : C.bad s B.defendant
      · have : ¬ C.bad s B.claimant := fun h' => (hx s).1 h' h
        simp [hc s, h, this]
      · have : C.bad s B.claimant := (hx s).2 h
        simp [hc s, h, this]
  rw [h1, hE B.claimant B.defendant ha hd]
  rfl

theorem value_eq_of_balanced (B : Evidence.Burden C) (h : B.PV = B.PN) (φ : ℝ → ℝ) :
    ∀ᶠ T in Filter.atTop, C.value T φ B.onClaimant = C.value T φ B.onDefendant := by
  classical
  exact (Contract.eventually_value_sub _ (fun s b hb => B.outside hb) φ).mono fun T hT => by
    rw [B.delta_eq, h, sub_self, mul_zero] at hT
    linarith

theorem no_burden_of_balanced (B : Evidence.Burden C) (h : B.PV = B.PN) :
    ¬ C.Superior B.onClaimant B.onDefendant ∧ ¬ C.Superior B.onDefendant B.onClaimant := by
  refine ⟨fun ⟨_, φ, _, hlt⟩ => ?_, fun ⟨_, φ, _, hlt⟩ => ?_⟩
  · obtain ⟨T, h1, h2⟩ := ((value_eq_of_balanced B h φ).and hlt).exists
    linarith
  · obtain ⟨T, h1, h2⟩ := ((value_eq_of_balanced B h φ).and hlt).exists
    linarith

theorem both_justified_of_balanced (B : Evidence.Burden C)
    (hfeas : ∀ l ∈ C.feasible, l = B.onClaimant ∨ l = B.onDefendant) (h : B.PV = B.PN) :
    C.Justified B.onClaimant ∧ C.Justified B.onDefendant := by
  have hn := no_burden_of_balanced B h
  refine ⟨⟨B.feasC, fun l hl hs => ?_⟩, ⟨B.feasD, fun l hl hs => ?_⟩⟩
  · rcases hfeas l hl with rfl | rfl
    · exact superior_irrefl _ hs
    · exact hn.2 hs
  · rcases hfeas l hl with rfl | rfl
    · exact hn.1 hs
    · exact superior_irrefl _ hs

variable {E : Type} [DecidableEq E] (T : DueProcess.Trial C E)

theorem balanced_mem_thr_iff [Fintype E] (φ : ℝ → ℝ) {e : E} (hbal : T.pG e = T.pI e) (hpos : 0 < T.pG e) :
    e ∈ T.thr φ ↔ T.cost₁ φ < T.cost₂ φ := by
  unfold DueProcess.Trial.thr
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  unfold DueProcess.Trial.net
  rw [← hbal]
  constructor <;> intro h <;> nlinarith

theorem balanced_acquits (hS : T.Severe) (hc : T.cost₂ id < T.cost₁ id) {r : Finset E}
    (hj : C.Justified (T.law r)) {e : E} (hbal : T.pG e = T.pI e) (hpos : 0 < T.pG e) : e ∉ r := by
  intro he
  have h := T.floor hS hj he
  unfold DueProcess.Trial.net at h
  rw [← hbal] at h
  nlinarith

theorem balanced_convicts (hS : T.VictimSevere) (hc : T.cost₁ id < T.cost₂ id) {r : Finset E}
    (hj : C.Justified (T.law r)) {e : E} (hbal : T.pG e = T.pI e) (hpos : 0 < T.pG e) : e ∈ r :=
  T.ceiling hS hj (by unfold DueProcess.Trial.net; rw [← hbal]; nlinarith)

theorem cost₂_lt_cost₁_id_iff :
    T.cost₂ id < T.cost₁ id ↔ C.chance T.victim * T.harm < 2 * (C.chance T.accused * T.pen) := by
  rw [T.cost₁_id, T.cost₂_id]
  constructor <;> intro h <;> linarith

end Defence

theorem incapacity_standard {cP cE pInc pCap : ℝ} (hP : 0 < cP) (hE : 0 < cE) (hp : 0 < pInc + pCap) :
    0 < cP * pInc - cE * pCap ↔ cE / (cE + cP) < pInc / (pInc + pCap) := by
  rw [← Chooser.posterior_lt_iff (by linarith) hp]
  constructor <;> intro h <;> linarith

theorem incapacity_standard_gt_half_iff {cP cE : ℝ} (hP : 0 < cP) (hE : 0 < cE) :
    1 / 2 < cE / (cE + cP) ↔ cP < cE :=
  Chooser.half_lt_ratio_iff (by linarith)

section BurdenK

variable {W : World}

open Classical in

structure BurdenK (C : Contract W) where
  claim : C.State → Prop
  claimant : W.Being
  defendant : W.Being
  ne : claimant ≠ defendant
  onClaimant : C.Law
  onDefendant : C.Law
  feasC : onClaimant ∈ C.feasible
  feasD : onDefendant ∈ C.feasible
  w : ℝ
  kC : ℝ
  kD : ℝ
  kC_pos : 0 < kC
  kD_pos : 0 < kD
  chance_eq : C.chance claimant = C.chance defendant
  welC_cl : ∀ s, C.welfare onClaimant s claimant = w - if claim s then kC else 0
  welC_df : ∀ s, C.welfare onClaimant s defendant = w
  welD_cl : ∀ s, C.welfare onDefendant s claimant = w
  welD_df : ∀ s, C.welfare onDefendant s defendant = w - if claim s then 0 else kD
  other : ∀ s b, b ≠ claimant → b ≠ defendant → C.welfare onClaimant s b = C.welfare onDefendant s b

namespace BurdenK

variable {C : Contract W} (B : BurdenK C)

open Classical in

noncomputable def PV : ℝ := ∑ s ∈ C.states, if B.claim s then C.prob s else 0

open Classical in

noncomputable def PN : ℝ := ∑ s ∈ C.states, if B.claim s then 0 else C.prob s

theorem PV_nonneg : 0 ≤ B.PV := sum_nonneg fun s _ => by split_ifs; exacts [(C.prob_pos s).le, le_rfl]

theorem PN_nonneg : 0 ≤ B.PN := sum_nonneg fun s _ => by split_ifs; exacts [le_rfl, (C.prob_pos s).le]

open Classical in
theorem outside {s : C.State} {b : W.Being} (hb : b ∉ ({B.claimant, B.defendant} : Finset W.Being)) :
    C.welfare B.onDefendant s b = C.welfare B.onClaimant s b := by
  simp only [mem_insert, mem_singleton, not_or] at hb
  exact (B.other s b hb.1 hb.2).symm

open Classical in

theorem delta_eq (φ : ℝ → ℝ) : Contract.delta C {B.claimant, B.defendant} φ B.onDefendant B.onClaimant =
    C.chance B.claimant * ((φ B.w - φ (B.w - B.kC)) * B.PV - (φ B.w - φ (B.w - B.kD)) * B.PN) := by
  unfold Contract.delta PN PV
  rw [mul_sum, mul_sum, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_pair B.ne, B.welC_cl, B.welC_df, B.welD_cl, B.welD_df, ← B.chance_eq]
  by_cases h : B.claim s <;> simp [h] <;> ring

open Classical in

theorem superior_onDefendant (hk : B.kD ≤ B.kC) (hp : B.PN ≤ B.PV) (hu : B.kD * B.PN < B.kC * B.PV) :
    C.Superior B.onDefendant B.onClaimant := by
  refine Contract.superior_of_delta _ (fun s b hb => B.outside hb) (fun φ hφ => ?_) ?_
  · rw [B.delta_eq]
    have h1 : φ B.w - φ (B.w - B.kD) ≤ φ B.w - φ (B.w - B.kC) := by
      have := hφ.1 (show B.w - B.kC ≤ B.w - B.kD by linarith)
      linarith
    have h0 : 0 ≤ φ B.w - φ (B.w - B.kD) := sub_nonneg.2 (hφ.1 (by linarith [B.kD_pos]))
    have a1 := mul_le_mul_of_nonneg_right h1 B.PN_nonneg
    have a2 := mul_le_mul_of_nonneg_left hp (h0.trans h1)
    exact mul_nonneg (C.chance_pos _).le (by linarith)
  · rw [B.delta_eq]
    simp only [id, sub_sub_cancel]
    exact mul_pos (C.chance_pos _) (by linarith)

open Classical in

theorem util_delta_pos_iff :
    0 < Contract.delta C {B.claimant, B.defendant} id B.onDefendant B.onClaimant ↔ B.kD * B.PN < B.kC * B.PV := by
  rw [B.delta_eq]
  simp only [id, sub_sub_cancel]
  constructor
  · intro h
    have := (pos_iff_pos_of_mul_pos h).1 (C.chance_pos _)
    linarith
  · intro h
    exact mul_pos (C.chance_pos _) (by linarith)

open Classical in

theorem superior_onClaimant (hk : B.kC ≤ B.kD) (hp : B.PV ≤ B.PN) (hu : B.kC * B.PV < B.kD * B.PN) :
    C.Superior B.onClaimant B.onDefendant := by
  refine Contract.superior_of_delta _ (fun s b hb => (B.outside hb).symm) (fun φ hφ => ?_) ?_
  · rw [Contract.delta_swap, B.delta_eq]
    have h1 : φ B.w - φ (B.w - B.kC) ≤ φ B.w - φ (B.w - B.kD) := by
      have := hφ.1 (show B.w - B.kD ≤ B.w - B.kC by linarith)
      linarith
    have h0 : 0 ≤ φ B.w - φ (B.w - B.kC) := sub_nonneg.2 (hφ.1 (by linarith [B.kC_pos]))
    have a1 := mul_le_mul_of_nonneg_right h1 B.PV_nonneg
    have a2 := mul_le_mul_of_nonneg_left hp (h0.trans h1)
    have := mul_nonneg (C.chance_pos B.claimant).le (by linarith : 0 ≤ (φ B.w - φ (B.w - B.kD)) * B.PN -
      (φ B.w - φ (B.w - B.kC)) * B.PV)
    linarith
  · rw [Contract.delta_swap, B.delta_eq]
    simp only [id, sub_sub_cancel]
    have := mul_pos (C.chance_pos B.claimant) (by linarith : 0 < B.kD * B.PN - B.kC * B.PV)
    linarith

end BurdenK

end BurdenK

section Announced

variable {W : World} {C : Contract W}

theorem announced_incapacitation_superior {lDes lAnn : C.Law} {o : W.Being} {G : Finset W.Being} {A : ℝ}
    {hon : C.State → ℝ} (hE : Contract.Exception C lDes lAnn o G A hon) {lo hi : ℝ}
    (hB : Contract.Banded C lDes lAnn lo hi) (hlh : lo < hi) {h : ℝ} (hh : ∀ s, ¬ C.bad s o → hon s ≤ h)
    (h0 : 0 ≤ h) (hA : 0 < A) (hp : h / (h + A) < Contract.pBad C o / Contract.mass C) :
    C.Superior lAnn lDes :=
  hE.rule_superior_above_bound hB hlh hh h0 hA hp

theorem designation_not_justified {lDes lAnn : C.Law} {o : W.Being} {G : Finset W.Being} {A : ℝ}
    {hon : C.State → ℝ} (hE : Contract.Exception C lDes lAnn o G A hon) (hR : lAnn ∈ C.feasible) {lo hi : ℝ}
    (hB : Contract.Banded C lDes lAnn lo hi) (hlh : lo < hi) {h : ℝ} (hh : ∀ s, ¬ C.bad s o → hon s ≤ h)
    (h0 : 0 ≤ h) (hA : 0 < A) (hp : h / (h + A) < Contract.pBad C o / Contract.mass C) :
    ¬ C.Justified lDes :=
  fun hj => hj.2 lAnn hR (announced_incapacitation_superior hE hB hlh hh h0 hA hp)

theorem announced_incapacitation_util_iff {lDes lAnn : C.Law} {o : W.Being} {G : Finset W.Being} {A : ℝ}
    {hon : C.State → ℝ} (hE : Contract.Exception C lDes lAnn o G A hon) :
    (∀ᶠ T in Filter.atTop, C.value T id lDes < C.value T id lAnn) ↔
      Contract.honestTotal C o hon < Contract.pBad C o * A :=
  hE.util_iff

theorem announced_incapacitation_G3 (hG : BadMinority C) {o : W.Being} (ho : W.actor o) {h A : ℝ} (h0 : 0 ≤ h)
    (hA : 0 < A) (hle : A ≤ h) : ¬ (h / (h + A) < Contract.pBad C o / Contract.mass C) :=
  Contract.ban_not_derived_G3 hG ho h0 hA hle

end Announced

section Models

variable (kd : Fin 2 → Kind) (hna : ∀ b, kd b ≠ .animal)

open Classical in

noncomputable def defW (l : Bool) (s : Fin 2 × Unit) (b : Fin 2) : ℝ :=
  if l then 0 - (if b = 0 ∧ s.1 = 1 then 1 else 0) else 0 - (if b = 1 ∧ s.1 = 0 then 1 else 0)

noncomputable abbrev defC : Contract (Worlds.pers 2 kd hna) :=
  Criminal.mk2T Bool Unit (fun _ => 1) (fun _ => one_pos) defW (fun _ _ => True)

open Classical in

noncomputable def defB : Evidence.Burden (defC kd hna) where
  claim s := s.1 = 1
  claimant := 0
  defendant := 1
  ne := show (0 : Fin 2) ≠ 1 from by decide
  onClaimant := true
  onDefendant := false
  feasC := Set.mem_univ _
  feasD := Set.mem_univ _
  w := 0
  k := 1
  k_pos := one_pos
  chance_eq := rfl
  welC_cl s := by
    show defW true s 0 = _
    simp [defW]
  welC_df s := by
    show defW true s 1 = _
    simp [defW]
  welD_cl s := by
    show defW false s 0 = _
    simp [defW]
  welD_df s := by
    show defW false s 1 = _
    rcases s with ⟨j, u⟩
    fin_cases j <;> simp [defW]
  other s b h0 h1 := by
    exfalso
    fin_cases b <;> simp_all

theorem defence_model : ∃ (C : Contract (Worlds.pers 2 kd hna)) (B : Evidence.Burden C),
    (∀ s, B.claim s ↔ C.bad s B.defendant) ∧ (∀ s, C.bad s B.claimant ↔ ¬ C.bad s B.defendant) ∧
      ¬ C.Superior B.onClaimant B.onDefendant ∧ ¬ C.Superior B.onDefendant B.onClaimant := by
  have hc : ∀ s, (defB kd hna).claim s ↔ (defC kd hna).bad s (defB kd hna).defendant := by
    intro s
    show s.1 = 1 ↔ (1 : Fin 2) = s.1
    exact eq_comm
  have hx : ∀ s, (defC kd hna).bad s (defB kd hna).claimant ↔ ¬ (defC kd hna).bad s (defB kd hna).defendant := by
    intro s
    show (0 : Fin 2) = s.1 ↔ ¬ (1 : Fin 2) = s.1
    rcases s with ⟨j, u⟩
    fin_cases j <;> simp
  exact ⟨defC kd hna, defB kd hna, hc, hx, no_burden_of_balanced _
    (PV_eq_PN_of_one_aggressor (fun b b' _ _ => by convert Criminal.mk2_chance_eq (fun _ : Unit => (1 : ℝ)) b b') _ hc hx
      trivial trivial)⟩

abbrev Fines : Type := {F : ℝ // 1 / 2 ≤ F ∧ F ≤ 1}

noncomputable def fineOf (F : ℝ) : Fines :=
  ⟨max (1 / 2) (min F 1), le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩

theorem fineOf_val {F : ℝ} (h1 : 1 / 2 ≤ F) (h2 : F ≤ 1) : (fineOf F).1 = F := by
  show max (1 / 2) (min F 1) = F
  rw [min_eq_left h2, max_eq_right h1]

open Classical in

noncomputable def fineW (l : Fines) (s : Fin 2 × Bool) (b : Fin 2) : ℝ :=
  if b = 0 then 0 - (if s.2 = true then l.1 else 0)
  else 0 - (if s.1 = 0 ∧ s.2 = true then 2 else 0) +
    if (s.1 = 0 ∧ s.2 = true) ∧ s.2 = true then min l.1 (2 / 2) else 0

noncomputable abbrev fineC : Contract (Worlds.pers 2 kd hna) :=
  Criminal.mk2T Fines Bool (fun _ => 1) (fun _ => one_pos) fineW (fun _ _ => True)

open Classical in

noncomputable def fineP : FineCase (fineC kd hna) where
  offender := 0
  victim := 1
  ne := show (0 : Fin 2) ≠ 1 from by decide
  law := fineOf
  least := 1 / 2
  wealth := 1
  law_feasible _ _ _ := Set.mem_univ _
  w := 0
  harm := 2
  harm_pos := two_pos
  commits s := s.1 = 0 ∧ s.2 = true
  convicted s := s.2 = true
  chance_eq := rfl
  welfare_offender F h1 h2 s := by
    show fineW (fineOf F) s 0 = _
    simp [fineW, fineOf_val h1 h2]
  welfare_victim F h1 h2 s := by
    show fineW (fineOf F) s 1 = _
    simp [fineW, fineOf_val h1 h2]
  welfare_other F F' s b h0 h1 := by
    exfalso
    fin_cases b <;> simp_all

theorem fine_model : (fineC kd hna).Justified ((fineP kd hna).law (fineP kd hna).raised) ∧
    (fineC kd hna).Justified ((fineP kd hna).law (fineP kd hna).least) ∧
      (fineP kd hna).least < (fineP kd hna).raised := by
  have hr : (fineP kd hna).raised = 1 := by
    show min (1 : ℝ) (2 / 2) = 1
    norm_num
  have hall : ∀ l ∈ (fineC kd hna).feasible, ∃ F, (fineP kd hna).least ≤ F ∧ F ≤ (fineP kd hna).wealth ∧
      l = (fineP kd hna).law F := by
    intro l _
    refine ⟨l.1, l.2.1, l.2.2, ?_⟩
    show l = fineOf l.1
    exact Subtype.ext (fineOf_val l.2.1 l.2.2).symm
  refine ⟨(fineP kd hna).fine_justified hall ?_ ⟨((0 : Fin 2), true), ⟨rfl, rfl⟩, rfl⟩,
    (fineP kd hna).least_justified hall ?_ ⟨((1 : Fin 2), true), rfl, fun h => absurd h.1 (by decide)⟩, ?_⟩
  · rw [hr]; show (1 / 2 : ℝ) ≤ 1; norm_num
  · show (1 / 2 : ℝ) ≤ 1; norm_num
  · rw [hr]; show (1 / 2 : ℝ) < 1; norm_num

end Models

end Lex.StandardsBurdens
