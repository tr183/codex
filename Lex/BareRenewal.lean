import Lex.ExportRenewal
import Lex.Inst.RenewalGen
import Lex.Evidence
import Lex.Simplicity
import Lex.BareChances

namespace Lex.BareRenewal

open Finset Filter Contract Classical ExportRenewal ExportRenewal.RenewalCost TermsEmergencies

variable {W : World} {C : Contract W}

section Cost

variable (R : RenewalCost C)

theorem lin (b : W.Being) (hb : b ∈ R.S) :
    ∑ s ∈ C.states, C.prob s * (C.welfare R.concur s b - C.welfare R.solo s b) =
      R.scale b * (1 - R.θ) * (R.q * R.H - R.q' * R.G) - totalW C * R.cost b := by
  have e1 : ∀ s ∈ C.states, C.prob s * (C.welfare R.concur s b - C.welfare R.solo s b) =
      R.scale b * (1 - R.θ) * R.H * (if C.bad s R.exec ∧ ¬ C.bad s R.leg then C.prob s else 0) -
      R.scale b * (1 - R.θ) * R.G * (if ¬ C.bad s R.exec ∧ C.bad s R.leg then C.prob s else 0) -
      R.cost b * C.prob s := by
    intro s _
    rw [R.welfare_concur s b hb, R.welfare_renewed s b hb, R.welfare_solo s b hb]
    by_cases h1 : C.bad s R.exec <;> by_cases h2 : C.bad s R.leg <;> simp [h1, h2] <;> ring
  rw [Finset.sum_congr rfl e1, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum]
  have hq : R.q = ∑ s ∈ C.states, if C.bad s R.exec ∧ ¬ C.bad s R.leg then C.prob s else 0 := rfl
  have hq' : R.q' = ∑ s ∈ C.states, if ¬ C.bad s R.exec ∧ C.bad s R.leg then C.prob s else 0 := rfl
  rw [← hq, ← hq']
  unfold totalW
  ring

noncomputable def net : ℝ :=
  ∑ b ∈ R.S, C.chance b * (R.scale b * (1 - R.θ) * (R.q * R.H - R.q' * R.G) - totalW C * R.cost b)

theorem delta_id : delta C R.S id R.concur R.solo = net R := by
  unfold Contract.delta net
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [← lin R b hb, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [id]
  ring

theorem net_of_superior (h : C.Superior R.concur R.solo) : 0 ≤ net R := by
  by_contra hn
  push Not at hn
  refine not_superior_of_delta R.S (fun s b hb => (R.concur_out s b hb).symm) chooser_id ?_ h
  rw [delta_swap, delta_id R]
  linarith

theorem not_superior_of_net_neg (h : net R < 0) : ¬ C.Superior R.concur R.solo :=
  fun hS => absurd (net_of_superior R hS) (not_le.2 h)

theorem concur_not_rejected (h : 0 < net R) : ¬ C.Superior R.solo R.concur :=
  not_superior_of_delta R.S R.concur_out chooser_id (by rw [delta_id R]; exact h)

theorem superior_of_no_joint (hnj : ∀ s, C.bad s R.exec → ¬ C.bad s R.leg)
    (hc : ∀ b ∈ R.S, totalW C * R.cost b ≤ R.scale b * (1 - R.θ) * (R.q * R.H - R.q' * R.G)) :
    C.Superior R.concur R.solo := by
  have hP := R.totalW_pos
  have hqP := R.q_lt
  have hθ := sub_pos.2 R.hθ1
  have hq'G : 0 ≤ R.q' * R.G := mul_nonneg R.toRenewal.q'_nonneg R.hG
  have hcb : ∀ b ∈ R.S, R.cost b < R.scale b * (1 - R.θ) * R.H := by
    intro b hb
    have hs := R.scale_pos b hb
    have h1 := hc b hb
    have hk : 0 < R.scale b * (1 - R.θ) * R.H := by have := R.hH; positivity
    have h2 : R.scale b * (1 - R.θ) * (R.q * R.H - R.q' * R.G) ≤ R.q * (R.scale b * (1 - R.θ) * R.H) := by
      nlinarith [mul_nonneg (mul_nonneg hs.le hθ.le) hq'G]
    have h3 : R.q * (R.scale b * (1 - R.θ) * R.H) < totalW C * (R.scale b * (1 - R.θ) * R.H) :=
      mul_lt_mul_of_pos_right hqP hk
    by_contra hn
    push Not at hn
    nlinarith [mul_le_mul_of_nonneg_left hn hP.le]
  have hsolo : ∀ s, ∀ b ∈ R.S, C.welfare R.solo s b = R.ys b ∨ C.welfare R.solo s b = R.xs b := by
    intro s b hb
    rw [R.welfare_solo s b hb]
    by_cases h : C.bad s R.exec
    · right; rw [ite_eq_left h]; rfl
    · left; rw [ite_eq_right h]; rfl
  have hbounds : ∀ s, ∀ b ∈ R.S, R.xr b - R.cost b ≤ C.welfare R.concur s b ∧
      C.welfare R.concur s b ≤ R.ys b := by
    intro s b hb
    have hs := R.scale_pos b hb
    have hc0 := R.cost_nonneg b hb
    have k1 := mul_nonneg hs.le (mul_nonneg R.hθ0 R.hH.le)
    have k2 := mul_nonneg hs.le (mul_nonneg R.hθ0 R.hG)
    have k3 := mul_nonneg hs.le (mul_nonneg hθ.le R.hG)
    have k4 := mul_nonneg hs.le R.hG
    rw [R.welfare_concur s b hb, R.welfare_renewed s b hb]
    unfold Renewal.xr Renewal.ys
    by_cases h1 : C.bad s R.exec
    · rw [ite_eq_left h1, ite_eq_right (hnj s h1)]
      constructor <;> nlinarith
    · rw [ite_eq_right h1]
      by_cases h2 : C.bad s R.leg
      · rw [ite_eq_left h2]; constructor <;> nlinarith
      · rw [ite_eq_right h2]; constructor <;> nlinarith
  have hxs : ∀ b ∈ R.S, R.xs b < R.xr b - R.cost b := by
    intro b hb
    have := hcb b hb
    unfold Renewal.xs Renewal.xr
    nlinarith
  refine ⟨prefers_of_group (G := R.S) R.concur_out fun φ hφ b hb => ?_, ?_⟩
  · have hs := R.scale_pos b hb
    have hYa : R.xs b ≤ R.ys b := by
      unfold Renewal.ys Renewal.xs
      nlinarith [mul_pos hs R.hH, mul_nonneg hs.le R.hG]
    unfold Contract.expect
    refine two_point (fun s _ => (C.prob_pos s).le) hφ hYa (fun s _ => hsolo s b hb)
      (fun s _ => ⟨(hxs b hb).le.trans (hbounds s b hb).1, (hbounds s b hb).2⟩) ?_
    have h1 := lin R b hb
    simp only [mul_sub, Finset.sum_sub_distrib] at h1
    have h2 := hc b hb
    simp only [mul_sub] at h2
    linarith
  · obtain ⟨b₀, hb₀, hmin⟩ := R.S.exists_min_image (fun b => R.xr b - R.cost b) R.nonempty
    refine ⟨fun x => min x (R.xr b₀ - R.cost b₀), chooser_min _,
      (eventually_value_sub R.S R.concur_out (fun x => min x (R.xr b₀ - R.cost b₀))).mono fun T hT => ?_⟩
    suffices h : 0 < delta C R.S (fun x => min x (R.xr b₀ - R.cost b₀)) R.concur R.solo by linarith
    unfold Contract.delta
    obtain ⟨s₀, hs₀⟩ := (C.bad_possible R.exec R.exec_actor).1
    have hge : ∀ s, ∀ b ∈ R.S, R.xr b₀ - R.cost b₀ ≤ C.welfare R.concur s b :=
      fun s b hb => (hmin b hb).trans (hbounds s b hb).1
    have hnn : ∀ s, ∀ b ∈ R.S, 0 ≤ C.prob s * C.chance b * (min (C.welfare R.concur s b) (R.xr b₀ - R.cost b₀) -
        min (C.welfare R.solo s b) (R.xr b₀ - R.cost b₀)) := by
      intro s b hb
      rw [min_eq_right (hge s b hb)]
      exact mul_nonneg (mul_pos (C.prob_pos s) (C.chance_pos b)).le (sub_nonneg.2 (min_le_right _ _))
    refine Finset.sum_pos' (fun s _ => Finset.sum_nonneg fun b hb => hnn s b hb)
      ⟨s₀, C.mem_states s₀, Finset.sum_pos' (fun b hb => hnn s₀ b hb) ⟨b₀, hb₀, ?_⟩⟩
    have hw : C.welfare R.solo s₀ b₀ = R.xs b₀ := by rw [R.welfare_solo _ _ hb₀, ite_eq_left hs₀]; rfl
    have hlt := hxs b₀ hb₀
    beta_reduce
    rw [min_eq_right (hge s₀ b₀ hb₀), hw, min_eq_left hlt.le]
    exact mul_pos (mul_pos (C.prob_pos s₀) (C.chance_pos b₀)) (by linarith)

theorem net_prop {κ : ℝ} (hκ : ∀ b ∈ R.S, R.cost b = κ * R.scale b) :
    net R = (∑ b ∈ R.S, C.chance b * R.scale b) * ((1 - R.θ) * (R.q * R.H - R.q' * R.G) - totalW C * κ) := by
  unfold net
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun b hb => by rw [hκ b hb]; ring

theorem stake_pos : 0 < ∑ b ∈ R.S, C.chance b * R.scale b :=
  Finset.sum_pos (fun b hb => mul_pos (C.chance_pos b) (R.scale_pos b hb)) R.nonempty

theorem superior_iff_of_no_joint (hnj : ∀ s, C.bad s R.exec → ¬ C.bad s R.leg) {κ : ℝ}
    (hκ : ∀ b ∈ R.S, R.cost b = κ * R.scale b) :
    C.Superior R.concur R.solo ↔ totalW C * κ ≤ (1 - R.θ) * (R.q * R.H - R.q' * R.G) := by
  constructor
  · intro h
    have h0 := net_of_superior R h
    rw [net_prop R hκ] at h0
    linarith [(mul_nonneg_iff_of_pos_left (stake_pos R)).1 h0]
  · intro h
    refine superior_of_no_joint R hnj fun b hb => ?_
    rw [hκ b hb]
    nlinarith [mul_le_mul_of_nonneg_left h (R.scale_pos b hb).le]

theorem superior_iff_of_joint (hj : ∃ s, C.bad s R.exec ∧ C.bad s R.leg) {κ : ℝ} (hκ0 : 0 ≤ κ)
    (hκ : ∀ b ∈ R.S, R.cost b = κ * R.scale b) :
    C.Superior R.concur R.solo ↔ κ = 0 ∧ R.q' * R.G ≤ R.q * R.H := by
  constructor
  · intro h
    have hk : κ = 0 := by
      by_contra hne
      have hpos : 0 < κ := lt_of_le_of_ne hκ0 (Ne.symm hne)
      exact R.not_superior_of_joint hj (fun b hb => by rw [hκ b hb]; exact mul_pos hpos (R.scale_pos b hb)) h
    have h0 : ∀ b ∈ R.S, R.cost b = 0 := fun b hb => by rw [hκ b hb, hk, zero_mul]
    exact ⟨hk, R.toRenewal.superior_iff_gen.1 ((R.superior_iff_renewed h0).1 h)⟩
  · rintro ⟨hk, hGH⟩
    have h0 : ∀ b ∈ R.S, R.cost b = 0 := fun b hb => by rw [hκ b hb, hk, zero_mul]
    exact (R.superior_iff_renewed h0).2 (R.toRenewal.superior_gen hGH)

theorem not_superior_of_le (hHG : R.q * R.H ≤ R.q' * R.G) (hc : ∃ b ∈ R.S, 0 < R.cost b) :
    ¬ C.Superior R.concur R.solo := by
  apply not_superior_of_net_neg R
  have hP := R.totalW_pos
  have hθ := sub_pos.2 R.hθ1
  have hX : ∀ b ∈ R.S, R.scale b * (1 - R.θ) * (R.q * R.H - R.q' * R.G) ≤ 0 := fun b hb =>
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (R.scale_pos b hb).le hθ.le) (by linarith)
  obtain ⟨b₁, hb₁, hc₁⟩ := hc
  unfold net
  rw [← neg_pos, ← Finset.sum_neg_distrib]
  refine Finset.sum_pos' (fun b hb => ?_) ⟨b₁, hb₁, ?_⟩
  · have := hX b hb
    have h1 : 0 ≤ totalW C * R.cost b - R.scale b * (1 - R.θ) * (R.q * R.H - R.q' * R.G) := by
      nlinarith [mul_nonneg hP.le (R.cost_nonneg b hb)]
    nlinarith [mul_nonneg (C.chance_pos b).le h1]
  · have := hX b₁ hb₁
    have h1 : 0 < totalW C * R.cost b₁ - R.scale b₁ * (1 - R.θ) * (R.q * R.H - R.q' * R.G) := by
      nlinarith [mul_pos hP hc₁]
    nlinarith [mul_pos (C.chance_pos b₁) h1]

end Cost

section Prior

variable {E E' : Type} [DecidableEq E] [DecidableEq E'] [Fintype E] [Fintype E']

theorem prior_eq_iff (T : DueProcess.Trial C E) (T' : DueProcess.Trial C E') :
    ∑ e, T.pG e = ∑ e, T'.pG e ↔ pBad C T.accused = pBad C T'.accused := by
  rw [T.sum_pG, T'.sum_pG]
  rfl

theorem sum_pI_eq (T : DueProcess.Trial C E) :
    ∑ e, T.pI e = ∑ s ∈ C.states, C.prob s - pBad C T.accused := by
  rw [T.sum_pI, pBad, eq_sub_iff_add_eq']
  exact Finset.sum_filter_add_sum_filter_not C.states (C.bad · T.accused) C.prob

theorem prior_worth_sub (T : DueProcess.Trial C E) (T' : DueProcess.Trial C E') {φ : ℝ → ℝ}
    (h₁ : T.cost₁ φ = T'.cost₁ φ) (h₂ : T.cost₂ φ = T'.cost₂ φ) :
    (T.cost₂ φ * ∑ e, T.pG e - T.cost₁ φ * ∑ e, T.pI e) - (T'.cost₂ φ * ∑ e, T'.pG e - T'.cost₁ φ * ∑ e, T'.pI e) =
      (pBad C T.accused - pBad C T'.accused) * (T.cost₁ φ + T.cost₂ φ) := by
  rw [sum_pI_eq, sum_pI_eq, T.sum_pG, T'.sum_pG, ← h₁, ← h₂]
  change (T.cost₂ φ * pBad C T.accused - _) - (T.cost₂ φ * pBad C T'.accused - _) = _
  ring

end Prior

theorem PV_le_PN_iff (B : Evidence.Burden C) (hc : ∀ s, B.claim s ↔ C.bad s B.defendant)
    (hx : ∀ s, C.bad s B.claimant ↔ ¬ C.bad s B.defendant) :
    B.PV ≤ B.PN ↔ pBad C B.defendant ≤ pBad C B.claimant := by
  have e1 : B.PV = pBad C B.defendant := by
    unfold Evidence.Burden.PV pBad
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun s _ => by by_cases h : C.bad s B.defendant <;> simp [hc, h]
  have e2 : B.PN = pBad C B.claimant := by
    unfold Evidence.Burden.PN pBad
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun s _ => by by_cases h : C.bad s B.defendant <;> simp [hc, hx, h]
  rw [e1, e2]

theorem exploit_eq {lvl : ℕ → C.Law} (X : Simplicity.Loopholes C lvl) (n : ℕ) :
    X.toDrag.Dg n = ∑ a ∈ X.actors, pBad C a * ∑ b ∈ X.affected, C.chance b * X.harm n a b := by
  have e : ∀ a b, pBad C a * (C.chance b * X.harm n a b) =
      ∑ s ∈ C.states, C.prob s * (C.chance b * (if C.bad s a then X.harm n a b else 0)) := fun a b => by
    have := sum_ite_bad (C := C) a (C.chance b * X.harm n a b) 0
    rw [mul_zero, add_zero] at this
    rw [← this]
    exact Finset.sum_congr rfl fun s _ => by split_ifs <;> ring
  simp only [Finset.mul_sum, e]
  calc X.toDrag.Dg n
      = ∑ s ∈ C.states, ∑ b ∈ X.affected, ∑ a ∈ X.actors,
          C.prob s * (C.chance b * (if C.bad s a then X.harm n a b else 0)) := by
        simp only [Simplicity.Drag.Dg, Simplicity.uval, Simplicity.Loopholes.toDrag, Simplicity.Loopholes.exploit,
          Finset.mul_sum, mul_assoc]
    _ = _ := by
        rw [Finset.sum_comm]
        rw [Finset.sum_congr rfl fun b _ => Finset.sum_comm]
        rw [Finset.sum_comm]

theorem step_exploit_pos {lvl : ℕ → C.Law} (X : Simplicity.Loopholes C lvl) {n : ℕ}
    (hpot : X.potential n < X.potential (n + 1)) : X.toDrag.Dg n < X.toDrag.Dg (n + 1) := by
  have h : ∃ a ∈ X.actors, ∑ b ∈ X.affected, C.chance b * X.harm n a b <
      ∑ b ∈ X.affected, C.chance b * X.harm (n + 1) a b := by
    by_contra hn
    push Not at hn
    exact absurd hpot (not_lt.2 (Finset.sum_le_sum fun a ha => hn a ha))
  obtain ⟨a, ha, hlt⟩ := h
  rw [exploit_eq, exploit_eq]
  exact Finset.sum_lt_sum (fun a' _ => mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (X.harm_mono n a' b) (C.chance_pos b).le) (pBad_nonneg a'))
    ⟨a, ha, mul_lt_mul_of_pos_left hlt (pBad_pos (X.actor_mem a ha))⟩

section Example

open SmallTable
open Checks.TwoOffices (world)

noncomputable def tab (l : Fin 3) (s : Fin 3) (b : Fin 5) : ℝ :=
  if b = 3 then (if l = 0 then (if s = 0 then 4 else 1) else (if s = 0 then 7 / 2 else 2) - (if l = 2 then 1 / 4 else 0)) else 9

theorem bad_exec (s : Fin 3) : (mk tab).bad s (1 : Fin 5) ↔ s ≠ 0 := by
  show GroupLift.Example.badE s 1 ↔ _
  fin_cases s <;> simp [GroupLift.Example.badE]

theorem bad_leg (s : Fin 3) : (mk tab).bad s (0 : Fin 5) ↔ s = 0 := by
  show GroupLift.Example.badE s 0 ↔ _
  fin_cases s <;> simp [GroupLift.Example.badE]

noncomputable def ren : ExportRenewal.RenewalCost (mk tab) where
  exec := (1 : Fin 5)
  leg := (0 : Fin 5)
  exec_actor := trivial
  leg_actor := trivial
  split := ⟨(1 : Fin 3), (bad_exec 1).2 (by decide), fun h => absurd ((bad_leg 1).1 h) (by decide)⟩
  S := ({3} : Finset (Fin 5))
  nonempty := Finset.singleton_nonempty _
  solo := (0 : Fin 3)
  renewed := (1 : Fin 3)
  base _ := 3
  scale _ := 1
  scale_pos _ _ := one_pos
  G := 1
  H := 2
  θ := 1 / 2
  hG := by norm_num
  hH := by norm_num
  hθ0 := by norm_num
  hθ1 := by norm_num
  welfare_solo s b hb := by
    have hb3 : b = (3 : Fin 5) := Finset.mem_singleton.1 hb
    subst hb3
    show tab 0 s 3 = _
    by_cases h : s = 0
    · have h1 : ¬ (mk tab).bad s (1 : Fin 5) := fun h' => (bad_exec s).1 h' h
      rw [ite_eq_right h1]; norm_num [tab, h]
    · rw [ite_eq_left ((bad_exec s).2 h)]; norm_num [tab, h]
  welfare_renewed s b hb := by
    have hb3 : b = (3 : Fin 5) := Finset.mem_singleton.1 hb
    subst hb3
    show tab 1 s 3 = _
    by_cases h : s = 0
    · have h1 : ¬ (mk tab).bad s (1 : Fin 5) := fun h' => (bad_exec s).1 h' h
      rw [ite_eq_right h1, ite_eq_left ((bad_leg s).2 h)]; norm_num [tab, h]
    · have h1 : ¬ (mk tab).bad s (0 : Fin 5) := fun h' => h ((bad_leg s).1 h')
      rw [ite_eq_left ((bad_exec s).2 h), ite_eq_right h1]; norm_num [tab, h]
  welfare_out s b hb := by
    have h : b ≠ (3 : Fin 5) := fun e => hb (Finset.mem_singleton.2 e)
    show tab 1 s b = tab 0 s b
    simp [tab, h]
  concur := (2 : Fin 3)
  cost _ := 1 / 4
  cost_nonneg _ _ := by norm_num
  welfare_concur s b hb := by
    have hb3 : b = (3 : Fin 5) := Finset.mem_singleton.1 hb
    subst hb3
    show tab 2 s 3 = tab 1 s 3 - 1 / 4
    norm_num [tab]
  concur_out s b hb := by
    have h : b ≠ (3 : Fin 5) := fun e => hb (Finset.mem_singleton.2 e)
    show tab 2 s b = tab 0 s b
    simp [tab, h]

example : (mk tab).Superior (2 : Fin 3) (0 : Fin 3) := by
  refine (superior_iff_of_no_joint ren (fun s h1 h2 => (bad_exec s).1 h1 ((bad_leg s).1 h2)) (κ := 1 / 4)
    (fun b _ => by show (1 / 4 : ℝ) = 1 / 4 * 1; norm_num)).2 ?_
  have hq : ren.q = 2 := by
    refine (Finset.sum_congr rfl fun (s : Fin 3) _ => (?_ : _ = if s = 0 then (0 : ℝ) else 1)).trans ?_
    · by_cases h : s = 0
      · rw [ite_eq_right (fun h' => (bad_exec s).1 h'.1 h), ite_eq_left h]
      · rw [ite_eq_left ⟨(bad_exec s).2 h, fun h' => h ((bad_leg s).1 h')⟩, ite_eq_right h]
    · show ∑ s : Fin 3, (if s = 0 then (0 : ℝ) else 1) = 2
      rw [Fin.sum_univ_three]
      norm_num [Fin.ext_iff]
  have hq' : ren.q' = 1 := by
    refine (Finset.sum_congr rfl fun (s : Fin 3) _ => (?_ : _ = if s = 0 then (1 : ℝ) else 0)).trans ?_
    · by_cases h : s = 0
      · rw [ite_eq_left ⟨fun h' => (bad_exec s).1 h' h, (bad_leg s).2 h⟩, ite_eq_left h]
      · rw [ite_eq_right (fun h' => h ((bad_leg s).1 h'.2)), ite_eq_right h]
    · show ∑ s : Fin 3, (if s = 0 then (1 : ℝ) else 0) = 1
      rw [Fin.sum_univ_three]
      norm_num [Fin.ext_iff]
  have hZ : ExportRenewal.RenewalCost.totalW (mk tab) = 3 := by
    show ∑ _s : Fin 3, (1 : ℝ) = 3
    norm_num
  rw [hq, hq', hZ]
  show (3 : ℝ) * (1 / 4) ≤ (1 - 1 / 2) * (2 * 2 - 1 * 1)
  norm_num

end Example

end Lex.BareRenewal
