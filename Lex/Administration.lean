import Lex.Policing
import Lex.Property
import Lex.PublicDebt
import Lex.Litigation
import Lex.GeneralTheorems

open Finset Filter

namespace Lex.Administration

open Courts (ErrorComp mass_le_of_imp mass_sub_undetected finalErr finalErr_mono capture_eq)

section ErrorComp

variable {W : World} {C : Contract W}

theorem overcompensation_invites {l : C.Law} {s : C.State} {b : W.Being} (hb : W.actor b) (hs : C.selfish s b)
    {avoid provoke : C.Action} {w L k : ℝ} (havoid : C.payoffIf l s b avoid = w)
    (hprov : C.payoffIf l s b provoke = w - L + k) (hk : L < k) : C.act l s b ≠ avoid :=
  Contract.act_ne_of_lt (a := avoid) (a' := provoke) hb hs (by rw [havoid, hprov]; linarith)

theorem bounded_no_gain {w L k : ℝ} (hk : k ≤ L) : w - L + k ≤ w := by linarith

theorem personal_liability_shortfall {m H : ℝ} (hm : m < H) : 0 < H - min m H := by
  rw [min_eq_left hm.le]
  linarith

theorem pay_on_claim_invites {l : C.Law} {s : C.State} {b : W.Being} (hb : W.actor b) (hs : C.selfish s b)
    {claim stay : C.Action} {a k cf : ℝ} (hclaim : C.payoffIf l s b claim = a + k - cf)
    (hstay : C.payoffIf l s b stay = a) (hk : cf < k) : C.act l s b ≠ stay :=
  Litigation.selfish_sues hb hs hclaim hstay hk

theorem pay_on_finding_deters {l : C.Law} {s : C.State} {b : W.Being} (hb : W.actor b) (hs : C.selfish s b)
    {claim stay : C.Action} {a cf : ℝ} (hclaim : C.payoffIf l s b claim = a + 0 - cf)
    (hstay : C.payoffIf l s b stay = a) (hcf : 0 < cf) : C.act l s b ≠ claim :=
  Litigation.selfish_stays hb hs hclaim hstay hcf

end ErrorComp

section HandRule

def officeNet (α σ V H : ℝ) : ℝ := α * V - σ * H

theorem office_efficient_iff {α σ : ℝ} (hα : 0 < α) :
    (∀ V H : ℝ, 0 < officeNet α σ V H ↔ 0 < V - H) ↔ σ = α := by
  constructor
  · intro h
    have key : ∀ V : ℝ, σ / α < V ↔ 1 < V := fun V => by
      have := h V 1
      unfold officeNet at this
      rw [div_lt_iff₀ hα]
      constructor
      · intro hV; exact (sub_pos.1 (this.1 (by linarith)))
      · intro hV; have := this.2 (by linarith); linarith
    have := (Property.compensation_efficient_iff (k := σ / α) (v := 1)).1 key
    field_simp at this
    linarith
  · rintro rfl V H
    unfold officeNet
    constructor
    · intro h; have : 0 < σ * (V - H) := by linarith
      exact pos_of_mul_pos_right this hα.le
    · intro h; nlinarith

theorem overdeter_of_gt {α σ : ℝ} (hα : 0 < α) (h : α < σ) :
    ∃ V H : ℝ, 0 < H ∧ 0 < V - H ∧ officeNet α σ V H ≤ 0 := by
  refine ⟨σ / α, 1, one_pos, ?_, ?_⟩
  · rw [sub_pos, one_lt_div hα]; exact h
  · unfold officeNet; rw [mul_div_cancel₀ _ hα.ne']; linarith

theorem underdeter_of_lt {α σ : ℝ} (hα : 0 < α) (hσ : 0 ≤ σ) (h : σ < α) :
    ∃ V H : ℝ, 0 < V ∧ V - H < 0 ∧ 0 < officeNet α σ V H := by
  refine ⟨(σ / α + 1) / 2, 1, ?_, ?_, ?_⟩
  · have : 0 ≤ σ / α := div_nonneg hσ hα.le
    linarith
  · have : σ / α < 1 := (div_lt_one hα).2 h
    linarith
  · unfold officeNet
    have e : α * ((σ / α + 1) / 2) = (σ + α) / 2 := by field_simp
    rw [e]
    linarith

theorem office_objective_eq (α V κ e L : ℝ) : α * (V - κ) - α * (e * L) = α * (V - κ - e * L) := by ring

theorem office_choice_efficient {ι : Type*} (S : Set ι) (V κ e : ι → ℝ) (L : ℝ) {α : ℝ} (hα : 0 < α) {x : ι}
    (hx : ∀ y ∈ S, α * (V y - κ y) - α * (e y * L) ≤ α * (V x - κ x) - α * (e x * L)) :
    ∀ y ∈ S, V y - κ y - e y * L ≤ V x - κ x - e x * L := by
  intro y hy
  have := hx y hy
  rw [office_objective_eq, office_objective_eq] at this
  exact le_of_mul_le_mul_left this hα

end HandRule

section Threshold

noncomputable def compThr (φ : ℝ → ℝ) (χA χV wA wP wV c k h : ℝ) : ℝ :=
  (χA * (φ wA - φ (wA - (c - k))) + χA * (φ wP - φ (wP - k))) / (χV * (φ wV - φ (wV - h)))

theorem compThr_le {φ : ℝ → ℝ} (hφ : Chooser φ) {χA χV wA wP wV c k h : ℝ} (hχA : 0 ≤ χA)
    (hD : 0 < χV * (φ wV - φ (wV - h))) (hk : 0 ≤ k) (hprog : wA - c ≤ wP - k) :
    compThr φ χA χV wA wP wV c k h ≤ DueProcess.measureThr φ χA χV wA wV c h := by
  unfold compThr DueProcess.measureThr
  rw [div_le_div_iff₀ hD hD]
  refine mul_le_mul_of_nonneg_right ?_ hD.le
  have h1 : φ wP - φ (wP - k) ≤ φ (wA - (c - k)) - φ (wA - c) :=
    Contract.chooser_incr hφ (a := wA - c) (b := wA - (c - k)) (c := wP - k) (d := wP) hprog (by linarith)
      (by ring)
  have h2 := mul_le_mul_of_nonneg_left h1 hχA
  linarith

theorem compThr_id (χA χV wA wP wV c k h : ℝ) :
    compThr id χA χV wA wP wV c k h = DueProcess.measureThr id χA χV wA wV c h := by
  unfold compThr DueProcess.measureThr
  simp only [id]
  congr 1
  ring

theorem compThr_away :
    compThr (fun x => min x 7) 1 1 10 10 7 4 2 8 = 0 ∧
      DueProcess.measureThr (fun x => min x 7) 1 1 10 7 4 8 = 1 / 8 ∧
      compThr id 1 1 10 10 7 4 2 8 = 1 / 2 ∧ DueProcess.measureThr id 1 1 10 7 4 8 = 1 / 2 := by
  unfold compThr DueProcess.measureThr
  simp only [id]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

theorem compThr_min {χA χV wA wP wV c k h t : ℝ} (hk : 0 ≤ k) (hP : t ≤ wP - k) :
    compThr (fun x => min x t) χA χV wA wP wV c k h =
      DueProcess.measureThr (fun x => min x t) χA χV wA wV (c - k) h := by
  unfold compThr DueProcess.measureThr
  have e1 : min wP t = t := min_eq_right (by linarith)
  have e2 : min (wP - k) t = t := min_eq_right hP
  simp only [e1, e2, sub_self, mul_zero, add_zero]

theorem compThr_needed :
    ∃ φ : ℝ → ℝ, Chooser φ ∧ DueProcess.measureThr φ 1 1 0 0 1 2 < compThr φ 1 1 0 (-1) 0 1 1 2 :=
  ⟨fun x => min x (-1), chooser_min (-1), by norm_num [compThr, DueProcess.measureThr]⟩

end Threshold

section Information

variable {W : World} {C : Contract W}

theorem disclosure_superior {lS lD : C.Law} (R : Courts.Reform C lS lD) {det : C.State → Prop}
    (hdet : ∀ s b, R.wrong' s b ↔ R.wrong s b ∧ ¬ det s) (hp : R.Progressive)
    (hlt : R.burden < ∑ b ∈ R.parties, C.chance b * R.L b * Courts.mass C (fun s b => R.wrong s b ∧ det s) b) :
    C.Superior lD lS := by
  have e : R.wrong' = fun s b => R.wrong s b ∧ ¬ det s := funext fun s => funext fun b => propext (hdet s b)
  have hl : R.Lowers := fun b _ => mass_le_of_imp (fun s b h => ((hdet s b).1 h).1) b
  refine R.superior hp hl ?_
  have hg : R.gain = ∑ b ∈ R.parties, C.chance b * R.L b * Courts.mass C (fun s b => R.wrong s b ∧ det s) b := by
    unfold Courts.Reform.gain
    rw [e]
    exact Finset.sum_congr rfl fun b _ => by rw [mass_sub_undetected]
  rw [hg]
  exact hlt

theorem privacy_exception {lS lD : C.Law} (R : Courts.Reform C lS lD) (h : R.gain < R.burden) :
    ¬ C.Superior lD lS :=
  R.not_superior h

theorem secrecy_justified {lS lD : C.Law} (R : Courts.Reform C lS lD) (hfeas : C.feasible = {lS, lD})
    (h : R.gain < R.burden) : C.Justified lS :=
  R.justified_old hfeas h

theorem errAfter_one (e r e' : ℝ) : Courts.errAfter e r e' 1 = e * (1 - r) + (1 - e) * e' := by
  simp [Courts.errAfter]

theorem reasons_raise_review {e r r' e' e'' : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1) (hr : r ≤ r') (he : e'' ≤ e') :
    Courts.drop (Courts.errAfter e r e') 0 ≤ Courts.drop (Courts.errAfter e r' e'') 0 := by
  rw [Courts.drop_errAfter_zero, Courts.drop_errAfter_zero]
  nlinarith [mul_le_mul_of_nonneg_left hr he0, mul_le_mul_of_nonneg_left he (by linarith : (0 : ℝ) ≤ 1 - e)]

theorem reasons_raise_review_strict {e r r' e' e'' : ℝ} (he0 : 0 < e) (he1 : e ≤ 1) (hr : r < r') (he : e'' ≤ e') :
    Courts.drop (Courts.errAfter e r e') 0 < Courts.drop (Courts.errAfter e r' e'') 0 := by
  rw [Courts.drop_errAfter_zero, Courts.drop_errAfter_zero]
  nlinarith [mul_lt_mul_of_pos_left hr he0, mul_le_mul_of_nonneg_left he (by linarith : (0 : ℝ) ≤ 1 - e)]

theorem reasons_superior {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {e r r' e' e'' : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1) (hr : r ≤ r')
    (he : e'' ≤ e')
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = Courts.errAfter e r e' 1 * case b ∧
      Courts.mass C R.wrong' b = Courts.errAfter e r' e'' 1 * case b)
    (hlt : R.burden < (e * (r' - r) + (1 - e) * (e' - e'')) * R.stake case) : C.Superior l' l := by
  refine R.superior_rates hp h ?_ hc ?_
  · rw [errAfter_one, errAfter_one]
    nlinarith [mul_le_mul_of_nonneg_left hr he0, mul_le_mul_of_nonneg_left he (by linarith : (0 : ℝ) ≤ 1 - e)]
  · rw [errAfter_one, errAfter_one]
    have : e * (1 - r) + (1 - e) * e' - (e * (1 - r') + (1 - e) * e'') = e * (r' - r) + (1 - e) * (e' - e'') := by
      ring
    rw [this]
    exact hlt

end Information

section Standing

variable {W : World} {C : Contract W}

theorem unaffected_good_no_suit {l : C.Law} {s : C.State} {x : W.Being} (hx : W.actor x) (hs : C.selfish s x)
    (hgood : ¬ C.bad s x) {sue stay : C.Action} {a cf : ℝ}
    (hsue : C.payoffIf l s x sue = a - cf + C.malice l s x) (hstay : C.payoffIf l s x stay = a) (hcf : 0 < cf) :
    C.act l s x ≠ sue :=
  Litigation.good_no_nuisance hx hs hgood hsue hstay hcf

theorem affected_sues {l : C.Law} {s : C.State} {x : W.Being} (hx : W.actor x) (hs : C.selfish s x)
    {sue stay : C.Action} {a J cf : ℝ} (hsue : C.payoffIf l s x sue = a + J - cf)
    (hstay : C.payoffIf l s x stay = a) (hJ : cf < J) : C.act l s x ≠ stay :=
  Litigation.selfish_sues hx hs hsue hstay hJ

theorem diffuse_no_suit {l : C.Law} {s : C.State} {x : W.Being} (hx : W.actor x) (hs : C.selfish s x)
    {sue stay : C.Action} {a J cf : ℝ} (hsue : C.payoffIf l s x sue = a + J - cf)
    (hstay : C.payoffIf l s x stay = a) (hJ : J < cf) : C.act l s x ≠ sue :=
  Litigation.selfish_stays hx hs hsue hstay hJ

theorem association_sues {n : ℕ} {q h F k : ℝ} (hk : k < q * h) (hn : F / (q * h - k) < n) :
    F + k * n < q * h * n :=
  Litigation.aggregate_brought hk hn

open Classical in

theorem popular_standing_not_justified {lA lP : C.Law} {G : Finset W.Being} {x : W.Being} {κ : ℝ}
    (hx : W.actor x) (hκ : 0 < κ) (hG : G.Nonempty) (hlA : lA ∈ C.feasible)
    (hcost : ∀ s, ∀ b ∈ G, C.welfare lP s b = C.welfare lA s b - if C.bad s x then κ else 0)
    (hout : ∀ s b, b ∉ G → C.welfare lP s b ≤ C.welfare lA s b) : ¬ C.Justified lP := by
  obtain ⟨s₀, hs₀⟩ := Contract.exists_bad (C := C) hx
  obtain ⟨b₀, hb₀⟩ := hG
  refine General.not_justified_of_group hlA (fun s b hb => ?_) hout
    ⟨s₀, b₀, hb₀, by rw [hcost s₀ b₀ hb₀]; simp only [hs₀, ↓reduceIte]; linarith⟩
  rw [hcost s b hb]
  split_ifs <;> linarith

end Standing

section ReviewStandard

theorem deference_of_le {pA eA pC eC : ℝ} (hp : pA ≤ pC) (he : eA ≤ eC) (heC : eC ≤ 1) (hpC : pC ≤ 1) :
    finalErr pA eA ≤ finalErr pC eC :=
  finalErr_mono hp he heC hpC

theorem deference_needs_expertise {pA eA pC eC : ℝ} (hp : pC ≤ pA) (heA : eA ≤ 1) (hpA : pA ≤ 1)
    (hlt : finalErr pA eA < finalErr pC eC) : eA < eC := by
  by_contra hle
  push Not at hle
  exact absurd (finalErr_mono hp hle heA hpA) (not_le.2 hlt)

theorem own_power_de_novo {p β eA eC : ℝ} (hp1 : p < 1) (hβ : 0 < β) (heC : eC ≤ eA) (heA : eA < 1) :
    finalErr p eC < finalErr (p + (1 - p) * β) eA := by
  rw [capture_eq]
  unfold finalErr
  have h1 : 0 < β * (1 - eA) := mul_pos hβ (by linarith)
  have h2 : 0 < 1 - p := by linarith
  nlinarith [mul_pos h2 h1, mul_le_mul_of_nonneg_left heC h2.le]

variable {W : World} {C : Contract W}

theorem de_novo_superior {lD lN : C.Law} (R : Courts.Reform C lD lN) (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {pA eA pC eC : ℝ}
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = finalErr pA eA * case b ∧
      Courts.mass C R.wrong' b = finalErr pC eC * case b)
    (hE : finalErr pC eC ≤ finalErr pA eA)
    (hlt : R.burden < (finalErr pA eA - finalErr pC eC) * R.stake case) : C.Superior lN lD :=
  R.superior_rates hp h hE hc hlt

theorem deference_kept {lD lN : C.Law} (R : Courts.Reform C lD lN) {case : W.Being → ℝ} {pA eA pC eC : ℝ}
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = finalErr pA eA * case b ∧
      Courts.mass C R.wrong' b = finalErr pC eC * case b)
    (hlt : (finalErr pA eA - finalErr pC eC) * R.stake case < R.burden) : ¬ C.Superior lN lD :=
  R.not_superior_rates h hlt

end ReviewStandard

section CivilService

noncomputable def nBen (a b q : ℝ) : ℝ := a * q - b * q ^ 2 / 2

noncomputable def nSurplus (a b c q : ℝ) : ℝ := nBen a b q - c * q

theorem nSurplus_gap {a b c : ℝ} (hb : 0 < b) (q : ℝ) :
    nSurplus a b c ((a - c) / b) - nSurplus a b c q = b * (q - (a - c) / b) ^ 2 / 2 := by
  unfold nSurplus nBen
  field_simp
  ring

theorem nSurplus_lt {a b c q : ℝ} (hb : 0 < b) (hq : q ≠ (a - c) / b) :
    nSurplus a b c q < nSurplus a b c ((a - c) / b) := by
  have h := nSurplus_gap (a := a) (c := c) hb q
  have : 0 < b * (q - (a - c) / b) ^ 2 / 2 := by
    have : 0 < (q - (a - c) / b) ^ 2 := by positivity [sub_ne_zero.2 hq]
    positivity
  linarith

theorem niskanen_feasible_le {a b c q : ℝ} (hb : 0 < b) (hac : c ≤ a) (hq : 0 ≤ q) (hacc : c * q ≤ nBen a b q) :
    q ≤ 2 * ((a - c) / b) := by
  unfold nBen at hacc
  rw [mul_div_assoc', le_div_iff₀ hb]
  rcases hq.eq_or_lt with rfl | hq
  · nlinarith
  · nlinarith

theorem niskanen_surplus_zero {a b c : ℝ} (hb : 0 < b) : nSurplus a b c (2 * ((a - c) / b)) = 0 := by
  unfold nSurplus nBen
  field_simp
  ring

theorem niskanen_budget_max {a b c : ℝ} (hb : 0 < b) (hac : c ≤ a) (ha2 : a ≤ 2 * c) {q : ℝ} (hq : 0 ≤ q)
    (hacc : c * q ≤ nBen a b q) : nBen a b q ≤ nBen a b (2 * ((a - c) / b)) := by
  have hqN := niskanen_feasible_le hb hac hq hacc
  set qN := 2 * ((a - c) / b) with hN
  have hbN : b * qN = 2 * (a - c) := by rw [hN]; field_simp
  unfold nBen
  have : a * qN - b * qN ^ 2 / 2 - (a * q - b * q ^ 2 / 2) = (qN - q) * (a - b * (qN + q) / 2) := by ring
  have h2 : b * (qN + q) / 2 ≤ a := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.2 hqN) (sub_nonneg.2 h2)]

theorem niskanen {a b c : ℝ} (hb : 0 < b) (hac : c < a) :
    (a - c) / b < 2 * ((a - c) / b) ∧ nSurplus a b c (2 * ((a - c) / b)) = 0 ∧
      nSurplus a b c ((a - c) / b) = (a - c) ^ 2 / (2 * b) ∧ 0 < (a - c) ^ 2 / (2 * b) := by
  have hq : 0 < (a - c) / b := div_pos (by linarith) hb
  refine ⟨by linarith, niskanen_surplus_zero hb, ?_, by positivity [sub_pos.2 hac]⟩
  unfold nSurplus nBen
  field_simp
  ring

theorem niskanen_demand {a b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    (a - c) / b < a / b ∧ nSurplus a b c (a / b) < nSurplus a b c ((a - c) / b) := by
  have h1 : (a - c) / b < a / b := div_lt_div_of_pos_right (by linarith) hb
  exact ⟨h1, nSurplus_lt hb h1.ne'⟩

variable {W : World} {C : Contract W}

theorem bureau_budget_not_justified [Nonempty C.State] {G : Finset W.Being} {lB lL : C.Law} (hTU : C.TU G)
    (hlL : lL ∈ C.feasible) (hout : ∀ s b, b ∉ G → C.welfare lB s b ≤ C.welfare lL s b) {base : C.State → ℝ}
    {a b c q : ℝ} (hb : 0 < b) (hq : q ≠ (a - c) / b) (hB : ∀ s, C.total G lB s = base s + nSurplus a b c q)
    (hL : ∀ s, C.total G lL s = base s + nSurplus a b c ((a - c) / b)) : ¬ C.Justified lB := by
  have hlt := nSurplus_lt (a := a) (c := c) hb hq
  obtain ⟨s⟩ := (inferInstance : Nonempty C.State)
  refine MarketFailures.not_justified_of_total_lt hTU hlL hout (fun s => ?_) ⟨s, ?_⟩
  · rw [hB, hL]; linarith
  · rw [hB, hL]; linarith

theorem merit_le_patronage {ι : Type*} (S : Finset ι) (hS : S.Nonempty) (e w : ι → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i)
    (hw1 : ∑ i ∈ S, w i = 1) : S.inf' hS e ≤ ∑ i ∈ S, w i * e i :=
  calc S.inf' hS e = ∑ i ∈ S, w i * S.inf' hS e := by rw [← Finset.sum_mul, hw1, one_mul]
    _ ≤ ∑ i ∈ S, w i * e i :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (Finset.inf'_le _ hi) (hw i hi)

theorem dependent_official {l : C.Law} {s : C.State} {o : W.Being} (ho : W.actor o) (hs : C.selfish s o)
    {merits forParty : C.Action} (hlt : C.payoffIf l s o merits < C.payoffIf l s o forParty) :
    C.act l s o ≠ merits :=
  Contract.act_ne_of_lt ho hs hlt

theorem neutral_official_on_merits {l : C.Law} {s : C.State} {o : W.Being} (ho : W.actor o) (hs : C.selfish s o)
    {merits : C.Action} (h : ∀ a, a ≠ merits → C.payoffIf l s o a < C.payoffIf l s o merits) :
    C.act l s o = merits :=
  Courts.merits_of_insulated ho hs h

theorem patronage_rate_ge {e β : ℝ} (he : e ≤ 1) (hβ : 0 ≤ β) : e ≤ e + β * (1 - e) := by
  nlinarith [mul_nonneg hβ (by linarith : (0 : ℝ) ≤ 1 - e)]

theorem merit_superior {lP lM : C.Law} (R : Courts.Reform C lP lM) (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {eP eM β : ℝ} (he : eM ≤ eP) (heP : eP ≤ 1) (hβ : 0 ≤ β)
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = (eP + β * (1 - eP)) * case b ∧
      Courts.mass C R.wrong' b = eM * case b)
    (hlt : R.burden < (eP + β * (1 - eP) - eM) * R.stake case) : C.Superior lM lP :=
  R.superior_rates hp h ((he.trans (patronage_rate_ge heP hβ))) hc hlt

end CivilService

section Procurement

noncomputable def vickreyPay (c b m : ℝ) : ℝ := if b < m then m - c else 0

theorem vickrey_truthful (c b m : ℝ) : vickreyPay c b m ≤ vickreyPay c c m := by
  unfold vickreyPay
  by_cases hb : b < m <;> by_cases hc : c < m <;> simp only [hb, hc, ↓reduceIte] <;> linarith

theorem vickrey_rational (c m : ℝ) : 0 ≤ vickreyPay c c m := by
  unfold vickreyPay
  split_ifs with h <;> linarith

theorem vickrey_winner {ι : Type*} [DecidableEq ι] (S : Finset ι) (c : ι → ℝ) (i : ι) (hS : (S.erase i).Nonempty) :
    c i < (S.erase i).inf' hS c ↔ ∀ j ∈ S, j ≠ i → c i < c j := by
  rw [Finset.lt_inf'_iff]
  constructor
  · intro h j hj hji
    exact h j (Finset.mem_erase.2 ⟨hji, hj⟩)
  · intro h j hj
    exact h j (Finset.mem_erase.1 hj).2 (Finset.mem_erase.1 hj).1

noncomputable def fpBid (c : ℝ) : ℝ := (1 + c) / 2

noncomputable def fpWin (x : ℝ) : ℝ := if x < 1 / 2 then 1 else if x ≤ 1 then 2 - 2 * x else 0

theorem first_price_best {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (x : ℝ) :
    (x - c) * fpWin x ≤ (1 - c) ^ 2 / 2 ∧ (fpBid c - c) * fpWin (fpBid c) = (1 - c) ^ 2 / 2 := by
  constructor
  · unfold fpWin
    split_ifs with h1 h2
    · nlinarith [sq_nonneg c]
    · nlinarith [sq_nonneg (x - (1 + c) / 2)]
    · nlinarith [sq_nonneg (1 - c)]
  · unfold fpWin fpBid
    have h1 : ¬ (1 + c) / 2 < 1 / 2 := by linarith
    have h2 : (1 + c) / 2 ≤ 1 := by linarith
    simp only [h1, h2, ↓reduceIte]
    ring

theorem revenue_equivalence (c : ℝ) : fpBid c * (1 - c) = ∫ t in c..1, t := by
  rw [integral_id]
  unfold fpBid
  ring

variable {W : World} {C : Contract W}

theorem rules_superior {G : Finset W.Being} {lD lR : C.Law} {w0 Δ ρ : ℝ} {o : W.Being}
    (h : PublicDebt.Audit C G lD lR w0 Δ ρ (C.bad · o)) (hlt : C.mass * ρ < Δ * Contract.pBad C o)
    (hG : G.Nonempty) (hlR : lR ∈ C.feasible) : C.Superior lR lD ∧ ¬ C.Justified lD :=
  h.superior (by rw [Contract.chanceOf_bad]; exact hlt) hG hlR

theorem rules_prefers {G : Finset W.Being} {lD lR : C.Law} {w0 Δ ρ : ℝ} {o : W.Being}
    (h : PublicDebt.Audit C G lD lR w0 Δ ρ (C.bad · o)) (hle : C.mass * ρ ≤ Δ * Contract.pBad C o) :
    C.Prefers lR lD :=
  h.prefers (by rw [Contract.chanceOf_bad]; exact hle)

theorem discretion_kept [Nonempty C.State] {G : Finset W.Being} {lD lR : C.Law} {w0 Δ ρ : ℝ} {o : W.Being}
    (h : PublicDebt.Audit C G lD lR w0 Δ ρ (C.bad · o)) (hlt : Δ * Contract.pBad C o < C.mass * ρ)
    (hG : G.Nonempty) : ¬ C.Superior lR lD :=
  h.not_superior_of_costly (by rw [Contract.chanceOf_bad]; exact hlt) hG

end Procurement

section Licensing

theorem certification_ge (sH sL : ℝ) : max sH 0 ≤ max (max sH sL) 0 :=
  max_le_max (le_max_left _ _) le_rfl

theorem certification_gt_iff (sH sL : ℝ) : max sH 0 < max (max sH sL) 0 ↔ max sH 0 < sL := by
  constructor
  · intro h
    by_contra hle
    push Not at hle
    have : max (max sH sL) 0 ≤ max sH 0 :=
      max_le (max_le (le_max_left _ _) hle) (le_max_right _ _)
    linarith
  · intro h
    exact lt_of_lt_of_le h ((le_max_right _ _).trans (le_max_left _ _))

theorem licensing_better_iff_harm {sH sL h : ℝ} : sL - h < max sH 0 ↔ sL - max sH 0 < h := by
  constructor <;> intro h' <;> linarith

theorem uninformed_licensing_iff {lam sH sL : ℝ} (hl1 : lam < 1) :
    lam * sH + (1 - lam) * sL < sH ↔ sL < sH := by
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

theorem board_restricts {a b c : ℝ} (hb : 0 < b) (hac : c < a) :
    (∀ q, (a - b * q - c) * q ≤ (a - b * ((a - c) / (2 * b)) - c) * ((a - c) / (2 * b))) ∧
      (a - c) / (2 * b) < (a - c) / b ∧ 0 < (a - c) ^ 2 / (8 * b) := by
  have h := MarketFailures.linear_monopoly (a := a) (b := b) (c := c) (qM := (a - c) / (2 * b))
    (qE := (a - c) / b) hb hac (by field_simp) (by field_simp)
  exact ⟨h.1, h.2.2.1, h.2.2.2.2.2⟩

variable {W : World} {C : Contract W}

structure Informed (C : Contract W) (lL lC : C.Law) : Prop where
  no_worse : ∀ s b, C.welfare lL s b ≤ C.welfare lC s b
  some_gain : ∃ s b, C.welfare lL s b < C.welfare lC s b

theorem Informed.licensing_not_justified {lL lC : C.Law} (h : Informed C lL lC) (hlC : lC ∈ C.feasible) :
    ¬ C.Justified lL :=
  Contract.not_justified_of_better hlC h.no_worse h.some_gain

theorem Informed.superior {lL lC : C.Law} (h : Informed C lL lC) : C.Superior lC lL :=
  Contract.superior_of_paretoBetter ⟨h.no_worse, h.some_gain⟩

end Licensing

section Production

noncomputable def hsv (σ θ x : ℝ) : ℝ := (σ - θ) * x - x ^ 2 / 2

theorem contractor_choice (σ x : ℝ) : σ * x - x ^ 2 / 2 ≤ σ * σ - σ ^ 2 / 2 := by
  nlinarith [sq_nonneg (x - σ)]

theorem employee_choice (lam σ x : ℝ) : lam * σ * x - x ^ 2 / 2 ≤ lam * σ * (lam * σ) - (lam * σ) ^ 2 / 2 := by
  nlinarith [sq_nonneg (x - lam * σ)]

theorem efficient_choice (σ θ x : ℝ) : hsv σ θ x ≤ hsv σ θ (σ - θ) := by
  unfold hsv
  nlinarith [sq_nonneg (x - (σ - θ))]

theorem hsv_gap (σ θ lam : ℝ) : hsv σ θ (lam * σ) - hsv σ θ σ = (1 - lam) * σ * (θ - (1 - lam) * σ / 2) := by
  unfold hsv
  ring

theorem public_better_iff {σ θ lam : ℝ} (hσ : 0 < σ) (hl : lam < 1) :
    hsv σ θ σ < hsv σ θ (lam * σ) ↔ (1 - lam) * σ / 2 < θ := by
  have h := hsv_gap σ θ lam
  have hpos : 0 < (1 - lam) * σ := mul_pos (by linarith) hσ
  constructor
  · intro hlt
    have : 0 < (1 - lam) * σ * (θ - (1 - lam) * σ / 2) := by linarith
    have := pos_of_mul_pos_right this hpos.le
    linarith
  · intro hθ
    have : 0 < (1 - lam) * σ * (θ - (1 - lam) * σ / 2) := mul_pos hpos (by linarith)
    linarith

theorem contractor_overcuts {σ θ : ℝ} (hθ : 0 < θ) : σ - θ < σ := by linarith

theorem contractible_private_best (σ θ lam : ℝ) :
    (∀ x, (σ - θ) * x - x ^ 2 / 2 ≤ (σ - θ) * (σ - θ) - (σ - θ) ^ 2 / 2) ∧
      hsv σ θ (lam * σ) ≤ hsv σ θ (σ - θ) :=
  ⟨fun x => contractor_choice (σ - θ) x, efficient_choice σ θ _⟩

variable {W : World} {C : Contract W}

theorem contracting_out_not_justified [Nonempty C.State] {G : Finset W.Being} {lK lG : C.Law} (hTU : C.TU G)
    (hlG : lG ∈ C.feasible) (hout : ∀ s b, b ∉ G → C.welfare lK s b ≤ C.welfare lG s b) {base : C.State → ℝ}
    {σ θ lam : ℝ} (hσ : 0 < σ) (hl : lam < 1) (hθ : (1 - lam) * σ / 2 < θ)
    (hK : ∀ s, C.total G lK s = base s + hsv σ θ σ) (hG : ∀ s, C.total G lG s = base s + hsv σ θ (lam * σ)) :
    ¬ C.Justified lK := by
  have hlt := (public_better_iff hσ hl).2 hθ
  obtain ⟨s⟩ := (inferInstance : Nonempty C.State)
  refine MarketFailures.not_justified_of_total_lt hTU hlG hout (fun s => ?_) ⟨s, ?_⟩
  · rw [hK, hG]; linarith
  · rw [hK, hG]; linarith

theorem public_not_justified_of_contractible [Nonempty C.State] {G : Finset W.Being} {lK lG : C.Law}
    (hTU : C.TU G) (hlK : lK ∈ C.feasible) (hout : ∀ s b, b ∉ G → C.welfare lG s b ≤ C.welfare lK s b)
    {base : C.State → ℝ} {σ θ lam : ℝ} (hne : lam * σ ≠ σ - θ)
    (hK : ∀ s, C.total G lK s = base s + hsv σ θ (σ - θ)) (hG : ∀ s, C.total G lG s = base s + hsv σ θ (lam * σ)) :
    ¬ C.Justified lG := by
  have hlt : hsv σ θ (lam * σ) < hsv σ θ (σ - θ) := by
    have h := efficient_choice σ θ (lam * σ)
    rcases h.lt_or_eq with h | h
    · exact h
    · exfalso
      have e : hsv σ θ (σ - θ) - hsv σ θ (lam * σ) = (lam * σ - (σ - θ)) ^ 2 / 2 := by unfold hsv; ring
      have : (lam * σ - (σ - θ)) ^ 2 / 2 = 0 := by rw [← e, h, sub_self]
      have : lam * σ - (σ - θ) = 0 := by nlinarith [sq_nonneg (lam * σ - (σ - θ))]
      exact hne (by linarith)
  obtain ⟨s⟩ := (inferInstance : Nonempty C.State)
  refine MarketFailures.not_justified_of_total_lt hTU hlK hout (fun s => ?_) ⟨s, ?_⟩
  · rw [hK, hG]; linarith
  · rw [hK, hG]; linarith

end Production

namespace Models

open Worlds (mk3 mk3_value mk3_badMinority mk3_justified_iff badJ card_badJ)
open Worlds.Two3 (M M_badMinority M_justified_iff M_value M_mass M_pBad sum_states disj0_12 disj0_2 M_verdict)

variable {kd : Fin 3 → Kind} {hna : ∀ b, kd b ≠ .animal}

open Classical in

theorem M_courtsMass (w : Bool → Fin 3 × Unit → Fin 3 → ℝ) (E : Fin 3 × Unit → Fin 3 → Prop) (b : Fin 3) :
    Courts.mass (M (kd := kd) (hna := hna) w) E b =
      (if E (0, ()) b then 1 else 0) + (if E (1, ()) b then 1 else 0) + (if E (2, ()) b then 1 else 0) := by
  unfold Courts.mass
  exact sum_states (fun s => if E s b then (1 : ℝ) else 0)

noncomputable def wEC (l : Bool) (s : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  if b = 0 then (if l then -1 else (if s.1 = 0 then -2 else -1))
  else (if l then (if s.1 = 0 then -1 / 2 else 0) else 0)

noncomputable def ecEC : ErrorComp (M (kd := kd) (hna := hna) wEC) false true where
  injured := {0}
  payers := {1, 2}
  disjoint := disj0_12
  t := -1
  w _ := -1
  L _ := 1
  k _ := 1
  w_le _ _ := le_rfl
  k_nonneg _ := zero_le_one
  k_le _ _ := le_rfl
  err s _ := s.1 = 0
  found s _ := s.1 = 0
  found_err _ _ h := h
  injured_l s b hb := by
    rw [Finset.mem_singleton.1 hb]
    rcases s with ⟨j, u⟩
    change wEC false (j, u) 0 = _
    fin_cases j <;> norm_num [wEC]
  injured_l' s b hb := by
    rw [Finset.mem_singleton.1 hb]
    rcases s with ⟨j, u⟩
    change wEC true (j, u) 0 = wEC false (j, u) 0 + _
    fin_cases j <;> norm_num [wEC]
  tax s _ := if s.1 = 0 then 1 / 2 else 0
  tax_nonneg s _ := by split_ifs <;> norm_num
  payer_l' s j hj := by
    rcases s with ⟨i, u⟩
    change wEC true (i, u) j = wEC false (i, u) j - _
    have hj0 : j ≠ 0 := by intro h; subst h; simp at hj
    fin_cases i <;> norm_num [wEC, hj0]
  other s b hb hj := by
    exfalso
    fin_cases b <;> simp_all

theorem ecEC_progressive : (ecEC (kd := kd) (hna := hna)).toTransfer.Progressive := by
  intro s j hj
  rcases s with ⟨i, u⟩
  change (-1 : ℝ) ≤ wEC true (i, u) j
  have hj0 : j ≠ 0 := by intro h; subst h; simp [ErrorComp.toTransfer, ecEC] at hj
  fin_cases i <;> norm_num [wEC, hj0]

theorem ecEC_relief : (ecEC (kd := kd) (hna := hna)).toTransfer.relief = 1 := by
  rw [ErrorComp.relief_eq]
  change ∑ b ∈ ({0} : Finset (Fin 3)), (1 : ℝ) * (1 * Courts.mass (M (kd := kd) (hna := hna) wEC)
    (fun s _ => s.1 = 0) b) = 1
  rw [Finset.sum_singleton, M_courtsMass]
  norm_num

theorem ecEC_levy : (ecEC (kd := kd) (hna := hna)).toTransfer.levy = 1 := by
  change ∑ j ∈ ({1, 2} : Finset (Fin 3)), (1 : ℝ) * ∑ s : Fin 3 × Unit, (1 : ℝ) *
    (if s.1 = 0 then 1 / 2 else 0) = 1
  rw [Finset.sum_pair (by decide), sum_states]
  norm_num

theorem ec_model :
    BadMinority (M (kd := kd) (hna := hna) wEC) ∧ (ecEC (kd := kd) (hna := hna)).toTransfer.Progressive ∧
      (ecEC (kd := kd) (hna := hna)).toTransfer.levy = (ecEC (kd := kd) (hna := hna)).toTransfer.relief ∧
      (M (kd := kd) (hna := hna) wEC).Justified true ∧ ¬ (M (kd := kd) (hna := hna) wEC).Justified false := by
  have hs : (M (kd := kd) (hna := hna) wEC).Superior true false :=
    ErrorComp.superior _ ecEC_progressive (by rw [ecEC_levy, ecEC_relief]) (by rw [ecEC_relief]; norm_num)
  exact ⟨M_badMinority _, ecEC_progressive, by rw [ecEC_levy, ecEC_relief], M_verdict (l := true) hs⟩

noncomputable def wECr (l : Bool) (s : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  if b = 0 then (if l then 0 else (if s.1 = 0 then -1 else 0))
  else (if l then (if s.1 = 0 then -5 / 2 else -2) else -2)

noncomputable def ecECr : ErrorComp (M (kd := kd) (hna := hna) wECr) false true where
  injured := {0}
  payers := {1, 2}
  disjoint := disj0_12
  t := 0
  w _ := 0
  L _ := 1
  k _ := 1
  w_le _ _ := le_rfl
  k_nonneg _ := zero_le_one
  k_le _ _ := le_rfl
  err s _ := s.1 = 0
  found s _ := s.1 = 0
  found_err _ _ h := h
  injured_l s b hb := by
    rw [Finset.mem_singleton.1 hb]
    rcases s with ⟨j, u⟩
    change wECr false (j, u) 0 = _
    fin_cases j <;> norm_num [wECr]
  injured_l' s b hb := by
    rw [Finset.mem_singleton.1 hb]
    rcases s with ⟨j, u⟩
    change wECr true (j, u) 0 = wECr false (j, u) 0 + _
    fin_cases j <;> norm_num [wECr]
  tax s _ := if s.1 = 0 then 1 / 2 else 0
  tax_nonneg s _ := by split_ifs <;> norm_num
  payer_l' s j hj := by
    rcases s with ⟨i, u⟩
    change wECr true (i, u) j = wECr false (i, u) j - _
    have hj0 : j ≠ 0 := by intro h; subst h; simp at hj
    fin_cases i <;> norm_num [wECr, hj0]
  other s b hb hj := by
    exfalso
    fin_cases b <;> simp_all

theorem ec_progressive_needed :
    BadMinority (M (kd := kd) (hna := hna) wECr) ∧ ¬ (ecECr (kd := kd) (hna := hna)).toTransfer.Progressive ∧
      (M (kd := kd) (hna := hna) wECr).Justified false := by
  refine ⟨M_badMinority _, fun hp => ?_, (M_justified_iff _ false).2 ?_⟩
  · have := hp ((0 : Fin 3), ()) 1 (by simp [ErrorComp.toTransfer, ecECr])
    change (0 : ℝ) ≤ wECr true ((0 : Fin 3), ()) 1 at this
    norm_num [wECr] at this
  · refine Contract.not_superior_of_lt (chooser_min (-2)) (Filter.Eventually.of_forall fun T => ?_)
    rw [M_value, M_value, sum_states, sum_states]
    norm_num [wECr]

noncomputable def wDS (c : ℝ) (l : Bool) (s : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  if b = 0 then (if l then -1 else (if s.1 = 1 then -2 else -1))
  else if b = 2 then (if l then -c else 0) else 0

noncomputable def rDS (c : ℝ) (hc : 0 ≤ c) : Courts.Reform (M (kd := kd) (hna := hna) (wDS c)) false true where
  parties := {0}
  payers := {2}
  disjoint := disj0_2
  t := -1
  w _ := -1
  L _ := 1
  w_le _ _ := le_rfl
  L_nonneg _ _ := zero_le_one
  wrong s _ := s.1 = 1
  wrong' s _ := s.1 = 1 ∧ ¬ True
  party_l s b hb := by
    rw [Finset.mem_singleton.1 hb]
    rcases s with ⟨j, u⟩
    change wDS c false (j, u) 0 = _
    fin_cases j <;> norm_num [wDS]
  party_l' s b hb := by
    rw [Finset.mem_singleton.1 hb]
    rcases s with ⟨j, u⟩
    change wDS c true (j, u) 0 = _
    fin_cases j <;> norm_num [wDS]
  cost _ _ := c
  cost_nonneg _ _ := hc
  payer_l' s j hj := by
    rw [Finset.mem_singleton.1 hj]
    rcases s with ⟨i, u⟩
    change wDS c true (i, u) 2 = wDS c false (i, u) 2 - c
    simp [wDS]
  other s b hb hj := by
    have hb1 : b = 1 := by fin_cases b <;> simp_all
    subst hb1
    rcases s with ⟨i, u⟩
    change wDS c true (i, u) 1 = wDS c false (i, u) 1
    simp [wDS]

theorem rDS_burden (c : ℝ) (hc : 0 ≤ c) : (rDS (kd := kd) (hna := hna) c hc).burden = 3 * c := by
  change ∑ j ∈ ({2} : Finset (Fin 3)), (1 : ℝ) * ∑ s : Fin 3 × Unit, (1 : ℝ) * c = 3 * c
  simp

theorem rDS_gain (c : ℝ) (hc : 0 ≤ c) : (rDS (kd := kd) (hna := hna) c hc).gain = 1 := by
  change ∑ b ∈ ({0} : Finset (Fin 3)), (1 : ℝ) * 1 * (Courts.mass (M (kd := kd) (hna := hna) (wDS c))
    (fun s _ => s.1 = 1) b - Courts.mass (M (kd := kd) (hna := hna) (wDS c)) (fun s _ => s.1 = 1 ∧ ¬ True) b) = 1
  rw [Finset.sum_singleton, M_courtsMass, M_courtsMass]
  norm_num

theorem rDS_progressive {c : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) : (rDS (kd := kd) (hna := hna) c hc).Progressive := by
  intro s j hj
  rw [Finset.mem_singleton.1 hj]
  rcases s with ⟨i, u⟩
  change (-1 : ℝ) ≤ wDS c true (i, u) 2
  simp [wDS]
  exact hc1

theorem ds_model :
    BadMinority (M (kd := kd) (hna := hna) (wDS (1 / 4))) ∧
      (M (kd := kd) (hna := hna) (wDS (1 / 4))).Justified true ∧
      ¬ (M (kd := kd) (hna := hna) (wDS (1 / 4))).Justified false := by
  have hc : (0 : ℝ) ≤ 1 / 4 := by norm_num
  have hs : (M (kd := kd) (hna := hna) (wDS (1 / 4))).Superior true false := by
    refine disclosure_superior (rDS (1 / 4) hc) (det := fun _ => True) (fun _ _ => Iff.rfl)
      (rDS_progressive hc (by norm_num)) ?_
    rw [rDS_burden]
    change 3 * (1 / 4 : ℝ) < ∑ b ∈ ({0} : Finset (Fin 3)), (1 : ℝ) * 1 *
      Courts.mass (M (kd := kd) (hna := hna) (wDS (1 / 4))) (fun s _ => s.1 = 1 ∧ True) b
    rw [Finset.sum_singleton, M_courtsMass]
    norm_num
  exact ⟨M_badMinority _, M_verdict (l := true) hs⟩

theorem privacy_needed :
    BadMinority (M (kd := kd) (hna := hna) (wDS (1 / 2))) ∧
      (M (kd := kd) (hna := hna) (wDS (1 / 2))).Justified false := by
  have hc : (0 : ℝ) ≤ 1 / 2 := by norm_num
  refine ⟨M_badMinority _, (M_justified_iff _ false).2 ?_⟩
  exact privacy_exception (rDS (1 / 2) hc) (by rw [rDS_gain, rDS_burden]; norm_num)

noncomputable def wPR (ρ : ℝ) (l : Bool) (s : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  if b = 2 then 0 else (if l then -ρ else (if s.1 = 2 then -3 else 0))

open Classical in

theorem audit_PR (ρ : ℝ) :
    PublicDebt.Audit (M (kd := kd) (hna := hna) (wPR ρ)) {0, 1} false true 0 3 ρ
      ((M (kd := kd) (hna := hna) (wPR ρ)).bad · 2) where
  none s b hb := by
    rcases s with ⟨i, u⟩
    have hb2 : b ≠ 2 := by intro h; subst h; simp at hb
    change wPR ρ false (i, u) b = if badJ (i, u) 2 then 0 - 3 else 0
    fin_cases i <;> simp [wPR, hb2, badJ]
  audited s b hb := by
    have hb2 : b ≠ 2 := by intro h; subst h; simp at hb
    change wPR ρ true s b = 0 - ρ
    simp [wPR, hb2]
  outside s b hb := by
    have hb2 : b = 2 := by fin_cases b <;> simp_all
    subst hb2
    change wPR ρ true s 2 = wPR ρ false s 2
    simp [wPR]

theorem procurement_model :
    BadMinority (M (kd := kd) (hna := hna) (wPR (1 / 2))) ∧
      (M (kd := kd) (hna := hna) (wPR (1 / 2))).Justified true ∧
      ¬ (M (kd := kd) (hna := hna) (wPR (1 / 2))).Justified false := by
  have h := rules_superior (audit_PR (kd := kd) (hna := hna) (1 / 2)) (by rw [M_mass, M_pBad]; norm_num)
    (by simp) (Set.mem_univ _)
  exact ⟨M_badMinority _, M_verdict (l := true) h.1⟩

theorem discretion_needed :
    BadMinority (M (kd := kd) (hna := hna) (wPR 2)) ∧ (M (kd := kd) (hna := hna) (wPR 2)).Justified false := by
  refine ⟨M_badMinority _, (M_justified_iff _ false).2 ?_⟩
  exact discretion_kept (audit_PR (kd := kd) (hna := hna) 2) (by rw [M_mass, M_pBad]; norm_num) (by simp)

noncomputable def wLC (h : ℝ) (l : Bool) (_ : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  if l then (if b = 2 then -h else -1 / 2) else (if b = 2 then 0 else -1)

theorem licensing_model :
    BadMinority (M (kd := kd) (hna := hna) (wLC 0)) ∧ Informed (M (kd := kd) (hna := hna) (wLC 0)) false true ∧
      (M (kd := kd) (hna := hna) (wLC 0)).Justified true ∧ ¬ (M (kd := kd) (hna := hna) (wLC 0)).Justified false := by
  have hI : Informed (M (kd := kd) (hna := hna) (wLC 0)) false true := by
    refine ⟨fun s b => ?_, ⟨((0 : Fin 3), ()), 0, ?_⟩⟩
    · change wLC 0 false s b ≤ wLC 0 true s b
      fin_cases b <;> norm_num [wLC]
    · change wLC 0 false ((0 : Fin 3), ()) 0 < wLC 0 true ((0 : Fin 3), ()) 0
      norm_num [wLC]
  exact ⟨M_badMinority _, hI, M_verdict (l := true) hI.superior⟩

theorem harm_needed :
    BadMinority (M (kd := kd) (hna := hna) (wLC 2)) ∧ (M (kd := kd) (hna := hna) (wLC 2)).Justified false := by
  refine ⟨M_badMinority _, (M_justified_iff _ false).2 ?_⟩
  refine Contract.not_superior_of_lt chooser_id (Filter.Eventually.of_forall fun T => ?_)
  rw [M_value, M_value, sum_states, sum_states]
  norm_num [wLC]

noncomputable def wST (D : ℝ) (l : Bool) (s : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  if s.1 = 1 then (if l then (if b = 0 then -D else 0) else (if b = 0 then -1 else if b = 1 then -1 / 2 else 0))
  else 0

theorem standing_model :
    BadMinority (M (kd := kd) (hna := hna) (wST 0)) ∧ (M (kd := kd) (hna := hna) (wST 0)).Justified true ∧
      ¬ (M (kd := kd) (hna := hna) (wST 0)).Justified false := by
  classical
  have hnj : ¬ (M (kd := kd) (hna := hna) (wST 0)).Justified false := by
    refine popular_standing_not_justified (C := M (kd := kd) (hna := hna) (wST 0)) (lA := true) (lP := false)
      (G := {0}) (x := 1) (κ := 1) trivial one_pos (by simp) (Set.mem_univ _) (fun s b hb => ?_) (fun s b hb => ?_)
    · rw [Finset.mem_singleton.1 hb]
      rcases s with ⟨i, u⟩
      change wST 0 false (i, u) 0 = wST 0 true (i, u) 0 - if badJ (i, u) 1 then 1 else 0
      fin_cases i <;> norm_num [wST, badJ]
    · rcases s with ⟨i, u⟩
      change wST 0 false (i, u) b ≤ wST 0 true (i, u) b
      fin_cases i <;> fin_cases b <;> norm_num [wST]
  refine ⟨M_badMinority _, (M_justified_iff _ true).2 fun hs => ?_, hnj⟩
  have hs' : ¬ (M (kd := kd) (hna := hna) (wST 0)).Superior false true := by
    intro h
    exact Contract.not_superior_of_le (fun s b => by
      rcases s with ⟨i, u⟩
      change wST 0 false (i, u) b ≤ wST 0 true (i, u) b
      fin_cases i <;> fin_cases b <;> norm_num [wST]) h
  exact hs' hs

theorem standing_needed :
    BadMinority (M (kd := kd) (hna := hna) (wST 2)) ∧ (M (kd := kd) (hna := hna) (wST 2)).Justified false := by
  refine ⟨M_badMinority _, (M_justified_iff _ false).2 ?_⟩
  refine Contract.not_superior_of_lt chooser_id (Filter.Eventually.of_forall fun T => ?_)
  rw [M_value, M_value]
  rw [sum_states, sum_states]
  norm_num [wST]

theorem reform_models :
    BadMinority (ThreeActors.Courts3.CD (1 / 8) (by norm_num) Set.univ) ∧
      (ThreeActors.Courts3.CD (1 / 8) (by norm_num) Set.univ).Superior 1 0 := by
  have hp := ThreeActors.Courts3.RD_progressive (τ := 1 / 8) (by norm_num) (by norm_num) Set.univ
  have hc : ∀ b ∈ (ThreeActors.Courts3.RD (1 / 8) (by norm_num) Set.univ).parties, (0 : ℝ) ≤ (fun _ => (1 : ℝ)) b :=
    fun _ _ => zero_le_one
  have hr := ThreeActors.Courts3.RD_rates (τ := 1 / 8) (by norm_num) Set.univ
  have hb : (ThreeActors.Courts3.RD (1 / 8) (by norm_num) Set.univ).burden = 1 / 8 :=
    ThreeActors.Courts3.RD_burden _ _
  have hs : (ThreeActors.Courts3.RD (1 / 8) (by norm_num) Set.univ).stake (fun _ => 1) = 1 :=
    ThreeActors.Courts3.RD_stake _ _
  have e1 : finalErr (1 / 3) (1 / 4) = 1 / 2 := by norm_num [finalErr]
  have e2 : finalErr (1 / 5) (1 / 16) = 1 / 4 := by norm_num [finalErr]
  refine ⟨ThreeActors.Courts3.court_badMinority _ _ _ _ _ _ _, ?_⟩
  exact de_novo_superior _ hp hc (pA := 1 / 3) (eA := 1 / 4) (pC := 1 / 5) (eC := 1 / 16)
    (fun b hb' => by rw [e1, e2]; exact hr b hb') (by rw [e1, e2]; norm_num) (by rw [e1, e2, hb, hs]; norm_num)

theorem reasons_model : (ThreeActors.Courts3.CD (1 / 8) (by norm_num) Set.univ).Superior 1 0 := by
  have hp := ThreeActors.Courts3.RD_progressive (τ := 1 / 8) (by norm_num) (by norm_num) Set.univ
  have hr := ThreeActors.Courts3.RD_rates (τ := 1 / 8) (by norm_num) Set.univ
  have e1 : Courts.errAfter (3 / 4) (1 / 3) 0 1 = 1 / 2 := by norm_num [errAfter_one]
  have e2 : Courts.errAfter (3 / 4) (2 / 3) 0 1 = 1 / 4 := by norm_num [errAfter_one]
  refine reasons_superior _ hp (case := fun _ => 1) (fun _ _ => zero_le_one) (e := 3 / 4) (r := 1 / 3)
    (r' := 2 / 3) (e' := 0) (e'' := 0) (by norm_num) (by norm_num) (by norm_num) le_rfl
    (fun b hb' => by rw [e1, e2]; exact hr b hb') ?_
  rw [ThreeActors.Courts3.RD_burden, ThreeActors.Courts3.RD_stake]
  norm_num

theorem merit_model : (ThreeActors.Courts3.CD (1 / 8) (by norm_num) Set.univ).Superior 1 0 := by
  have hp := ThreeActors.Courts3.RD_progressive (τ := 1 / 8) (by norm_num) (by norm_num) Set.univ
  have hr := ThreeActors.Courts3.RD_rates (τ := 1 / 8) (by norm_num) Set.univ
  have e1 : (1 / 3 : ℝ) + 1 / 4 * (1 - 1 / 3) = 1 / 2 := by norm_num
  refine merit_superior _ hp (case := fun _ => 1) (fun _ _ => zero_le_one) (eP := 1 / 3) (eM := 1 / 4)
    (β := 1 / 4) (by norm_num) (by norm_num) (by norm_num) (fun b hb' => by rw [e1]; exact hr b hb') ?_
  rw [ThreeActors.Courts3.RD_burden, ThreeActors.Courts3.RD_stake]
  norm_num

@[deprecated (since := "2026-12-11")] alias M := Worlds.Two3.M
@[deprecated (since := "2026-12-11")] alias M_badMinority := Worlds.Two3.M_badMinority
@[deprecated (since := "2026-12-11")] alias M_justified_iff := Worlds.Two3.M_justified_iff
@[deprecated (since := "2026-12-11")] alias M_value := Worlds.Two3.M_value
@[deprecated (since := "2026-12-11")] alias M_mass := Worlds.Two3.M_mass
@[deprecated (since := "2026-12-11")] alias M_pBad := Worlds.Two3.M_pBad
@[deprecated (since := "2026-12-11")] alias sum_states := Worlds.Two3.sum_states
@[deprecated (since := "2026-12-11")] alias disj0_12 := Worlds.Two3.disj0_12
@[deprecated (since := "2026-12-11")] alias disj0_2 := Worlds.Two3.disj0_2
@[deprecated (since := "2026-12-11")] alias M_verdict := Worlds.Two3.M_verdict

end Models

@[deprecated (since := "2026-12-11")] alias ErrorComp := Courts.ErrorComp
@[deprecated (since := "2026-12-11")] alias ErrorComp.toTransfer := Courts.ErrorComp.toTransfer
@[deprecated (since := "2026-12-11")] alias ErrorComp.relief_eq := Courts.ErrorComp.relief_eq
@[deprecated (since := "2026-12-11")] alias ErrorComp.superior := Courts.ErrorComp.superior
@[deprecated (since := "2026-12-11")] alias ErrorComp.uncompensated_not_justified := Courts.ErrorComp.uncompensated_not_justified
@[deprecated (since := "2026-12-11")] alias ErrorComp.prefers_iff := Courts.ErrorComp.prefers_iff
@[deprecated (since := "2026-12-11")] alias mass_le_of_imp := Courts.mass_le_of_imp
@[deprecated (since := "2026-12-11")] alias mass_sub_undetected := Courts.mass_sub_undetected
@[deprecated (since := "2026-12-11")] alias finalErr := Courts.finalErr
@[deprecated (since := "2026-12-11")] alias finalErr_mono := Courts.finalErr_mono
@[deprecated (since := "2026-12-11")] alias capture_eq := Courts.capture_eq
@[deprecated (since := "2026-12-11")] alias chanceOf_bad := Contract.chanceOf_bad

end Lex.Administration
