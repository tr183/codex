import Lex.Treaties
import Lex.Defences
import Lex.Concentration

open Finset Filter

namespace Lex.Peace

open Majority (maj3 maj3_lt)

variable {W : World} {C : Contract W}

section Intervention

def ivalue (q aR H : ℝ) : ℝ := (1 - q) * aR - q * H

theorem intervention_pays_iff {q aR H : ℝ} : 0 < ivalue q aR H ↔ q * H < (1 - q) * aR := by
  unfold ivalue
  constructor <;> intro h <;> linarith

theorem nonintervention_default {q aR H : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hR : aR ≤ 0) (hH : 0 ≤ H) :
    ivalue q aR H ≤ 0 := by
  unfold ivalue
  have h1 : (1 - q) * aR ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hR
  have h2 : 0 ≤ q * H := mul_nonneg hq0 hH
  linarith

theorem rescue_threshold {q a R H : ℝ} (hq1 : q < 1) (ha : 0 < a) :
    0 < ivalue q (a * R) H ↔ q * H / ((1 - q) * a) < R := by
  have hpos : 0 < (1 - q) * a := mul_pos (by linarith) ha
  have e : (1 - q) * (a * R) = R * ((1 - q) * a) := by ring
  rw [intervention_pays_iff, e, div_lt_iff₀ hpos]

theorem ivalue_anti {q q' aR H : ℝ} (hq : q' ≤ q) (h : 0 ≤ aR + H) : ivalue q aR H ≤ ivalue q' aR H := by
  unfold ivalue
  nlinarith [mul_nonneg (sub_nonneg.2 hq) h]

theorem ivalue_strictAnti {q q' aR H : ℝ} (hq : q' < q) (h : 0 < aR + H) : ivalue q aR H < ivalue q' aR H := by
  unfold ivalue
  nlinarith [mul_pos (sub_pos.2 hq) h]

theorem maj3_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : 0 ≤ maj3 p := by
  unfold maj3
  nlinarith [mul_nonneg (mul_nonneg h0 h0) (by linarith : (0 : ℝ) ≤ 3 - 2 * p)]

theorem body_beats_unilateral {p aR H : ℝ} (h0 : 0 < p) (h1 : p < 1 / 2) (h : 0 < aR + H) :
    ivalue p aR H < ivalue (maj3 p) aR H :=
  ivalue_strictAnti (maj3_lt h0 h1) h

def concur2 (p aR H : ℝ) : ℝ := (1 - p) ^ 2 * aR - p ^ 2 * H

theorem concur2_sub (p aR H : ℝ) : concur2 p aR H - ivalue p aR H = p * (1 - p) * (H - aR) := by
  unfold concur2 ivalue
  ring

theorem veto_iff {p aR H : ℝ} (h0 : 0 < p) (h1 : p < 1) : ivalue p aR H < concur2 p aR H ↔ aR < H := by
  have e := concur2_sub p aR H
  have hp : 0 < p * (1 - p) := mul_pos h0 (by linarith)
  constructor
  · intro h
    by_contra hc
    nlinarith [mul_nonneg hp.le (sub_nonneg.2 (not_lt.1 hc))]
  · intro h
    nlinarith [mul_pos hp (sub_pos.2 h)]

theorem no_G_no_gain (aR H : ℝ) : ivalue (maj3 0) aR H = ivalue 0 aR H := by
  unfold maj3
  norm_num

theorem unilateral_not_justified {i t : W.Being} {lU lB : C.Law} (h : Contract.Harms C i t lU lB)
    (hi : W.actor i) (hB : lB ∈ C.feasible) : C.Superior lB lU ∧ ¬ C.Justified lU :=
  ⟨h.superior hi, h.not_justified hi hB⟩

theorem atrocity_not_tolerated {g t : W.Being} {lN lB : C.Law} (h : Contract.Harms C g t lN lB)
    (hg : W.actor g) (hB : lB ∈ C.feasible) : C.Superior lB lN ∧ ¬ C.Justified lN :=
  ⟨h.superior hg, h.not_justified hg hB⟩

theorem same_control_adds_nothing {holder : C.Office → W.Being} {l l' : C.Law} (R : Checks.Remedy C holder l l')
    (h : holder R.checking = holder R.acting) : ¬ C.Superior l' l :=
  Treaties.self_judging_not_superior R h

end Intervention

section SelfDefence

theorem polity_defence_superior {lN lD : C.Law} {att vic : C.State → W.Being} (h : Contract.PairShift C lN lD att vic)
    (hD : lD ∈ C.feasible) : C.Superior lD lN ∧ ¬ C.Justified lN :=
  ⟨Defences.defence_superior h, Defences.no_defence_not_justified h hD⟩

theorem collective_defence {lN lD : C.Law} {att vic : C.State → W.Being} (h : Contract.PairShift C lN lD att vic)
    (hD : lD ∈ C.feasible) : C.Superior lD lN ∧ ¬ C.Justified lN :=
  Defences.defence_of_others h hD

theorem excess_force_not_justified {k t : W.Being} {lX lD : C.Law} (h : Contract.Harms C k t lX lD)
    (hk : W.actor k) (hD : lD ∈ C.feasible) : C.Superior lD lX ∧ ¬ C.Justified lX :=
  Treaties.countermeasure_excess h hk hD

theorem anticipatory_iff {d h μ : ℝ} (hd : 0 ≤ d) (hh : 0 < h) (hμ : 0 ≤ μ) :
    Defences.Defends (Defences.reasonableLiab d h μ) μ h ↔ Defences.handBelief d h ≤ μ :=
  Defences.reasonable_defends_iff hd hh hμ

theorem handBelief_anti {d h h' : ℝ} (hd : 0 ≤ d) (hh : 0 < h) (hh' : h ≤ h') :
    Defences.handBelief d h' ≤ Defences.handBelief d h := by
  unfold Defences.handBelief
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_nonneg hd (sub_nonneg.2 hh')]

theorem remote_threshold {d h ε : ℝ} (hd : 0 < d) (hε : 0 < ε) (hh : 0 < h) (hsmall : h ≤ ε * d) :
    1 / (1 + ε) ≤ Defences.handBelief d h := by
  unfold Defences.handBelief
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem pretext_claim {d h g : ℝ} (hd : 0 ≤ d) (hh : 0 < h) (hg : 0 < g) :
    Defences.reasonableLiab d h 1 = 0 ∧ 0 < g - Defences.reasonableLiab d h 1 :=
  Defences.subjective_claim_undeters hd hh hg

theorem preventive_war_not_justified {lW lP : C.Law} {d : C.State → W.Being → ℝ} (h : International.War C lW lP d)
    (hP : lP ∈ C.feasible) : ¬ C.Justified lW :=
  h.not_justified hP

end SelfDefence

section Causes

def screenGain (r κ vS vW : ℝ) : ℝ := (1 - r) * (vS - vW) - r * κ

theorem screen_identity (r κ vS vW : ℝ) :
    (1 - r) * (1 - vW) + r * (1 - vS - κ) - (1 - vS) = screenGain r κ vS vW := by
  unfold screenGain
  ring

theorem war_from_information_iff {r κ vS vW : ℝ} :
    0 < screenGain r κ vS vW ↔ r * κ < (1 - r) * (vS - vW) := by
  unfold screenGain
  constructor <;> intro h <;> linarith

theorem misrepresent_pays {vS vW : ℝ} (h : vW < vS) : 0 < vS - vW := sub_pos.2 h

theorem verification_gain (r κ vS vW : ℝ) :
    ((1 - r) * (1 - vW) + r * (1 - vS)) - ((1 - r) * (1 - vW) + r * (1 - vS - κ)) = r * κ := by
  ring

theorem verified_ge_safe {r vS vW : ℝ} (hr : r ≤ 1) (h : vW ≤ vS) :
    1 - vS ≤ (1 - r) * (1 - vW) + r * (1 - vS) := by
  nlinarith [mul_nonneg (sub_nonneg.2 hr) (sub_nonneg.2 h)]

theorem information_war_numbers :
    0 < screenGain (1 / 4) (1 / 10) (1 / 2) (1 / 4) ∧ ∃ x : ℝ, 1 / 2 - 1 / 20 < x ∧ x < 1 / 2 + 1 / 20 := by
  refine ⟨by unfold screenGain; norm_num, International.bargaining_range_nonempty (by norm_num)⟩

theorem best_peace {δ x0 p1 : ℝ} (hδ1 : δ ≤ 1) (hx : x0 ≤ 1) :
    (1 - δ) * x0 + δ * (1 - p1) ≤ 1 - δ * p1 := by
  nlinarith [mul_nonneg (sub_nonneg.2 hδ1) (sub_nonneg.2 hx)]

theorem shift_war_iff {δ p0 p1 cB : ℝ} : 1 - δ * p1 < 1 - p0 - cB ↔ cB < δ * p1 - p0 := by
  constructor <;> intro h <;> linarith

theorem slow_shift_no_war {δ p0 p1 cB : ℝ} (hδ1 : δ ≤ 1) (hp1 : 0 ≤ p1) (hslow : p1 - p0 ≤ cB) :
    ¬ (1 - δ * p1 < 1 - p0 - cB) := by
  rw [shift_war_iff, not_lt]
  nlinarith [mul_le_mul_of_nonneg_right hδ1 hp1]

theorem guarantee_no_war {δ p0 cB : ℝ} (hδ1 : δ ≤ 1) (hp0 : 0 ≤ p0) (hc : 0 ≤ cB) :
    ¬ (1 - δ * p0 < 1 - p0 - cB) :=
  slow_shift_no_war hδ1 hp0 (by linarith)

theorem shift_war_numbers :
    (1 : ℝ) - 9 / 10 * (9 / 10) < 1 - 1 / 5 - 1 / 10 ∧ ¬ ((1 : ℝ) - 9 / 10 * (3 / 10) < 1 - 1 / 5 - 1 / 10) := by
  constructor <;> norm_num

theorem remedy_paretoBetter {lW lP : C.Law} {d : C.State → W.Being → ℝ} (h : International.War C lW lP d) :
    C.ParetoBetter lP lW :=
  h.paretoBetter

theorem war_not_justified {lW lP : C.Law} {d : C.State → W.Being → ℝ} (h : International.War C lW lP d)
    (hP : lP ∈ C.feasible) : ¬ C.Justified lW :=
  h.not_justified hP

theorem remedy_prefers {lN lS : C.Law} {w V c : W.Being → ℝ} (h : International.Security C lN lS w V c) :
    C.Prefers lS lN :=
  h.prefers

theorem remedy_superior {lN lS : C.Law} {w V c : W.Being → ℝ} (h : International.Security C lN lS w V c)
    (hstrict : ∃ b, ∑ s ∈ C.states, C.prob s * C.welfare lN s b < ∑ s ∈ C.states, C.prob s * (w b - c b)) :
    C.Superior lS lN :=
  h.superior hstrict

end Causes

section Credibility

theorem guarantor_credible_iff {c v δ : ℝ} (hδ1 : δ < 1) :
    c ≤ δ / (1 - δ) * v ↔ (1 - δ) * c ≤ δ * v :=
  Treaties.self_enforcing_iff hδ1

theorem single_cannot {κ : Domain → ℝ} {l : C.Law} (h : C.Deconcentrated κ l) {F : ℝ} (hF : κ .force < F)
    (s : C.State) (x : W.Being ⊕ W.Entity) : C.power l s .force x < F :=
  lt_of_le_of_lt (h s .force x) hF

theorem pool_needs {κ : Domain → ℝ} {l : C.Law} (h : C.Deconcentrated κ l) (s : C.State)
    (S : Finset (W.Being ⊕ W.Entity)) {F : ℝ} (hF : F ≤ ∑ x ∈ S, C.power l s .force x) :
    F ≤ S.card * κ .force := by
  have := Finset.sum_le_card_nsmul S (fun x => C.power l s .force x) (κ .force) (fun x _ => h s .force x)
  rw [nsmul_eq_mul] at this
  linarith

theorem volunteers_less_credible {ι : Type*} [DecidableEq ι] {S : Finset ι} {π : ι → ℝ}
    (h0 : ∀ i ∈ S, 0 ≤ π i) (h1 : ∀ i ∈ S, π i ≤ 1) {j : ι} (hj : j ∈ S) : ∏ i ∈ S, π i ≤ π j := by
  rw [← Finset.mul_prod_erase S π hj]
  have hle : ∏ i ∈ S.erase j, π i ≤ 1 :=
    Finset.prod_le_one₀ (fun i hi => h0 i (Finset.mem_of_mem_erase hi)) fun i hi => h1 i (Finset.mem_of_mem_erase hi)
  nlinarith [h0 j hj]

theorem coalition_undeters {ι : Type*} [DecidableEq ι] {S : Finset ι} {π : ι → ℝ}
    (h0 : ∀ i ∈ S, 0 ≤ π i) (h1 : ∀ i ∈ S, π i ≤ 1) {j : ι} (hj : j ∈ S) {g k : ℝ} (hgk : 0 < g + k)
    (hw : π j < g / (g + k)) : 0 < International.attackGain (∏ i ∈ S, π i) g k :=
  International.undeterred hgk (lt_of_le_of_lt (volunteers_less_credible h0 h1 hj) hw)

theorem pooled_more_credible {p : ℝ} (h0 : 0 < p) (h1 : p < 1 / 2) : 1 - p < 1 - maj3 p := by
  linarith [maj3_lt h0 h1]

theorem pooled_deters_iff {p g k : ℝ} (hgk : 0 < g + k) :
    International.attackGain (1 - maj3 p) g k ≤ 0 ↔ g / (g + k) ≤ 1 - maj3 p := by
  unfold Lex.International.attackGain
  rw [← Chooser.two_error_le_iff hgk]
  constructor <;> intro h <;> linarith

theorem pooled_security_superior {lN lS : C.Law} {w V c : W.Being → ℝ} (h : International.Security C lN lS w V c)
    (hstrict : ∃ b, ∑ s ∈ C.states, C.prob s * C.welfare lN s b < ∑ s ∈ C.states, C.prob s * (w b - c b)) :
    C.Superior lS lN :=
  h.superior hstrict

end Credibility

section Sanctions

theorem comprehensive_multiplier {σ D : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hD : 0 ≤ D) : D ≤ D / σ := by
  rw [le_div_iff₀ hσ0]
  nlinarith

theorem bystander_burden {σ D : ℝ} (hσ0 : 0 < σ) : D / σ - D = D * (1 - σ) / σ := by
  field_simp

theorem targeted_same_deterrence {σ D g π : ℝ} (hσ0 : 0 < σ) : g ≤ π * (σ * (D / σ)) ↔ g ≤ π * D := by
  rw [mul_div_cancel₀ D hσ0.ne']

theorem targeted_sanctions_superior [Nonempty C.State] {H R : Finset W.Being} {lP lT : C.Law} {σ : ℝ}
    (hP : ∀ s, ∀ b ∈ H, b ∉ R → C.welfare lP s b = C.welfare lT s b - σ)
    (hsame : ∀ s b, (b ∉ H ∨ b ∈ R) → C.welfare lP s b = C.welfare lT s b) (hσ : 0 < σ)
    (hne : ∃ b ∈ H, b ∉ R) (hlT : lT ∈ C.feasible) : C.Superior lT lP ∧ ¬ C.Justified lP :=
  Treaties.targeted_countermeasure hP hsame hσ hne hlT

theorem comprehensive_fails_step0 {lP lT : C.Law} (hT : lT ∈ C.feasible) {s : C.State} {b : W.Being}
    (hless : C.suffering lT s b < C.suffering lP s b) (hnc : ¬ C.consents lP s b)
    (hexp : C.expWelfare lP b < C.expWelfare lT b)
    (hno : ∀ b', Contract.expSuffering C lT b' < Contract.expSuffering C lP b) : ¬ C.ProtectsExAnte lP :=
  Contract.not_protectsExAnte_of hT hless hnc hexp hno

theorem comprehensive_fails_veiled {lP lT : C.Law} (hT : lT ∈ C.feasible)
    (hle : ∀ s b, C.suffering lT s b ≤ C.suffering lP s b) {s : C.State} {b : W.Being}
    (hless : C.suffering lT s b < C.suffering lP s b) (hnc : ¬ C.consents lP s b) : ¬ C.VeiledProtects lP :=
  Contract.not_veiledProtects_of_lt hT hle hless hnc

theorem comprehensive_not_in_cascade (I : Institutions C) (t : ℝ) (hex : ∃ l', C.Justified l' ∧ C.VeiledProtects l')
    {lP : C.Law} (hl : ¬ C.VeiledProtects lP) : lP ∉ Contract.Cascade C I t :=
  Contract.not_mem_cascade_of_not_protects I t hex hl

theorem listing_review_superior {holder : C.Office → W.Being} {l l' : C.Law} (R : Checks.Remedy C holder l l')
    (hp : R.Progressive) (hw : R.Worth) : C.Superior l' l :=
  Treaties.tribunal_superior R hp hw

end Sanctions

namespace Models

open Worlds.Tab3

def wI (l s b : Fin 3) : ℝ :=
  if b = 2 ∧ s = 1 ∧ l = 0 then -4 else if b = 2 ∧ s = 1 then -2 else if b = 2 ∧ s = 0 ∧ l = 1 then -3 else -1

theorem wI_le (l s b : Fin 3) : wI l s b ≤ 0 := by
  unfold wI; split_ifs <;> norm_num

theorem intervention_model :
    Contract.Harms (mk3 (Fin 3) wI wI_le) 0 2 1 2 ∧ Contract.Harms (mk3 (Fin 3) wI wI_le) 1 2 0 2 ∧
      (mk3 (Fin 3) wI wI_le).Justified 2 ∧ ¬ (mk3 (Fin 3) wI wI_le).Justified 1 ∧
      ¬ (mk3 (Fin 3) wI wI_le).Justified 0 := by
  have hU : Contract.Harms (mk3 (Fin 3) wI wI_le) 0 2 1 2 := by
    refine ⟨fun s => ?_, fun s hs => ?_, fun s c hc => ?_⟩
    · rw [welfare_mk3, welfare_mk3]; fin_cases s <;> norm_num [wI]
    · rw [bad_mk3] at hs
      subst hs
      rw [welfare_mk3, welfare_mk3]; norm_num [wI]
    · rw [welfare_mk3, welfare_mk3]; fin_cases s <;> fin_cases c <;> simp_all [wI]
  have hN : Contract.Harms (mk3 (Fin 3) wI wI_le) 1 2 0 2 := by
    refine ⟨fun s => ?_, fun s hs => ?_, fun s c hc => ?_⟩
    · rw [welfare_mk3, welfare_mk3]; fin_cases s <;> norm_num [wI]
    · rw [bad_mk3] at hs
      subst hs
      rw [welfare_mk3, welfare_mk3]; norm_num [wI]
    · rw [welfare_mk3, welfare_mk3]; fin_cases s <;> fin_cases c <;> simp_all [wI]
  refine ⟨hU, hN, ⟨Set.mem_univ _, fun l' _ => Contract.not_superior_of_le fun s b => ?_⟩,
    (hU.not_justified trivial (Set.mem_univ _)), (hN.not_justified trivial (Set.mem_univ _))⟩
  rw [welfare_mk3, welfare_mk3]
  fin_cases l' <;> fin_cases s <;> fin_cases b <;> norm_num [wI]

def wK (l : Bool) (s b : Fin 3) : ℝ := if b = 2 ∧ s = 1 then (if l = true then -3 else -2) else -1

theorem wK_le (l : Bool) (s b : Fin 3) : wK l s b ≤ 0 := by
  unfold wK; split_ifs <;> norm_num

theorem rescue_needs_net_gain : (mk3 Bool wK wK_le).Justified false ∧ ¬ (mk3 Bool wK wK_le).Justified true := by
  refine ⟨justified_bool (φ := id) chooser_id ?_, Contract.not_justified_of_better (Set.mem_univ false)
    (fun s b => ?_) ⟨1, 2, ?_⟩⟩
  · norm_num [Fin.sum_univ_three, wK]
  · rw [welfare_mk3, welfare_mk3]; fin_cases s <;> fin_cases b <;> norm_num [wK]
  · rw [welfare_mk3, welfare_mk3]; norm_num [wK]

def wD (l : Bool) (s b : Fin 3) : ℝ := if l = true then (if b = s then -2 else -1) else (if b = s + 1 then -3 else -1)

theorem wD_le (l : Bool) (s b : Fin 3) : wD l s b ≤ 0 := by
  unfold wD; split_ifs <;> norm_num

theorem defence_model :
    Contract.PairShift (mk3 Bool wD wD_le) false true (fun s => s) (fun s => s + 1) ∧
      ¬ (mk3 Bool wD wD_le).Justified false := by
  have h : Contract.PairShift (mk3 Bool wD wD_le) false true (fun s => s) (fun s => s + 1) := by
    refine ⟨fun s => ?_, fun s => rfl, fun s => Or.inr ?_, fun s b h1 h2 => ?_, ⟨0, Or.inl ?_⟩⟩
    · fin_cases s <;> decide
    · rw [welfare_mk3, welfare_mk3, welfare_mk3, welfare_mk3]
      fin_cases s <;> simp (config := {decide := true}) [wD] <;> norm_num
    · rw [welfare_mk3, welfare_mk3]
      simp [wD, h1, h2]
    · rw [welfare_mk3, welfare_mk3, welfare_mk3, welfare_mk3]
      norm_num [wD]
  exact ⟨h, (polity_defence_superior h (Set.mem_univ _)).2⟩

def wS (l : Bool) (_s b : Fin 3) : ℝ := if l = true ∧ b = 2 then -2 else -1

theorem wS_le (l : Bool) (s b : Fin 3) : wS l s b ≤ 0 := by
  unfold wS; split_ifs <;> norm_num

theorem sanctions_model :
    ¬ (mk3 Bool wS wS_le).Justified true ∧ ¬ (mk3 Bool wS wS_le).ProtectsExAnte true := by
  refine ⟨(targeted_sanctions_superior (C := mk3 Bool wS wS_le) (H := {1, 2}) (R := {1}) (lP := true) (lT := false)
    (σ := 1) (fun s b hb hR => ?_) (fun s b hb => ?_) one_pos ⟨2, by simp, by simp⟩ (Set.mem_univ _)).2, ?_⟩
  · rw [welfare_mk3, welfare_mk3]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb hR
    rcases hb with rfl | rfl
    · exact absurd rfl hR
    · norm_num [wS]
  · rw [welfare_mk3, welfare_mk3]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    unfold wS
    split_ifs with h1 h2 <;> simp_all
  · refine comprehensive_fails_step0 (lT := false) (Set.mem_univ _) (s := 0) (b := 2) ?_ (fun h => h) ?_ fun b' => ?_
    · show -wS false 0 2 < -wS true 0 2
      norm_num [wS]
    · show ∑ s : Fin 3, 1 * -(-wS true s 2) < ∑ s : Fin 3, 1 * -(-wS false s 2)
      norm_num [Fin.sum_univ_three, wS]
    · show ∑ s : Fin 3, 1 * -wS false s b' < ∑ s : Fin 3, 1 * -wS true s 2
      fin_cases b' <;> norm_num [Fin.sum_univ_three, wS]

end Models

@[deprecated (since := "2026-12-11")] alias maj3 := Majority.maj3
@[deprecated (since := "2026-12-11")] alias maj3_lt := Majority.maj3_lt

end Lex.Peace
