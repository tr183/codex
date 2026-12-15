import Lex.Defences
import Lex.AIGovernance

open Finset Filter

namespace Lex.WarLaw

open Contract (superior_irrefl superior_asymm not_superior_of_lt superior_of_paretoBetter Spares half_le_bound_iff)

section Spares

variable {W : World} {C : Contract W}

theorem restraint_superior {lU lR : C.Law} {d : C.State → W.Being → ℝ} (h : Spares C lU lR d)
    (hR : lR ∈ C.feasible) : C.Superior lR lU ∧ ¬ C.Justified lU :=
  ⟨h.superior, h.not_justified hR⟩

theorem superfluous_rejected {lW lB : C.Law} {d : C.State → W.Being → ℝ} (h : Spares C lW lB d)
    (hB : lB ∈ C.feasible) : C.Superior lB lW ∧ ¬ C.Justified lW :=
  ⟨h.superior, h.not_justified hB⟩

theorem reprisals_rejected {lRep lInd : C.Law} {d : C.State → W.Being → ℝ} (h : Spares C lRep lInd d)
    (hI : lInd ∈ C.feasible) : C.Superior lInd lRep ∧ ¬ C.Justified lRep :=
  ⟨h.superior, h.not_justified hI⟩

theorem capture_superior {lK lC : C.Law} {d : C.State → W.Being → ℝ} (h : Spares C lK lC d)
    (hC : lC ∈ C.feasible) : C.Superior lC lK ∧ ¬ C.Justified lK :=
  ⟨h.superior, h.not_justified hC⟩

theorem autonomy_superior {lX lY : C.Law} {d : C.State → W.Being → ℝ} (h : Spares C lX lY d)
    (hY : lY ∈ C.feasible) : C.Superior lY lX ∧ ¬ C.Justified lX :=
  ⟨h.superior, h.not_justified hY⟩

end Spares

section Quarter

def Surrenders (uP uF : ℝ) : Prop := uF ≤ uP

theorem humane_widens_surrender {uP uP' : ℝ} (h : uP ≤ uP') :
    {uF : ℝ | Surrenders uP uF} ⊆ {uF | Surrenders uP' uF} :=
  fun _ hu => le_trans hu h

theorem no_quarter_no_surrender {D uF : ℝ} (h : -D < uF) : ¬ Surrenders (-D) uF :=
  not_le.2 h

variable {W : World} {C : Contract W}

theorem quarter_superior {lK lQ : C.Law} {pay pr : C.State → W.Being} (h : Contract.PairShift C lK lQ pay pr)
    (hQ : lQ ∈ C.feasible) : C.Superior lQ lK ∧ ¬ C.Justified lK :=
  ⟨h.superior, h.not_justified hQ⟩

theorem prisoner_torture_rule {lS lR : C.Law} {o : W.Being} {G : Finset W.Being} {A : ℝ} {hon : C.State → ℝ}
    (hE : Contract.Exception C lS lR o G A hon) {lo hi : ℝ} (hB : Contract.Banded C lS lR lo hi)
    (hlh : lo < hi) {q e S D : ℝ}
    (hrel : Contract.honestTotal C o hon ≤
      (Contract.mass C - Contract.pBad C o) * PersonalRights.useGain q e S D)
    (hu : 0 ≤ PersonalRights.useGain q e S D) (hA : 0 < A)
    (hp : PersonalRights.tortureBound q e S D A < Contract.pBad C o / Contract.mass C) : C.Superior lR lS :=
  PersonalRights.torture_rule_superior hE hB hlh hrel hu hA hp

end Quarter

section Hand

theorem half_le_handBelief_iff {d a : ℝ} (hd : 0 ≤ d) (ha : 0 < a) : 1 / 2 ≤ Defences.handBelief d a ↔ a ≤ d := by
  unfold Defences.handBelief
  rw [le_div_iff₀ (by linarith)]
  constructor <;> intro h <;> linarith

theorem doubt_civilian {d a μ : ℝ} (hd : 0 ≤ d) (ha : 0 < a) (had : a ≤ d) (hμ : μ < 1 / 2) :
    ¬ ((1 - μ) * d ≤ μ * a) := by
  rw [Defences.warranted_iff hd ha]
  have := (half_le_handBelief_iff hd ha).2 had
  intro h
  linarith

abbrev Proportionate (a c : ℝ) : Prop := c ≤ a

def counted (aObj _aMeans : ℝ) : ℝ := aObj

def B41Proportionate (aObj aMeans c : ℝ) : Prop := Proportionate (counted aObj aMeans) c

theorem b41_stricter {aObj aMeans c : ℝ} (hm : 0 ≤ aMeans) (h : B41Proportionate aObj aMeans c) :
    Proportionate (aObj + aMeans) c := by
  unfold B41Proportionate Proportionate counted at *
  linarith

theorem b41_means_fails {aMeans c : ℝ} (hc : 0 < c) : ¬ B41Proportionate 0 aMeans c := by
  unfold B41Proportionate Proportionate counted
  linarith

theorem bound_anti {h A A' : ℝ} (h0 : 0 ≤ h) (hA' : 0 < A') (hAA : A' ≤ A) : h / (h + A) ≤ h / (h + A') := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem reviewed_bound_ge_half {h A v : ℝ} (h0 : 0 ≤ h) (hpos : 0 < (1 - v) * A) (hle : (1 - v) * A ≤ h) :
    1 / 2 ≤ h / (h + (1 - v) * A) :=
  (half_le_bound_iff h0 hpos).2 hle

variable {W : World} {C : Contract W}

theorem hand_util_iff {lS lR : C.Law} {o : W.Being} {G : Finset W.Being} {A : ℝ} {hon : C.State → ℝ}
    (hE : Contract.Exception C lS lR o G A hon) :
    (∀ᶠ T in atTop, C.value T id lS < C.value T id lR) ↔
      Contract.honestTotal C o hon < Contract.pBad C o * A :=
  hE.util_iff

theorem hand_not_beaten {lS lR : C.Law} {o : W.Being} {G : Finset W.Being} {A : ℝ} {hon : C.State → ℝ}
    (hE : Contract.Exception C lS lR o G A hon)
    (hgt : Contract.pBad C o * A < Contract.honestTotal C o hon) : ¬ C.Superior lR lS :=
  not_superior_of_lt chooser_id (hE.netGain_eq.mono fun T hT => by
    have := Contract.value_id_sub (C := C) lS lR T
    linarith)

theorem shielding_defeats_ban {g k : ℝ} (hg : 0 < g) : 0 < International.attackGain 0 g k :=
  Lex.zero_chance_pays hg

theorem hand_keeps_deterrence {π g k : ℝ} (hgk : 0 < g + k) (hπ : g / (g + k) ≤ π) :
    International.attackGain π g k ≤ 0 :=
  (International.deterred_iff_threshold hgk).2 hπ

theorem means_rule_superior {lS lR : C.Law} {o : W.Being} {G : Finset W.Being} {A : ℝ} {hon : C.State → ℝ}
    (hE : Contract.Exception C lS lR o G A hon) {lo hi : ℝ} (hB : Contract.Banded C lS lR lo hi)
    (hlh : lo < hi) {q e k S D : ℝ}
    (hrel : Contract.honestTotal C o hon ≤
      (Contract.mass C - Contract.pBad C o) * PersonalRights.useGain q e (k * S) D)
    (hu : 0 ≤ PersonalRights.useGain q e (k * S) D) (hA : 0 < A)
    (hp : PersonalRights.tortureBound q e (k * S) D A < Contract.pBad C o / Contract.mass C) : C.Superior lR lS :=
  Defences.sacrifice_rule_superior hE hB hlh hrel hu hA hp

end Hand

section Classes

theorem class_has_no_lawful_use {ι : Type*} (U : Finset ι) (a c : ι → ℝ) (h : ∀ i ∈ U, a i < c i) :
    U.filter (fun i => Proportionate (a i) (c i)) = ∅ := by
  rw [Finset.filter_eq_empty_iff]
  intro i hi hp
  unfold Proportionate at hp
  linarith [h i hi]

end Classes

section Reciprocity

def Complies (δ g R P σ : ℝ) : Prop := (1 - δ) * (g - σ) ≤ δ * (R - P)

theorem liability_widens {δ g R P σ σ' : ℝ} (hδ : δ ≤ 1) (hσ : σ ≤ σ') (h : Complies δ g R P σ) :
    Complies δ g R P σ' := by
  unfold Complies at *
  nlinarith [mul_nonneg (sub_nonneg.2 hδ) (sub_nonneg.2 hσ)]

theorem reciprocity_fails_bad {δ g R P : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1) (hRP : R - P ≤ 0) (hg : 0 < g) :
    ¬ Complies δ g R P 0 := by
  unfold Complies
  intro h
  nlinarith [mul_pos (sub_pos.2 hδ) hg, mul_nonpos_of_nonneg_of_nonpos hδ0 hRP]

theorem liability_deters_bad {δ g R P σ : ℝ} (hσ : (1 - δ) * g + δ * (P - R) ≤ (1 - δ) * σ) :
    Complies δ g R P σ := by
  unfold Complies
  nlinarith

end Reciprocity

section Command

theorem no_privilege_no_marginal {p S0 S1 Smax g : ℝ} (hp : 0 ≤ p) (h0 : S0 = Smax) (h1 : S1 ≤ Smax)
    (hg : 0 < g) : p * (S1 - S0) < g := by
  subst h0
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hp (sub_nonpos.2 h1)]

theorem privilege_deters {p S1 g : ℝ} (h : g ≤ p * S1) : ¬ p * (S1 - 0) < g := by
  rw [sub_zero]
  exact not_lt.2 h

theorem unliable_commander_tolerates {p g k : ℝ} (h : 0 < g + k) : p * 0 < g + k := by
  rw [mul_zero]
  exact h

theorem liable_commander_prevents {p S g k : ℝ} (h : g + k ≤ p * S) : ¬ p * S < g + k :=
  not_lt.2 h

theorem orders_duress_excuse {T p Smax S : ℝ} (hp : 0 ≤ p) (hS : S ≤ Smax) (hT : p * Smax < T) : p * S < T :=
  Defences.duress_undeterrable hp hS hT

theorem order_alone_no_excuse {T p S : ℝ} (h : T ≤ p * S) : ¬ p * S < T :=
  Defences.minor_threat_deterred h

theorem order_excuse_undeters {g S : ℝ} (hg : 0 < g) : (0 : ℝ) * S < g :=
  Lex.zero_chance_undeters hg

theorem order_learns_iff {g u k p S : ℝ} :
    g - u * (p * S) < (1 - u) * g - k ↔ k < u * (p * S - g) :=
  Defences.learns_iff

end Command

section Autonomy

theorem delegation_undeters {g S : ℝ} (hg : 0 < g) : (0 : ℝ) * S < g :=
  Lex.zero_chance_undeters hg

theorem misid_le_iff {eA eH n h : ℝ} (hnh : 0 < n * h) : eA * (n * h) ≤ eH * (n * h) ↔ eA ≤ eH := by
  constructor
  · intro hle
    by_contra hc
    nlinarith [mul_pos (sub_pos.2 (not_le.1 hc)) hnh]
  · intro hle
    nlinarith [mul_nonneg (sub_nonneg.2 hle) hnh.le]

theorem review_slip_le {σ : ℝ} (h1 : σ ≤ 1) (N : ℕ) : 1 - (1 - σ) ^ N ≤ N * σ :=
  AIGovernance.slip_le_runs h1 N

variable {W : World} {C : Contract W}

theorem independent_review_superior (E₁ E₂ : Concentration.Exposure C) {l₁ l₂ : C.Law} {v H c π p : ℝ}
    (h₁ : E₁.Gives l₁ v (v - H)) (h₂ : E₂.Gives l₂ (v - c) (v - H)) (hp₁ : E₁.p = π * p)
    (hp₂ : E₂.p = π * p ^ 2) (hc0 : 0 ≤ c) (hcH : c ≤ H) (hw : (1 - E₂.p) * c < π * (p * (1 - p)) * H) :
    C.Superior l₂ l₁ :=
  AIGovernance.independent_evaluator_superior E₁ E₂ h₁ h₂ hp₁ hp₂ hc0 hcH hw

open Classical in

theorem combatant_rules_kind_blind (hE : C.EqualBadChance) {x y : W.Being} (hx : W.actor x) (hy : W.actor y) {lx ly : C.Law} {g H : ℝ}
    (hlx : ∀ s b, C.welfare lx s b = if C.bad s x then g - H else g)
    (hly : ∀ s b, C.welfare ly s b = if C.bad s y then g - H else g) : ¬ C.Superior lx ly ∧ ¬ C.Superior ly lx :=
  AIGovernance.ai_control_alike hE hx hy hlx hly

end Autonomy

section Cyber

theorem means_rule_evaded {g cK cC p S : ℝ} (hC : cC < g) : 0 < max (g - cK - p * S) (g - cC) :=
  lt_max_of_lt_right (by linarith)

theorem effects_rule_deters {g cK cC p S : ℝ} (hK : g ≤ cK + p * S) (hC : g ≤ cC + p * S) :
    max (g - cK - p * S) (g - cC - p * S) ≤ 0 :=
  max_le (by linarith) (by linarith)

variable {W : World} {C : Contract W}

theorem same_effects_same_verdict {l l' : C.Law} (hl : C.Justified l) (hf : l' ∈ C.feasible)
    (h : ∀ s b, C.welfare l' s b = C.welfare l s b) : C.Justified l' :=
  Contract.justified_congr hl hf h

end Cyber

section Crimes

theorem captured_court_undeters {g k : ℝ} (hg : 0 < g) : 0 < International.attackGain 0 g k :=
  Lex.zero_chance_pays hg

theorem level_above_deters_iff {π g k : ℝ} (hgk : 0 < g + k) :
    International.attackGain π g k ≤ 0 ↔ g / (g + k) ≤ π := by
  unfold Lex.International.attackGain
  rw [← Chooser.two_error_le_iff hgk]
  constructor <;> intro h <;> linarith

def compChance (a πN πI : ℝ) : ℝ := a * πN + (1 - a) * πI

def compCost (a cN cI : ℝ) : ℝ := a * cN + (1 - a) * cI

theorem complementarity_deters {a πN πI : ℝ} (ha0 : 0 ≤ a) (h : πI ≤ πN) : πI ≤ compChance a πN πI := by
  unfold compChance
  nlinarith

theorem complementarity_cheaper {a cN cI : ℝ} (ha0 : 0 ≤ a) (h : cN ≤ cI) : compCost a cN cI ≤ cI := by
  unfold compCost
  nlinarith

theorem complementarity_keeps_deterrence {a πN πI g k : ℝ} (ha0 : 0 ≤ a) (h : πI ≤ πN) (hgk : 0 ≤ g + k)
    (hd : International.attackGain πI g k ≤ 0) : International.attackGain (compChance a πN πI) g k ≤ 0 :=
  International.deterred_mono hgk (complementarity_deters ha0 h) hd

theorem immune_undeterred {g k : ℝ} (hg : 0 < g) : 0 < International.attackGain 0 g k :=
  captured_court_undeters hg

theorem warrant_keeps_travel {p N H : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hNH : 0 ≤ N + H)
    (h : p * (N + H) ≤ N) : p ^ 2 * (N + H) ≤ N := by
  have : p ^ 2 ≤ p := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right this hNH]

theorem warrant_strictly_widens :
    ∃ p N H : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ N < p * (N + H) ∧ p ^ 2 * (N + H) ≤ N :=
  ⟨1 / 2, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩

variable {W : World} {C : Contract W}

theorem no_immunity_superior {lI lN : C.Law} {o : W.Being} {G : Finset W.Being} {A : ℝ} {hon : C.State → ℝ}
    (hE : Contract.Exception C lI lN o G A hon) {lo hi : ℝ} (hB : Contract.Banded C lI lN lo hi)
    (hlh : lo < hi) {h : ℝ} (hh : ∀ s, ¬ C.bad s o → hon s ≤ h) (h0 : 0 ≤ h) (hA : 0 < A)
    (hp : h / (h + A) < Contract.pBad C o / Contract.mass C) : C.Superior lN lI :=
  hE.rule_superior_above_bound hB hlh hh h0 hA hp

theorem no_immunity_superior_of_warrant {lI lN : C.Law} {o : W.Being} {G : Finset W.Being} {A : ℝ}
    {hon : C.State → ℝ} (hE : Contract.Exception C lI lN o G A hon) {lo hi : ℝ}
    (hB : Contract.Banded C lI lN lo hi) (hlh : lo < hi) (hh : ∀ s, ¬ C.bad s o → hon s ≤ 0) (hA : 0 < A) :
    C.Superior lN lI :=
  hE.rule_superior_of_useless hB hlh hh hA

theorem tenure_defeats_act_clock {Lim δ : ℕ} {S g : ℝ} (h : Lim < δ) (hg : 0 < g) :
    CriminalProcedure.sanctionAt Lim δ S < g :=
  CriminalProcedure.power_undeterred h hg

theorem reach_clock_keeps_sanction (Lim δ : ℕ) (S : ℝ) : CriminalProcedure.sanctionAt (δ + Lim) δ S = S :=
  CriminalProcedure.discovery_clock Lim δ S

theorem disqualification_never_barred {Er D H β Pr : ℝ} {err : ℕ → ℝ} (hPr : ∀ τ, Er * err τ < Pr)
    (hDH : 0 ≤ D * H) (hβ : 0 ≤ β) (τ : ℕ) : Er * err τ < Pr + D * H * β ^ τ :=
  CriminalProcedure.open_of_protection hPr hDH hβ τ

end Crimes

namespace Models

open Worlds (mk3 mk3_value mk3_badMinority mk3_justified_iff)

variable {kd : Fin 3 → Kind} {hna : ∀ b, kd b ≠ .animal}

noncomputable def wRS (l : Bool) (_ : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  if b = 2 then (if l then 0 else -2) else 1

theorem restraint_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lU lR : C.Law) (d : C.State → Fin 3 → ℝ),
      BadMinority C ∧ Spares C lU lR d ∧ C.Justified lR ∧ ¬ C.Justified lU := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit wRS (fun _ _ _ => ()) (fun _ _ => True)
  have hS : Spares C false true (fun s b => wRS true s b - wRS false s b) := by
    refine ⟨fun s b => ?_, fun s b => ?_, ⟨((0 : Fin 3), ()), 2, ?_⟩⟩
    · show wRS false s b = wRS true s b - (wRS true s b - wRS false s b)
      ring
    · show 0 ≤ wRS true s b - wRS false s b
      fin_cases b <;> norm_num [wRS]
    · show 0 < wRS true ((0 : Fin 3), ()) 2 - wRS false ((0 : Fin 3), ()) 2
      norm_num [wRS]
  exact ⟨C, false, true, _, mk3_badMinority _ _ _, hS,
    (mk3_justified_iff _ _ _ true).2 (Contract.superior_asymm hS.superior), hS.not_justified (Set.mem_univ _)⟩

noncomputable def wRN (l : Bool) (_ : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  if b = 2 then (if l then 0 else -2) else if b = 0 then (if l then -3 else 1) else 1

theorem decisive_restraint_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lU lR : C.Law), BadMinority C ∧
      (∀ s, C.welfare lU s 2 < C.welfare lR s 2) ∧ C.Justified lU ∧ ¬ C.Superior lR lU := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit wRN (fun _ _ _ => ()) (fun _ _ => True)
  have hJ : ¬ C.Superior true false := not_superior_of_lt chooser_id (Filter.Eventually.of_forall fun T => by
    rw [mk3_value, mk3_value]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Finset.univ_unique, Finset.sum_singleton]
    norm_num [wRN])
  refine ⟨C, false, true, mk3_badMinority _ _ _, fun s => ?_, (mk3_justified_iff _ _ _ false).2 hJ, hJ⟩
  show wRN false s 2 < wRN true s 2
  norm_num [wRN]

noncomputable def wQ (l : Bool) (_ : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  if l then (if b = 2 then -1 else 0) else (if b = 1 then -4 else 0)

theorem quarter_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lK lQ : C.Law) (pay pr : C.State → Fin 3),
      BadMinority C ∧ Contract.PairShift C lK lQ pay pr ∧ C.Justified lQ ∧ ¬ C.Justified lK := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit wQ (fun _ _ _ => ()) (fun _ _ => True)
  have hP : Contract.PairShift C false true (fun _ => 2) (fun _ => 1) := by
    refine ⟨fun _ => (by decide : (2 : Fin 3) ≠ 1), fun _ => rfl, fun s => Or.inr ?_, fun s b h1 h2 => ?_,
      ⟨((0 : Fin 3), ()), Or.inl ?_⟩⟩
    · show wQ false s 1 ≤ wQ true s 2 ∧ wQ false s 1 ≤ wQ true s 1 ∧
        wQ false s 2 + wQ false s 1 ≤ wQ true s 2 + wQ true s 1
      norm_num [wQ]
    · show wQ false s b ≤ wQ true s b
      fin_cases b
      · norm_num [wQ]
      · exact absurd rfl h2
      · exact absurd rfl h1
    · show wQ false ((0 : Fin 3), ()) 2 + wQ false ((0 : Fin 3), ()) 1 <
        wQ true ((0 : Fin 3), ()) 2 + wQ true ((0 : Fin 3), ()) 1
      norm_num [wQ]
  exact ⟨C, false, true, _, _, mk3_badMinority _ _ _, hP,
    (mk3_justified_iff _ _ _ true).2 (Contract.superior_asymm hP.superior), hP.not_justified (Set.mem_univ _)⟩

noncomputable def wQ1 (l : Bool) (_ : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  if l then (if b = 2 then -5 else 0) else (if b = 1 then -4 else 0)

theorem costly_quarter_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lK lQ : C.Law), BadMinority C ∧
      (∀ s, C.welfare lK s 1 < C.welfare lQ s 1) ∧ C.Justified lK ∧ ¬ C.Superior lQ lK := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit wQ1 (fun _ _ _ => ()) (fun _ _ => True)
  have hJ : ¬ C.Superior true false := not_superior_of_lt chooser_id (Filter.Eventually.of_forall fun T => by
    rw [mk3_value, mk3_value]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Finset.univ_unique, Finset.sum_singleton]
    norm_num [wQ1])
  refine ⟨C, false, true, mk3_badMinority _ _ _, fun s => ?_, (mk3_justified_iff _ _ _ false).2 hJ, hJ⟩
  show wQ1 false s 1 < wQ1 true s 1
  norm_num [wQ1]

noncomputable def wIN (l : Bool) (s : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  if s.1 = 0 then (if l ∧ b = 1 then -1 else 0)
  else if l then (if b ≠ 0 ∧ b ≠ s.1 then -1 else 0) else (if b = s.1 then -3 else 0)

noncomputable def honIN (s : Fin 3 × Unit) : ℝ := if s.1 = 0 then 0 else 2

theorem incidental_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lS lR : C.Law) (G : Finset (Fin 3)) (hon : C.State → ℝ),
      BadMinority C ∧ Contract.Exception C lS lR 0 G 1 hon ∧
      Contract.honestTotal C 0 hon = 4 ∧ Contract.pBad C 0 = 1 ∧
      ¬ C.Superior lR lS ∧ C.Justified lS := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit wIN (fun _ _ _ => ()) (fun _ _ => True)
  have hE : Contract.Exception C true false 0 univ 1 honIN := by
    refine ⟨trivial, fun s b hb => absurd (Finset.mem_univ b) hb, fun s hs => ?_, fun s hs => ?_⟩
    · have h0 : s.1 = 0 := hs.symm
      show ∑ b : Fin 3, (1 : ℝ) * (wIN true s b - wIN false s b) = -1
      simp [wIN, h0]
    · have h0 : s.1 ≠ 0 := fun h => hs h.symm
      show ∑ b : Fin 3, (1 : ℝ) * (wIN true s b - wIN false s b) = honIN s
      rcases s with ⟨j, u⟩
      fin_cases j
      · exact absurd rfl h0
      · simp [Fin.sum_univ_three, wIN, honIN]
        norm_num
      · simp [Fin.sum_univ_three, wIN, honIN]
        norm_num
  have e1 : Contract.honestTotal C 0 honIN = 4 := by
    rw [Contract.honestTotal, Finset.sum_filter]
    simp [C, Fintype.sum_prod_type, Fin.sum_univ_three, honIN, Worlds.badJ]
    norm_num
  have e2 : Contract.pBad C 0 = 1 := by
    rw [Contract.pBad, Finset.sum_filter]
    simp [C, Fintype.sum_prod_type, Fin.sum_univ_three, Worlds.badJ]
  have hJ : ¬ C.Superior false true := hand_not_beaten hE (by rw [e1, e2]; norm_num)
  exact ⟨C, true, false, univ, honIN, mk3_badMinority _ _ _, hE, e1, e2, hJ,
    (mk3_justified_iff _ _ _ true).2 hJ⟩

noncomputable def wIM (l : Bool) (s : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  if s.1 = 0 then (if l ∧ b = 1 then -4 else 0) else (if l ∧ b = s.1 then 1 else 0)

noncomputable def honIM (s : Fin 3 × Unit) : ℝ := if s.1 = 0 then 0 else 1

theorem immunity_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lI lN : C.Law) (G : Finset (Fin 3)) (hon : C.State → ℝ),
      BadMinority C ∧ Contract.Exception C lI lN 0 G 4 hon ∧ Contract.Banded C lI lN (-4) 0 ∧
      C.Superior lN lI ∧ ¬ C.Justified lI ∧ C.Justified lN := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit wIM (fun _ _ _ => ()) (fun _ _ => True)
  have hE : Contract.Exception C true false 0 univ 4 honIM := by
    refine ⟨trivial, fun s b hb => absurd (Finset.mem_univ b) hb, fun s hs => ?_, fun s hs => ?_⟩
    · have h0 : s.1 = 0 := hs.symm
      show ∑ b : Fin 3, (1 : ℝ) * (wIM true s b - wIM false s b) = -4
      simp [wIM, h0]
    · have h0 : s.1 ≠ 0 := fun h => hs h.symm
      show ∑ b : Fin 3, (1 : ℝ) * (wIM true s b - wIM false s b) = honIM s
      rcases s with ⟨j, u⟩
      fin_cases j
      · exact absurd rfl h0
      · simp [wIM, honIM]
      · simp [wIM, honIM]
  have hB : Contract.Banded C true false (-4) 0 := by
    intro s b
    show (wIM true s b < wIM false s b → wIM true s b ≤ -4 ∧ wIM false s b ≤ 0) ∧
      (wIM false s b < wIM true s b → -4 ≤ wIM false s b ∧ 0 ≤ wIM true s b)
    rcases s with ⟨j, u⟩
    fin_cases j <;> fin_cases b <;> norm_num [wIM]
  have e1 : Contract.honestTotal C 0 honIM = 2 := by
    rw [Contract.honestTotal, Finset.sum_filter]
    simp [C, Fintype.sum_prod_type, Fin.sum_univ_three, honIM, Worlds.badJ]
    norm_num
  have e2 : Contract.pBad C 0 = 1 := by
    rw [Contract.pBad, Finset.sum_filter]
    simp [C, Fintype.sum_prod_type, Fin.sum_univ_three, Worlds.badJ]
  have hlt : Contract.honestTotal C 0 honIM < Contract.pBad C 0 * 4 := by
    rw [e1, e2]
    norm_num
  have hsup : C.Superior false true := hE.rule_superior hB (by norm_num) hlt
  exact ⟨C, true, false, univ, honIM, mk3_badMinority _ _ _, hE, hB, hsup,
    fun hj => hj.2 false (Set.mem_univ _) hsup, (mk3_justified_iff _ _ _ false).2 (Contract.superior_asymm hsup)⟩

end Models

@[deprecated (since := "2026-12-11")] alias Spares := Contract.Spares
@[deprecated (since := "2026-12-11")] alias Spares.paretoBetter := Contract.Spares.paretoBetter
@[deprecated (since := "2026-12-11")] alias Spares.superior := Contract.Spares.superior
@[deprecated (since := "2026-12-11")] alias Spares.not_justified := Contract.Spares.not_justified
@[deprecated (since := "2026-12-11")] alias Spares.toWar := Contract.Spares.toWar
@[deprecated (since := "2026-12-11")] alias half_le_bound_iff := Contract.half_le_bound_iff
@[deprecated (since := "2026-12-11")] alias ban_not_derived_G3 := Contract.ban_not_derived_G3

end Lex.WarLaw
