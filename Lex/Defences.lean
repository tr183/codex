import Lex.CriminalProcedure
import Lex.PersonalRights
import Lex.Evidence
import Lex.GeneralTheorems
import Lex.General.Cascade

open Finset Filter

namespace Lex.Defences

open Contract (superior_irrefl not_superior_of_lt superior_of_paretoBetter Ledger PairShift not_protectsExAnte_of)

section Pairs

variable {W : World} {C : Contract W}

theorem sum_pair_lt_rest {β : Type*} [DecidableEq β] {U : Finset β} {x y b₀ : β} (hx : x ∈ U) (hy : y ∈ U)
    (hxy : x ≠ y) (hb₀ : b₀ ∈ U) (hb₀x : b₀ ≠ x) (hb₀y : b₀ ≠ y) (w f g : β → ℝ) (hw : ∀ b, 0 ≤ w b)
    (hwxy : w x = w y) (hw₀ : 0 < w b₀) (hpair : f x + f y ≤ g x + g y)
    (hrest : ∀ b ∈ U, b ≠ x → b ≠ y → f b ≤ g b) (hlt : f b₀ < g b₀) :
    ∑ b ∈ U, w b * f b < ∑ b ∈ U, w b * g b :=
  Contract.sum_pair_lt_rest hx hy hb₀ hxy hb₀x hb₀y w f g hw hwxy hw₀ hpair hrest hlt

end Pairs

section SelfDefence

variable {W : World} {C : Contract W}

theorem defence_superior {lN lD : C.Law} {att vic : C.State → W.Being} (h : PairShift C lN lD att vic) :
    C.Superior lD lN :=
  h.superior

theorem no_defence_not_justified {lN lD : C.Law} {att vic : C.State → W.Being} (h : PairShift C lN lD att vic)
    (hD : lD ∈ C.feasible) : ¬ C.Justified lN :=
  h.not_justified hD

theorem defence_of_others {lN lD : C.Law} {att vic : C.State → W.Being} (h : PairShift C lN lD att vic)
    (hD : lD ∈ C.feasible) : C.Superior lD lN ∧ ¬ C.Justified lN :=
  ⟨h.superior, h.not_justified hD⟩

theorem attack_deterred {l : C.Law} {s : C.State} {b : W.Being} (hb : W.actor b) (hs : C.selfish s b)
    {attack refrain : C.Action} (hlt : C.payoffIf l s b attack < C.payoffIf l s b refrain) :
    C.act l s b ≠ attack :=
  Contract.act_ne_of_lt hb hs hlt

theorem defence_lowers_attacks {q d : ℝ} (hq : 0 ≤ q) (hd : 0 ≤ d) :
    {g : ℝ | q * d < g} ⊆ {g | 0 < g} ∧ (0 < q * d → q * d ∈ {g : ℝ | 0 < g} \ {g | q * d < g}) :=
  ⟨fun _ hg => lt_of_le_of_lt (mul_nonneg hq hd) hg, fun h => ⟨h, fun hh : q * d < q * d => lt_irrefl _ hh⟩⟩

theorem idle_burden_not_justified (L : Ledger C) {l lX : C.Law} (hl : l ∈ C.feasible) (hact : C.act l = C.act lX)
    (hb : ∀ s b, L.burden l s b ≤ L.burden lX s b) (hr : ∀ s b, L.receipt lX s b ≤ L.receipt l s b)
    (hlt : ∃ s b, L.burden l s b < L.burden lX s b) : ¬ C.Justified lX :=
  L.not_justified_of_same_conduct hl hact hb hr (hlt.imp fun _ ⟨b, h⟩ => ⟨b, Or.inl h⟩)

noncomputable def handBelief (d h : ℝ) : ℝ := d / (d + h)

theorem warranted_iff {d h μ : ℝ} (hd : 0 ≤ d) (hh : 0 < h) : (1 - μ) * d ≤ μ * h ↔ handBelief d h ≤ μ := by
  unfold handBelief
  rw [div_le_iff₀ (by linarith)]
  constructor <;> intro <;> nlinarith

noncomputable def reasonableLiab (d h μ : ℝ) : ℝ := if μ < handBelief d h then d else 0

def Defends (L μ h : ℝ) : Prop := (1 - μ) * L ≤ μ * h

theorem reasonable_defends_iff {d h μ : ℝ} (hd : 0 ≤ d) (hh : 0 < h) (hμ : 0 ≤ μ) :
    Defends (reasonableLiab d h μ) μ h ↔ handBelief d h ≤ μ := by
  unfold Defends reasonableLiab
  split_ifs with hlt
  · exact warranted_iff hd hh
  · rw [mul_zero]
    exact ⟨fun _ => not_lt.1 hlt, fun _ => mul_nonneg hμ hh.le⟩

theorem honest_overdefends {d h μ : ℝ} (hd : 0 ≤ d) (hh : 0 < h) (hμ : 0 ≤ μ) (hlow : μ < handBelief d h) :
    Defends 0 μ h ∧ μ * h < (1 - μ) * d := by
  refine ⟨by unfold Defends; rw [mul_zero]; exact mul_nonneg hμ hh.le, ?_⟩
  by_contra hc
  exact absurd ((warranted_iff hd hh).1 (not_lt.1 hc)) (not_le.2 hlow)

theorem strict_defends_iff {d h μ : ℝ} (hd : 0 ≤ d) (hh : 0 < h) : Defends d μ h ↔ handBelief d h ≤ μ :=
  warranted_iff hd hh

theorem subjective_claim_undeters {d h g : ℝ} (hd : 0 ≤ d) (hh : 0 < h) (hg : 0 < g) :
    reasonableLiab d h 1 = 0 ∧ 0 < g - reasonableLiab d h 1 := by
  have hle : handBelief d h ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have h0 : reasonableLiab d h 1 = 0 := by simp [reasonableLiab, not_lt.2 hle]
  exact ⟨h0, by rw [h0]; linarith⟩

theorem lethal_for_property_rejected {lL lM : C.Law} (hM : lM ∈ C.feasible) {lo hi : ℝ}
    (hB : Contract.Banded C lL lM lo hi) (hlh : lo < hi)
    (hnet : ∀ᶠ T in atTop, Contract.netGain C lL lM T < 0) : ¬ C.Justified lL :=
  Contract.not_justified_of_banded hM hB hlh hnet

end SelfDefence

section Necessity

variable {W : World} {C : Contract W}

structure LesserEvil (C : Contract W) (lP lN : C.Law) (saved : C.State → W.Being) : Prop where
  others : ∀ s b, b ≠ saved s → C.welfare lP s b ≤ C.welfare lN s b
  saved_le : ∀ s, C.welfare lP s (saved s) ≤ C.welfare lN s (saved s)
  gain : ∃ s, C.welfare lP s (saved s) < C.welfare lN s (saved s)

theorem LesserEvil.superior {lP lN : C.Law} {saved : C.State → W.Being} (h : LesserEvil C lP lN saved) :
    C.Superior lN lP := by
  refine superior_of_paretoBetter ⟨fun s b => ?_, h.gain.imp fun s hs => ⟨saved s, hs⟩⟩
  by_cases hb : b = saved s
  · subst hb
    exact h.saved_le s
  · exact h.others s b hb

theorem LesserEvil.prohibition_not_justified {lP lN : C.Law} {saved : C.State → W.Being}
    (h : LesserEvil C lP lN saved) (hN : lN ∈ C.feasible) : ¬ C.Justified lP :=
  fun hj => hj.2 lN hN h.superior

theorem acts_compensated_iff {H c : ℝ} : 0 < H - c ↔ c < H := sub_pos

theorem overuse_uncompensated {H c : ℝ} (hH : 0 < H) (hHc : H < c) : 0 < H - 0 ∧ H - c < 0 :=
  ⟨by linarith, by linarith⟩

theorem compensation_superior {lU lC : C.Law} {saved owner : C.State → W.Being} (h : PairShift C lU lC saved owner)
    (hC : lC ∈ C.feasible) : C.Superior lC lU ∧ ¬ C.Justified lU :=
  ⟨h.superior, h.not_justified hC⟩

end Necessity

section Innocent

variable {W : World} {C : Contract W}

theorem doomed_anyway {lP lK : C.Law} (hK : lK ∈ C.feasible) (hle : ∀ s b, C.welfare lP s b ≤ C.welfare lK s b)
    (hlt : ∃ s b, C.welfare lP s b < C.welfare lK s b) : C.Superior lK lP ∧ ¬ C.Justified lP :=
  ⟨superior_of_paretoBetter ⟨hle, hlt⟩, Contract.not_justified_of_better hK hle hlt⟩

theorem lives_for_lives {lP lK : C.Law} {inn sav : C.State → W.Being} (h : PairShift C lP lK inn sav)
    (hK : lK ∈ C.feasible) : C.Superior lK lP ∧ ¬ C.Justified lP :=
  ⟨h.superior, h.not_justified hK⟩

theorem sacrifice_rule_superior {lS lR : C.Law} {o : W.Being} {G : Finset W.Being} {A : ℝ} {hon : C.State → ℝ}
    (hE : Contract.Exception C lS lR o G A hon) {lo hi : ℝ} (hB : Contract.Banded C lS lR lo hi)
    (hlh : lo < hi) {q e k S D : ℝ}
    (hrel : Contract.honestTotal C o hon ≤
      (Contract.mass C - Contract.pBad C o) * PersonalRights.useGain q e (k * S) D)
    (hu : 0 ≤ PersonalRights.useGain q e (k * S) D) (hA : 0 < A)
    (hp : PersonalRights.tortureBound q e (k * S) D A < Contract.pBad C o / Contract.mass C) : C.Superior lR lS :=
  PersonalRights.torture_rule_superior hE hB hlh hrel hu hA hp

theorem sacrifice_rule_superior_unreliable {lS lR : C.Law} {o : W.Being} {G : Finset W.Being} {A : ℝ}
    {hon : C.State → ℝ} (hE : Contract.Exception C lS lR o G A hon) {lo hi : ℝ}
    (hB : Contract.Banded C lS lR lo hi) (hlh : lo < hi) {q e k S D : ℝ}
    (hrel : Contract.honestTotal C o hon ≤
      (Contract.mass C - Contract.pBad C o) * PersonalRights.useGain q e (k * S) D) (hq : 0 ≤ q)
    (he : (1 - e) * (k * S) ≤ D) (hA : 0 < A) : C.Superior lR lS :=
  PersonalRights.torture_rule_superior_unreliable hE hB hlh hrel hq he hA

theorem sacrifice_rank {S : Set C.Law}
    (hdom : ∀ l ∈ C.feasible, l ∉ S → ∃ l' ∈ C.feasible, l' ∈ S ∧ C.Superior l' l) {l : C.Law} :
    C.JustifiedWithin S l ↔ C.Justified l ∧ l ∈ S :=
  Contract.justifiedWithin_iff_of_dominated hdom

theorem sacrifice_rule_order (I : Institutions C) (t : ℝ)
    (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop) (permits kills : C.Law → Prop)
    (hder : ∀ lS ∈ Contract.ruleBase C (Contract.TRulesV4 C I.toLiberties bySurrender irreversible permits),
      kills lS → ∃ lR ∈ Contract.ruleBase C (Contract.TRulesV4 C I.toLiberties bySurrender irreversible permits),
        ¬ kills lR ∧ ∃ (o : W.Being) (G : Finset W.Being) (A : ℝ) (hon : C.State → ℝ) (lo hi q e k S D : ℝ),
          Contract.Exception C lS lR o G A hon ∧ Contract.Banded C lS lR lo hi ∧ lo < hi ∧
          Contract.honestTotal C o hon ≤
            (Contract.mass C - Contract.pBad C o) * PersonalRights.useGain q e (k * S) D ∧
          0 ≤ PersonalRights.useGain q e (k * S) D ∧ 0 < A ∧
          PersonalRights.tortureBound q e (k * S) D A < Contract.pBad C o / Contract.mass C) :
    Contract.OrderL C I t (Contract.TRulesV5 C I.toLiberties bySurrender irreversible permits kills) =
      Contract.OrderL C I t (Contract.TRulesV4 C I.toLiberties bySurrender irreversible permits) :=
  Contract.orderL_tRulesV5_eq_v4 I t bySurrender irreversible permits kills fun lS hS hk => by
    obtain ⟨lR, hR, hnk, o, G, A, hon, lo, hi, q, e, k, S, D, hE, hB, hlh, hrel, hu, hA, hb⟩ := hder lS hS hk
    exact ⟨lR, hR, hnk, sacrifice_rule_superior hE hB hlh hrel hu hA hb⟩

theorem prohibition_fails_freedom_step {compt : C.State → W.Being → Prop}
    {lift : C.Law → W.Being → W.Liberty → C.Law} {lP : C.Law} {b : W.Being} {x : W.Liberty}
    (hx : ¬ C.free lP b x) (hf : lift lP b x ∈ C.feasible)
    (hU : ∀ᶠ T in atTop, C.value T id lP ≤ C.value T id (lift lP b x)) :
    ¬ C.WeighedFreedomStrict compt lift lP := by
  intro h
  obtain ⟨T, h1, h2⟩ := ((h b x hx hf).and hU).exists
  have h3 : C.value T id (lift lP b x) ≤ Contract.valueP C T id (C.judged compt lP (lift lP b x) b) := by
    unfold Contract.value Contract.valueP
    exact Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun c _ =>
      mul_le_mul_of_nonneg_left (Criminal.le_judged_lift s c) (Contract.weight_pos s c).le
  linarith

theorem peril_undeterred {P p Smax S : ℝ} (hp : 0 ≤ p) (hS : S ≤ Smax) (hP : p * Smax < P) : p * S < P :=
  lt_of_le_of_lt (mul_le_mul_of_nonneg_left hS hp) hP

end Innocent

section Consent

variable {W : World} {C : Contract W}

theorem judged_self_of_not_competent {compt : C.State → W.Being → Prop} {l l' : C.Law} {b : W.Being}
    {s : C.State} (h : ¬ compt s b) : C.judged compt l l' b s b = C.welfare l' s b := by
  simp [Contract.judged, h]

theorem consent_ban_not_in_cascade (I : Institutions C) (t : ℝ)
    (hex : ∃ l' ∈ Contract.cascadeSuffering C, C.WeighedFreedomStrict I.competent I.lift l') {l : C.Law} {b : W.Being}
    {x : W.Liberty} (hx : ¬ C.free l b x) (hf : I.lift l b x ∈ C.feasible)
    (hp : Lineages.ProtectsNoOne C I.competent l (I.lift l b x) b) : l ∉ Contract.Cascade C I t :=
  Lineages.not_mem_cascade I t hex hx hf hp

theorem request_ban_fails {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law}
    {l : C.Law} {b : W.Being} {x : W.Liberty} (hx : ¬ C.free l b x) (hf : lift l b x ∈ C.feasible)
    (hp : Lineages.ProtectsNoOne C compt l (lift l b x) b) :
    ¬ C.WeighedFreedomStrict compt lift l ∧ ¬ C.ExAnteFreedomStrict compt lift l :=
  Lineages.ban_fails hx hf hp

theorem request_ban_fails_P5 {lB lR : C.Law} (hR : lR ∈ C.feasible) {s : C.State} {b : W.Being}
    (hless : C.suffering lR s b < C.suffering lB s b) (hnc : ¬ C.consents lB s b)
    (hexp : C.expWelfare lB b < C.expWelfare lR b)
    (hno : ∀ b', Contract.expSuffering C lR b' < Contract.expSuffering C lB b) : ¬ C.ProtectsExAnte lB :=
  not_protectsExAnte_of hR hless hnc hexp hno

end Consent

section Incapacity

variable {W : World} {C : Contract W}

theorem feign_offends_iff {g p e S : ℝ} : 0 < g - p * (1 - e) * S ↔ p * (1 - e) * S < g := sub_pos

theorem claim_alone_undeters {g p S : ℝ} (hg : 0 < g) : p * (1 - 1) * S < g := by
  simpa using hg

theorem deterrence_falls_with_feigning {p e e' S : ℝ} (hp : 0 ≤ p) (hS : 0 ≤ S) (he : e ≤ e') :
    p * (1 - e') * S ≤ p * (1 - e) * S := by
  nlinarith [mul_nonneg (mul_nonneg hp hS) (sub_nonneg.2 he)]

theorem incapacity_burden (B : Evidence.Burden C) (hrare : B.PV < B.PN) : C.Superior B.onClaimant B.onDefendant :=
  B.superior hrare

theorem prior_decision_excused_undeters {g p π : ℝ} (hg : 0 < g) : p * π * 0 < g := by
  simpa using hg

theorem prior_decision_internalizes {g p π h : ℝ} (hp : 0 < p) : p * π * (h / p) < g ↔ π * h < g := by
  have : p * π * (h / p) = π * h := by field_simp
  rw [this]

end Incapacity

section DuressMistake

theorem duress_undeterrable {T p Smax S : ℝ} (hp : 0 ≤ p) (hS : S ≤ Smax) (hT : p * Smax < T) : p * S < T :=
  peril_undeterred hp hS hT

theorem minor_threat_deterred {T p S : ℝ} (h : T ≤ p * S) : ¬ p * S < T :=
  not_lt.2 h

theorem mistake_idle {g p S : ℝ} (hg : 0 < g) : 0 * p * S < g := by
  simpa using hg

theorem learns_iff {g u k p S : ℝ} : g - u * (p * S) < (1 - u) * g - k ↔ k < u * (p * S - g) := by
  constructor <;> intro <;> nlinarith

theorem ignorance_excuse_no_learning {g u k : ℝ} (hg : 0 < g) (hu : 0 ≤ u) (hk : 0 < k) : (1 - u) * g - k < g := by
  nlinarith

end DuressMistake

namespace Models

open Worlds (mk3 mk3_value mk3_badMinority mk3_justified_iff fin3_succ_ne)

variable {kd : Fin 3 → Kind} {hna : ∀ b, kd b ≠ .animal}

noncomputable def wSD (l : Bool) (s : Fin 3 × Bool) (b : Fin 3) : ℝ :=
  if l then (if s.2 then 0 else if b = s.1 then -1 else 0) else (if b = s.1 + 1 then -3 else 0)

theorem defence_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lN lD : C.Law) (att vic : C.State → Fin 3),
      BadMinority C ∧ PairShift C lN lD att vic ∧ C.Justified lD ∧ ¬ C.Justified lN := by
  let C := mk3 (kd := kd) (hna := hna) Bool Bool Unit wSD (fun _ _ _ => ()) (fun _ _ => True)
  have hP : PairShift C false true (fun s => s.1) (fun s => s.1 + 1) := by
    refine ⟨fun s => (fin3_succ_ne s.1).symm, fun _ => rfl, fun s => Or.inr ?_, fun s b h1 h2 => ?_,
      ⟨((0 : Fin 3), true), Or.inl ?_⟩⟩
    · show wSD false s (s.1 + 1) ≤ wSD true s s.1 ∧ wSD false s (s.1 + 1) ≤ wSD true s (s.1 + 1) ∧
        wSD false s s.1 + wSD false s (s.1 + 1) ≤ wSD true s s.1 + wSD true s (s.1 + 1)
      rcases s with ⟨j, z⟩
      fin_cases j <;> cases z <;> norm_num [wSD]
    · show wSD false s b ≤ wSD true s b
      rcases s with ⟨j, z⟩
      fin_cases j <;> fin_cases b <;> cases z <;> simp_all [wSD]
    · show wSD false ((0 : Fin 3), true) 0 + wSD false ((0 : Fin 3), true) (0 + 1) <
        wSD true ((0 : Fin 3), true) 0 + wSD true ((0 : Fin 3), true) (0 + 1)
      norm_num [wSD]
  exact ⟨C, false, true, _, _, mk3_badMinority _ _ _, hP,
    (mk3_justified_iff _ _ _ true).2 (Contract.superior_asymm hP.superior), hP.not_justified (Set.mem_univ _)⟩

noncomputable def wSD1 (l : Bool) (s : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  if l then (if b = s.1 then -4 else 0) else (if b = s.1 + 1 then -3 else 0)

theorem least_force_needed :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lN lD : C.Law) (att vic : C.State → Fin 3),
      BadMinority C ∧ (∀ s, att s ≠ vic s) ∧ (∀ s, C.welfare lN s (vic s) ≤ C.welfare lD s (vic s)) ∧
      (∀ s b, b ≠ att s → b ≠ vic s → C.welfare lN s b ≤ C.welfare lD s b) ∧
      (∀ s, C.welfare lD s (att s) < C.welfare lN s (vic s)) ∧ C.Justified lN ∧ ¬ C.Superior lD lN := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit wSD1 (fun _ _ _ => ()) (fun _ _ => True)
  have hJ : ¬ C.Superior true false := not_superior_of_lt chooser_id (Filter.Eventually.of_forall fun T => by
    rw [mk3_value, mk3_value]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Finset.univ_unique, Finset.sum_singleton]
    norm_num [wSD1])
  refine ⟨C, false, true, fun s => s.1, fun s => s.1 + 1, mk3_badMinority _ _ _,
    fun s => (fin3_succ_ne s.1).symm, fun s => ?_, fun s b h1 h2 => ?_, fun s => ?_,
    (mk3_justified_iff _ _ _ false).2 hJ, hJ⟩
  · show wSD1 false s (s.1 + 1) ≤ wSD1 true s (s.1 + 1)
    rcases s with ⟨j, z⟩
    fin_cases j <;> norm_num [wSD1]
  · show wSD1 false s b ≤ wSD1 true s b
    rcases s with ⟨j, z⟩
    fin_cases j <;> fin_cases b <;> simp_all [wSD1]
  · show wSD1 true s s.1 < wSD1 false s (s.1 + 1)
    rcases s with ⟨j, z⟩
    fin_cases j <;> norm_num [wSD1]

noncomputable def wPD (l : Bool) (s : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  if l then (if b = s.1 then -4 else 2) else (if b = s.1 + 1 then 0 else 2)

theorem property_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lL lM : C.Law),
      BadMinority C ∧ Contract.Banded C lL lM 0 2 ∧ ¬ C.Justified lL ∧ C.Justified lM := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit wPD (fun _ _ _ => ()) (fun _ _ => True)
  have hB : Contract.Banded C true false 0 2 := by
    intro s b
    show (wPD true s b < wPD false s b → wPD true s b ≤ 0 ∧ wPD false s b ≤ 2) ∧
      (wPD false s b < wPD true s b → 0 ≤ wPD false s b ∧ 2 ≤ wPD true s b)
    rcases s with ⟨j, z⟩
    fin_cases j <;> fin_cases b <;> norm_num [wPD]
  have hnet : ∀ᶠ T in atTop, Contract.netGain C true false T < 0 := Filter.Eventually.of_forall fun T => by
    rw [← Contract.value_id_sub, mk3_value, mk3_value]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Finset.univ_unique, Finset.sum_singleton]
    norm_num [wPD]
  have hsup : C.Superior false true := Contract.superior_of_banded hB (by norm_num) hnet
  exact ⟨C, true, false, mk3_badMinority _ _ _, hB,
    lethal_for_property_rejected (Set.mem_univ _) hB (by norm_num) hnet,
    (mk3_justified_iff _ _ _ false).2 (Contract.superior_asymm hsup)⟩

noncomputable def wNC (l : Fin 3) (s : Fin 3 × Bool) (b : Fin 3) : ℝ :=
  if b = s.1 then (if l = 0 then (if s.2 then -3 else -1/2) else if l = 1 then 0 else (if s.2 then -1 else -1/2))
  else if b = s.1 + 1 then (if l = 1 then -1 else 0) else 0

theorem necessity_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (saved owner : C.State → Fin 3) (lP lU lC : C.Law),
      BadMinority C ∧ LesserEvil C lP lC saved ∧ PairShift C lU lC saved owner ∧ ¬ C.Justified lP ∧
        ¬ C.Justified lU ∧ C.Justified lC := by
  let C := mk3 (kd := kd) (hna := hna) Bool (Fin 3) Unit wNC (fun _ _ _ => ()) (fun _ _ => True)
  have hN : LesserEvil C 0 2 (fun s => s.1) := by
    refine ⟨fun s b hb => ?_, fun s => ?_, ⟨((0 : Fin 3), true), ?_⟩⟩
    · show wNC 0 s b ≤ wNC 2 s b
      rcases s with ⟨j, z⟩
      fin_cases j <;> fin_cases b <;> cases z <;> simp_all [wNC]
    · show wNC 0 s s.1 ≤ wNC 2 s s.1
      rcases s with ⟨j, z⟩
      cases z <;> norm_num [wNC]
    · show wNC 0 ((0 : Fin 3), true) 0 < wNC 2 ((0 : Fin 3), true) 0
      norm_num [wNC]
  have hS : PairShift C 1 2 (fun s => s.1) (fun s => s.1 + 1) := by
    refine ⟨fun s => (fin3_succ_ne s.1).symm, fun _ => rfl, fun s => Or.inr ?_, fun s b h1 h2 => ?_,
      ⟨((0 : Fin 3), false), Or.inl ?_⟩⟩
    · show wNC 1 s (s.1 + 1) ≤ wNC 2 s s.1 ∧ wNC 1 s (s.1 + 1) ≤ wNC 2 s (s.1 + 1) ∧
        wNC 1 s s.1 + wNC 1 s (s.1 + 1) ≤ wNC 2 s s.1 + wNC 2 s (s.1 + 1)
      rcases s with ⟨j, z⟩
      fin_cases j <;> cases z <;> norm_num [wNC]
    · show wNC 1 s b ≤ wNC 2 s b
      rcases s with ⟨j, z⟩
      fin_cases j <;> fin_cases b <;> cases z <;> simp_all [wNC]
    · show wNC 1 ((0 : Fin 3), false) 0 + wNC 1 ((0 : Fin 3), false) (0 + 1) <
        wNC 2 ((0 : Fin 3), false) 0 + wNC 2 ((0 : Fin 3), false) (0 + 1)
      norm_num [wNC]
  have h0 := hN.superior
  have h1 := hS.superior
  refine ⟨C, _, _, 0, 1, 2, mk3_badMinority _ _ _, hN, hS, hN.prohibition_not_justified (Set.mem_univ _),
    hS.not_justified (Set.mem_univ _), Set.mem_univ _, fun l' _ hl' => ?_⟩
  fin_cases l'
  · exact Contract.superior_asymm h0 hl'
  · exact Contract.superior_asymm h1 hl'
  · exact superior_irrefl _ hl'

noncomputable def wLL (l : Bool) (_ : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  if l then (if b = 2 then -3 else 0) else (if b = 2 then 0 else -3)

theorem lives_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lP lK : C.Law),
      BadMinority C ∧ C.Superior lK lP ∧ ¬ C.Justified lP ∧ C.Justified lK := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit wLL (fun _ _ _ => ()) (fun _ _ => True)
  have hS : PairShift C false true (fun _ => 2) (fun _ => 0) := by
    refine ⟨fun _ => (by decide : (2 : Fin 3) ≠ 0), fun _ => rfl, fun s => Or.inr ?_, fun s b h1 h2 => ?_,
      ⟨((0 : Fin 3), ()), Or.inr ⟨1, (by decide : (1 : Fin 3) ≠ 2), (by decide : (1 : Fin 3) ≠ 0), ?_⟩⟩⟩
    · show wLL false s 0 ≤ wLL true s 2 ∧ wLL false s 0 ≤ wLL true s 0 ∧
        wLL false s 2 + wLL false s 0 ≤ wLL true s 2 + wLL true s 0
      norm_num [wLL]
    · show wLL false s b ≤ wLL true s b
      fin_cases b <;> simp_all [wLL]
    · show wLL false ((0 : Fin 3), ()) 1 < wLL true ((0 : Fin 3), ()) 1
      norm_num [wLL]
  exact ⟨C, false, true, mk3_badMinority _ _ _, hS.superior, hS.not_justified (Set.mem_univ _),
    (mk3_justified_iff _ _ _ true).2 (Contract.superior_asymm hS.superior)⟩

noncomputable def wAB (l : Bool) (s : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  if s.1 = 0 then (if l ∧ b = 1 then -3 else 0)
  else if l then (if b = s.1 then -3 else 0) else (if b = s.1 then 0 else -2)

noncomputable def honAB (s : Fin 3 × Unit) : ℝ := if s.1 = 0 then 0 else 1

theorem abuse_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lS lR : C.Law) (G : Finset (Fin 3)) (hon : C.State → ℝ),
      BadMinority C ∧ Contract.Exception C lS lR 0 G 3 hon ∧ Contract.Banded C lS lR (-2) 0 ∧
        C.Superior lR lS ∧ ¬ C.Justified lS ∧ C.Justified lR := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit wAB (fun _ _ _ => ()) (fun _ _ => True)
  have hE : Contract.Exception C true false 0 univ 3 honAB := by
    refine ⟨trivial, fun s b hb => absurd (Finset.mem_univ b) hb, fun s hs => ?_, fun s hs => ?_⟩
    · have h0 : s.1 = 0 := hs.symm
      show ∑ b : Fin 3, (1 : ℝ) * (wAB true s b - wAB false s b) = -3
      simp [wAB, h0]
    · have h0 : s.1 ≠ 0 := fun h => hs h.symm
      show ∑ b : Fin 3, (1 : ℝ) * (wAB true s b - wAB false s b) = honAB s
      rcases s with ⟨j, u⟩
      fin_cases j
      · exact absurd rfl h0
      · simp [Fin.sum_univ_three, wAB, honAB]
        norm_num
      · simp [Fin.sum_univ_three, wAB, honAB]
        norm_num
  have hB : Contract.Banded C true false (-2) 0 := by
    intro s b
    show (wAB true s b < wAB false s b → wAB true s b ≤ -2 ∧ wAB false s b ≤ 0) ∧
      (wAB false s b < wAB true s b → -2 ≤ wAB false s b ∧ 0 ≤ wAB true s b)
    rcases s with ⟨j, u⟩
    fin_cases j <;> fin_cases b <;> norm_num [wAB]
  have e1 : Contract.honestTotal C 0 honAB = 2 := by
    rw [Contract.honestTotal, Finset.sum_filter]
    simp [C, Fintype.sum_prod_type, Fin.sum_univ_three, honAB, Worlds.badJ]
    norm_num
  have e2 : Contract.pBad C 0 = 1 := by
    rw [Contract.pBad, Finset.sum_filter]
    simp [C, Fintype.sum_prod_type, Fin.sum_univ_three, Worlds.badJ]
  have hlt : Contract.honestTotal C 0 honAB < Contract.pBad C 0 * 3 := by
    rw [e1, e2]
    norm_num
  have hsup : C.Superior false true := hE.rule_superior hB (by norm_num) hlt
  exact ⟨C, true, false, univ, honAB, mk3_badMinority _ _ _, hE, hB, hsup,
    fun hj => hj.2 false (Set.mem_univ _) hsup, (mk3_justified_iff _ _ _ false).2 (Contract.superior_asymm hsup)⟩

def frK (l : Bool) (b : Fin 3) : Prop := l = true ∨ b ≠ 0

noncomputable def wSO (l : Bool) (_ : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  if l then (if b = 2 then -3 else 0) else (if b = 2 then 0 else -2)

theorem split_outside_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lP lK : C.Law),
      BadMinority C ∧ C.Justified lP ∧ C.Justified lK ∧
      (∀ T, C.value T id lP < C.value T id lK) ∧ (∀ T, C.value T (fun x => min x (-2)) lK <
        C.value T (fun x => min x (-2)) lP) ∧
      ¬ C.ProtectsExAnte lK ∧ C.ProtectsExAnte lP ∧ ¬ C.free lP 0 () ∧
      (∀ compt, ¬ C.WeighedFreedomStrict compt (fun _ _ _ => lK) lP) ∧
      Contract.stepSuffering C {l | C.Justified l} = {lP, lK} ∧
      ∀ (I : Institutions C) (t : ℝ), I.lift = (fun _ _ _ => lK) → Contract.Cascade C I t = {lK} := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit wSO (fun _ _ _ => ()) frK
  have hU : ∀ T, C.value T id false < C.value T id true := fun T => by
    rw [mk3_value, mk3_value]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Finset.univ_unique, Finset.sum_singleton]
    norm_num [wSO]
  have hM : ∀ T, C.value T (fun x => min x (-2)) true < C.value T (fun x => min x (-2)) false := fun T => by
    rw [mk3_value, mk3_value]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Finset.univ_unique, Finset.sum_singleton]
    norm_num [wSO]
  have hJK : C.Justified true :=
    (mk3_justified_iff _ _ _ true).2 (not_superior_of_lt chooser_id (Filter.Eventually.of_forall hU))
  have hJP : C.Justified false :=
    (mk3_justified_iff _ _ _ false).2 (not_superior_of_lt (chooser_min (-2)) (Filter.Eventually.of_forall hM))
  have hK : ¬ C.ProtectsExAnte true := by
    refine not_protectsExAnte_of (l' := false) (Set.mem_univ _) (s := ((0 : Fin 3), ())) (b := 2) ?_ id ?_ ?_
    · show max (-(wSO false ((0 : Fin 3), ()) 2)) 0 < max (-(wSO true ((0 : Fin 3), ()) 2)) 0
      norm_num [wSO]
    · show ∑ s : Fin 3 × Unit, (1 : ℝ) * wSO true s 2 < ∑ s : Fin 3 × Unit, (1 : ℝ) * wSO false s 2
      simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Finset.univ_unique, Finset.sum_singleton]
      norm_num [wSO]
    · intro b'
      show ∑ s : Fin 3 × Unit, (1 : ℝ) * max (-(wSO false s b')) 0 <
        ∑ s : Fin 3 × Unit, (1 : ℝ) * max (-(wSO true s 2)) 0
      simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Finset.univ_unique, Finset.sum_singleton]
      fin_cases b' <;> norm_num [wSO]
  have hP : C.ProtectsExAnte false := by
    intro s b l' _ h
    cases l'
    · exact absurd h (lt_irrefl _)
    · fin_cases b
      · refine Or.inr (Or.inr ⟨2, ?_, ?_⟩)
        · show ∑ s : Fin 3 × Unit, (1 : ℝ) * max (-(wSO false s 2)) 0 <
            ∑ s : Fin 3 × Unit, (1 : ℝ) * max (-(wSO true s 2)) 0
          simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Finset.univ_unique, Finset.sum_singleton]
          norm_num [wSO]
        show ∑ s : Fin 3 × Unit, (1 : ℝ) * max (-(wSO false s 0)) 0 ≤
          ∑ s : Fin 3 × Unit, (1 : ℝ) * max (-(wSO true s 2)) 0
        simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Finset.univ_unique, Finset.sum_singleton]
        norm_num [wSO]
      · refine Or.inr (Or.inr ⟨2, ?_, ?_⟩)
        · show ∑ s : Fin 3 × Unit, (1 : ℝ) * max (-(wSO false s 2)) 0 <
            ∑ s : Fin 3 × Unit, (1 : ℝ) * max (-(wSO true s 2)) 0
          simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Finset.univ_unique, Finset.sum_singleton]
          norm_num [wSO]
        show ∑ s : Fin 3 × Unit, (1 : ℝ) * max (-(wSO false s 1)) 0 ≤
          ∑ s : Fin 3 × Unit, (1 : ℝ) * max (-(wSO true s 2)) 0
        simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Finset.univ_unique, Finset.sum_singleton]
        norm_num [wSO]
      · exfalso
        change max (-(wSO true s 2)) 0 < max (-(wSO false s 2)) 0 at h
        norm_num [wSO] at h
  have hx : ¬ C.free false 0 () := by
    show ¬ frK false 0
    simp [frK]
  have hneg : ∀ (l : Bool) s b, C.welfare l s b = - C.suffering l s b := by
    intro l s b
    cases l <;> fin_cases b <;> simp [C, wSO] <;> norm_num
  have hJ : {l | C.Justified l} = ({false, true} : Set Bool) := by
    ext l; cases l <;> simp [hJP, hJK]
  have h1 : Contract.stepSuffering C {l | C.Justified l} = {false, true} := by
    rw [hJ]
    exact General.Cascade.filterOr_of_all (P := Contract.VeiledProtects C) fun l _ => by
      cases l
      · exact Contract.veiledProtects_of_justified_of_neg hneg hJP
      · exact Contract.veiledProtects_of_justified_of_neg hneg hJK
  refine ⟨C, false, true, mk3_badMinority _ _ _, hJP, hJK, hU, hM, hK, hP, hx,
    fun compt => prohibition_fails_freedom_step hx (Set.mem_univ _)
      (Filter.Eventually.of_forall fun T => (hU T).le), h1, fun I t hlift => ?_⟩
  refine General.cascade_of_two_steps ?_
  show Contract.filterOr C (Contract.stepSuffering C {l | C.Justified l})
    (Contract.WeighedFreedomStrict C I.competent I.lift) = {true}
  rw [h1, Set.pair_comm]
  refine General.filterOr_pair (Contract.weighedFreedomStrict_of_free fun b x => Or.inl rfl) ?_
  rw [hlift]
  exact prohibition_fails_freedom_step hx (Set.mem_univ _) (Filter.Eventually.of_forall fun T => (hU T).le)

noncomputable def wSI (l : Bool) (s : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  if l then (if b = s.1 then -3 else 0) else (if b = s.1 then 0 else -2)

theorem split_pool_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lP lK : C.Law),
      BadMinority C ∧ C.Justified lP ∧ C.Justified lK ∧
      (∀ T, C.value T id lP < C.value T id lK) ∧ (∀ T, C.value T (fun x => min x (-2)) lK <
        C.value T (fun x => min x (-2)) lP) ∧
      ¬ C.ProtectsExAnte lP ∧ C.ProtectsExAnte lK ∧ Contract.stepSuffering C {l | C.Justified l} = {lP, lK} := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit wSI (fun _ _ _ => ()) (fun _ _ => True)
  have hU : ∀ T, C.value T id false < C.value T id true := fun T => by
    rw [mk3_value, mk3_value]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Finset.univ_unique, Finset.sum_singleton]
    norm_num [wSI]
  have hM : ∀ T, C.value T (fun x => min x (-2)) true < C.value T (fun x => min x (-2)) false := fun T => by
    rw [mk3_value, mk3_value]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Finset.univ_unique, Finset.sum_singleton]
    norm_num [wSI]
  have hJK : C.Justified true :=
    (mk3_justified_iff _ _ _ true).2 (not_superior_of_lt chooser_id (Filter.Eventually.of_forall hU))
  have hJP : C.Justified false :=
    (mk3_justified_iff _ _ _ false).2 (not_superior_of_lt (chooser_min (-2)) (Filter.Eventually.of_forall hM))
  have hexp : ∀ b, C.expWelfare false b ≤ C.expWelfare true b := fun b => by
    show ∑ s : Fin 3 × Unit, (1 : ℝ) * wSI false s b ≤ ∑ s : Fin 3 × Unit, (1 : ℝ) * wSI true s b
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Finset.univ_unique, Finset.sum_singleton]
    fin_cases b <;> norm_num [wSI]
  have hP : ¬ C.ProtectsExAnte false := by
    refine not_protectsExAnte_of (l' := true) (Set.mem_univ _) (s := ((0 : Fin 3), ())) (b := 1) ?_ id ?_ ?_
    · show max (-(wSI true ((0 : Fin 3), ()) 1)) 0 < max (-(wSI false ((0 : Fin 3), ()) 1)) 0
      norm_num [wSI]
    · show ∑ s : Fin 3 × Unit, (1 : ℝ) * wSI false s 1 < ∑ s : Fin 3 × Unit, (1 : ℝ) * wSI true s 1
      simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Finset.univ_unique, Finset.sum_singleton]
      norm_num [wSI]
    · intro b'
      show ∑ s : Fin 3 × Unit, (1 : ℝ) * max (-(wSI true s b')) 0 <
        ∑ s : Fin 3 × Unit, (1 : ℝ) * max (-(wSI false s 1)) 0
      simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Finset.univ_unique, Finset.sum_singleton]
      fin_cases b' <;> norm_num [wSI]
  have hK : C.ProtectsExAnte true := by
    intro s b l' _ h
    cases l'
    · exact Or.inr (Or.inl (hexp b))
    · exact absurd h (lt_irrefl _)
  have hneg : ∀ (l : Bool) s b, C.welfare l s b = - C.suffering l s b := by
    intro l s b
    obtain ⟨j, u⟩ := s
    cases l <;> fin_cases b <;> fin_cases j <;> simp [C, wSI] <;> norm_num
  have hJ : {l | C.Justified l} = ({false, true} : Set Bool) := by
    ext l; cases l <;> simp [hJP, hJK]
  refine ⟨C, false, true, mk3_badMinority _ _ _, hJP, hJK, hU, hM, hP, hK, ?_⟩
  rw [hJ]
  exact General.Cascade.filterOr_of_all (P := Contract.VeiledProtects C) fun l _ => by
    cases l
    · exact Contract.veiledProtects_of_justified_of_neg hneg hJP
    · exact Contract.veiledProtects_of_justified_of_neg hneg hJK

noncomputable def wK1 (l : Bool) (_ : Fin 3 × Unit) (b : Fin 3) : ℝ := if l ∧ b = 0 then 0 else 1

theorem rules_override_veil :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (I : Institutions C) (lB lR : C.Law) (b : Fin 3) (x : Unit),
      BadMinority C ∧ ¬ C.free lB b x ∧ I.lift lB b x = lR ∧ C.Justified lB ∧ ¬ C.Justified lR ∧
      Lineages.ProtectsNoOne C I.competent lB lR b ∧
      lB ∉ Contract.PaternalismRules C I.toLiberties (fun _ _ _ => False) (fun _ _ _ => False) ∧
      ∀ t, Contract.Order C I t (fun _ _ _ => False) (fun _ _ _ => False) = {lR} := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit wK1 (fun _ _ _ => ()) frK
  let L : Liberties C := Worlds.mk3LibT (fun _ => Or.inl rfl) (Worlds.curtailsOne 0) (fun _ _ => True)
  let I : Institutions C := Worlds.mk3Inst L
  have hx : ¬ C.free false 0 () := by
    show ¬ frK false 0
    simp [frK]
  have hsup : C.Superior false true := by
    refine superior_of_paretoBetter ⟨fun s b => ?_, ⟨((0 : Fin 3), ()), 0, ?_⟩⟩
    · show wK1 true s b ≤ wK1 false s b
      fin_cases b <;> norm_num [wK1]
    · show wK1 true ((0 : Fin 3), ()) 0 < wK1 false ((0 : Fin 3), ()) 0
      norm_num [wK1]
  have hP0 : Lineages.ProtectsNoOne C I.competent false true 0 :=
    ⟨fun s c hc => by
      show wK1 false s c ≤ wK1 true s c
      simp [wK1, hc], fun _ hs => absurd trivial hs⟩
  have hnot : false ∉ Contract.PaternalismRules C I.toLiberties (fun _ _ _ => False) (fun _ _ _ => False) :=
    Lineages.not_mem_paternalismRules I.toLiberties hx (Set.mem_univ _) hP0
  have hin : true ∈ Contract.PaternalismRules C I.toLiberties (fun _ _ _ => False) (fun _ _ _ => False) :=
    Contract.mem_paternalismRules_of_free _ fun _ _ => Or.inl rfl
  refine ⟨C, I, false, true, 0, (), mk3_badMinority _ _ _, hx, rfl,
    (mk3_justified_iff _ _ _ false).2 (Contract.superior_asymm hsup), fun hj => hj.2 false (Set.mem_univ _) hsup,
    hP0, hnot, fun t => ?_⟩
  have hR : (Contract.PaternalismRules C I.toLiberties (fun _ _ _ => False) (fun _ _ _ => False) ∩
      C.feasible).Nonempty := ⟨true, hin, Set.mem_univ _⟩
  have hsub : ∀ l ∈ Contract.Order C I t (fun _ _ _ => False) (fun _ _ _ => False), l = true := fun l hl => by
    have hl' := (Contract.order_justifiedWithin hl hR).2.1
    cases l
    · exact absurd hl' hnot
    · rfl
  obtain ⟨l₀, hl₀⟩ := Contract.order_nonempty I t (fun _ _ _ => False) (fun _ _ _ => False)
    (Set.finite_univ : (Set.univ : Set Bool).Finite) ⟨true, Set.mem_univ _⟩
  exact Set.eq_singleton_iff_unique_mem.2 ⟨hsub l₀ hl₀ ▸ hl₀, hsub⟩

noncomputable def wK2 (l : Bool) (_ : Fin 3 × Unit) (b : Fin 3) : ℝ := if b = 0 then (if l then 0 else -2) else 1

theorem request_suffering_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lB lR : C.Law),
      BadMinority C ∧ C.Superior lR lB ∧ ¬ C.Justified lB ∧ ¬ C.ProtectsExAnte lB ∧ C.ProtectsExAnte lR := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit wK2 (fun _ _ _ => ()) frK
  have hsup : C.Superior true false := by
    refine superior_of_paretoBetter ⟨fun s b => ?_, ⟨((0 : Fin 3), ()), 0, ?_⟩⟩
    · show wK2 false s b ≤ wK2 true s b
      fin_cases b <;> norm_num [wK2]
    · show wK2 false ((0 : Fin 3), ()) 0 < wK2 true ((0 : Fin 3), ()) 0
      norm_num [wK2]
  have hB : ¬ C.ProtectsExAnte false := by
    refine request_ban_fails_P5 (lR := true) (Set.mem_univ _) (s := ((0 : Fin 3), ())) (b := 0) ?_ id ?_ ?_
    · show max (-(wK2 true ((0 : Fin 3), ()) 0)) 0 < max (-(wK2 false ((0 : Fin 3), ()) 0)) 0
      norm_num [wK2]
    · show ∑ s : Fin 3 × Unit, (1 : ℝ) * wK2 false s 0 < ∑ s : Fin 3 × Unit, (1 : ℝ) * wK2 true s 0
      simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Finset.univ_unique, Finset.sum_singleton]
      norm_num [wK2]
    · intro b'
      show ∑ s : Fin 3 × Unit, (1 : ℝ) * max (-(wK2 true s b')) 0 <
        ∑ s : Fin 3 × Unit, (1 : ℝ) * max (-(wK2 false s 0)) 0
      simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Finset.univ_unique, Finset.sum_singleton]
      fin_cases b' <;> norm_num [wK2]
  have hR : C.ProtectsExAnte true := by
    intro s b l' _ h
    exfalso
    have h0 : C.suffering true s b = 0 := by
      show max (-(wK2 true s b)) 0 = 0
      fin_cases b <;> norm_num [wK2]
    rw [h0] at h
    exact absurd h (not_lt.2 (C.suffering_nonneg l' s b))
  exact ⟨C, false, true, mk3_badMinority _ _ _, hsup, fun hj => hj.2 true (Set.mem_univ _) hsup, hB, hR⟩

noncomputable def wK3 (l : Bool) (s : Fin 3 × Bool) (b : Fin 3) : ℝ := if l ∧ b = 0 then (if s.2 then 2 else -3) else 1

def comptK3 (s : Fin 3 × Bool) (b : Fin 3) : Prop := s.2 = true ∨ b ≠ 0

theorem no_soft_measures :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (L : Liberties C) (lB : C.Law) (b : Fin 3) (x : Unit),
      BadMinority C ∧ ¬ C.free lB b x ∧ ¬ Lineages.ProtectsNoOne C L.competent lB (L.lift lB b x) b ∧
      lB ∈ Contract.PaternalismRules C L (fun _ _ _ => False) (fun _ _ _ => False) := by
  let C := mk3 (kd := kd) (hna := hna) Bool Bool Unit wK3 (fun _ _ _ => ()) frK
  let L : Liberties C := Worlds.mk3LibT (fun _ => Or.inl rfl) (Worlds.curtailsOne 0) comptK3
  have hx : ¬ C.free false 0 () := by
    show ¬ frK false 0
    simp [frK]
  have hnP : ¬ Lineages.ProtectsNoOne C L.competent false (L.lift false 0 ()) 0 := by
    intro h
    have h1 := h.2 ((0 : Fin 3), false) (by show ¬ comptK3 ((0 : Fin 3), false) 0; simp [comptK3])
    change wK3 false ((0 : Fin 3), false) 0 ≤ wK3 true ((0 : Fin 3), false) 0 at h1
    norm_num [wK3] at h1
  refine ⟨C, L, false, 0, (), mk3_badMinority _ _ _, hx, hnP, ?_, fun _ _ _ _ h => h.elim⟩
  intro b x hbx _ hpref
  have hb : b = 0 := by
    by_contra hne
    exact hbx (Or.inr hne)
  subst hb
  obtain ⟨T, hT⟩ := (hpref.apply (fun y => min y 1) (chooser_min 1)).exists
  have e1 : Contract.valueP C T (fun y => min y 1) (C.welfare false) = 18 := by
    simp only [Contract.valueP, Worlds.upto_pers]
    show ∑ s : Fin 3 × Bool, ∑ c : Fin 3, (1 : ℝ) * 1 * min (wK3 false s c) 1 = 18
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool]
    norm_num [wK3]
  have e2 : Contract.valueP C T (fun y => min y 1) (C.judged L.competent false (L.lift false 0 x) 0) = 6 := by
    simp only [Contract.valueP, Worlds.upto_pers, Contract.judged]
    simp [C, L, Worlds.mk3LibT, Fintype.sum_prod_type, Fin.sum_univ_three, comptK3, wK3]
    norm_num
  rw [e1, e2] at hT
  norm_num at hT

@[deprecated (since := "2026-12-11")] alias mk3_welfare := Worlds.mk3_welfare
@[deprecated (since := "2026-12-11")] alias instOf := Worlds.mk3Inst
@[deprecated (since := "2026-12-11")] alias libT := Worlds.mk3LibT

end Models

@[deprecated (since := "2026-12-11")] alias eventually_mem_pairs := Contract.eventually_mem_pairs
@[deprecated (since := "2026-12-11")] alias prefers_of_pairs := Contract.prefers_of_pairs
@[deprecated (since := "2026-12-11")] alias value_id_lt_of_pairs := Contract.value_id_lt_of_pairs
@[deprecated (since := "2026-12-11")] alias PairShift := Contract.PairShift
@[deprecated (since := "2026-12-11")] alias PairShift.pair := Contract.PairShift.pair
@[deprecated (since := "2026-12-11")] alias PairShift.superior := Contract.PairShift.superior
@[deprecated (since := "2026-12-11")] alias PairShift.not_justified := Contract.PairShift.not_justified
@[deprecated (since := "2026-12-11")] alias not_protectsExAnte_of := Contract.not_protectsExAnte_of
@[deprecated (since := "2026-12-11")] alias not_mem_cascade_of_not_protects := Contract.not_mem_cascade_of_not_protects
@[deprecated (since := "2026-12-11")] alias consent_ban_fails := Lineages.ban_fails
@[deprecated (since := "2026-12-11")] alias consent_ban_not_in_order := Lineages.ban_not_in_order

end Lex.Defences
