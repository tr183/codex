import Lex.Cyberspace
import Lex.Treaties
import Lex.Litigation
import Lex.HumanRights
import Lex.CriminalProcedure

open Finset Filter

namespace Lex.ConflictOfLaws

section Shift

variable {W : World} {C : Contract W}

abbrev LossyShift (C : Contract W) (x y : W.Being) (g h : ℝ) (lA lT : C.Law) : Prop :=
  Contracts.ExploitativeTerm C x y g h lA lT

theorem LossyShift.superior {x y : W.Being} {g h : ℝ} {lA lT : C.Law} (hS : LossyShift C x y g h lA lT)
    (hxy : x ≠ y) (hch : C.chance x = C.chance y) (hg : 0 ≤ g) (hgh : g < h) (hx : W.actor x) : C.Superior lT lA :=
  Contracts.ExploitativeTerm.superior hS hxy hch hg hgh hx

theorem LossyShift.not_justified {x y : W.Being} {g h : ℝ} {lA lT : C.Law} (hS : LossyShift C x y g h lA lT)
    (hxy : x ≠ y) (hch : C.chance x = C.chance y) (hg : 0 ≤ g) (hgh : g < h) (hx : W.actor x)
    (hf : lT ∈ C.feasible) : ¬ C.Justified lA :=
  Contracts.ExploitativeTerm.not_justified hS hxy hch hg hgh hx hf

end Shift

section ChoiceOfLaw

theorem autonomy_agreed_iff (g h : ℝ) : (∃ ρ, h ≤ ρ ∧ ρ ≤ g) ↔ h ≤ g := Contracts.informed_agree

theorem choice_ignores_third {g h : ℝ} (hg : 0 < g) (hgh : g < h) : 0 < g ∧ g - h < 0 :=
  ⟨hg, by linarith⟩

variable {W : World} {C : Contract W}

theorem unread_choice_not_justified {x y : W.Being} {g h : ℝ} {lA lT : C.Law} (hS : LossyShift C x y g h lA lT)
    (hxy : x ≠ y) (hch : C.chance x = C.chance y) (hg : 0 ≤ g) (hgh : g < h) (hx : W.actor x)
    (hf : lT ∈ C.feasible) : ¬ C.Justified lA :=
  LossyShift.not_justified hS hxy hch hg hgh hx hf

theorem third_party_choice_rejected {k t : W.Being} {lF lM : C.Law} (h : Contract.Harms C k t lF lM)
    (hk : W.actor k) (hf : lM ∈ C.feasible) : ¬ C.Justified lF :=
  h.not_justified hk hf

end ChoiceOfLaw

section Torts

theorem more_liability_more_care {X : Type*} {c π : X → ℝ} {H θ₁ θ₂ : ℝ} (hH : 0 < H) (hθ : θ₁ < θ₂) {x y : X}
    (hx : ∀ z, c x + θ₁ * H * π x ≤ c z + θ₁ * H * π z) (hy : ∀ z, c y + θ₂ * H * π y ≤ c z + θ₂ * H * π z) :
    π y ≤ π x := by
  have h1 := hx y
  have h2 := hy x
  have h3 : θ₂ * H * π y - θ₂ * H * π x ≤ θ₁ * H * π y - θ₁ * H * π x := by linarith
  have e : (θ₂ - θ₁) * H * (π y - π x) = (θ₂ * H * π y - θ₂ * H * π x) - (θ₁ * H * π y - θ₁ * H * π x) := by ring
  have hpos : 0 < (θ₂ - θ₁) * H := mul_pos (by linarith) hH
  by_contra hc
  have hc' : π x < π y := not_le.1 hc
  have : 0 < (θ₂ - θ₁) * H * (π y - π x) := mul_pos hpos (by linarith)
  linarith

theorem act_place_underprotects {D : Set ℝ} {c : ℝ → ℝ} {β β' x y : ℝ} (hβ : β < β') (hx : x ∈ D) (hy : y ∈ D)
    (hxmax : ∀ z ∈ D, β * z - c z ≤ β * x - c x) (hymax : ∀ z ∈ D, β' * z - c z ≤ β' * y - c y) : x ≤ y :=
  Cyberspace.host_underenforces hβ hx hy hxmax hymax

variable {W : World} {C : Contract W}

theorem loci_actus_rejected {x y : W.Being} {g h : ℝ} {lA lT : C.Law} (hS : LossyShift C x y g h lA lT)
    (hxy : x ≠ y) (hch : C.chance x = C.chance y) (hg : 0 ≤ g) (hgh : g < h) (hx : W.actor x)
    (hf : lT ∈ C.feasible) : ¬ C.Justified lA :=
  LossyShift.not_justified hS hxy hch hg hgh hx hf

end Torts

section Jurisdiction

theorem forum_shopping {ι : Type*} {D : Set ι} {a : ι → ℝ} {d d₀ j : ι} (hmax : ∀ i ∈ D, a i ≤ a d) (hj : j ∈ D)
    (hgt : a d₀ < a j) : a d₀ < a d :=
  lt_of_lt_of_le hgt (hmax j hj)

theorem uniform_rules_neutral {ι : Type*} {D : Set ι} {a : ι → ℝ} {A : ℝ} (h : ∀ i ∈ D, a i = A) {d : ι}
    (hd : d ∈ D) : a d = A :=
  h d hd

variable {W : World}

theorem defendant_forum_enforceable {G : Cyberspace.Geography W} {pol : G.Site → G.Polity}
    (hP : G.Partition pol) {b : W.Being} {x : G.Site} (hx : x ∈ G.hw b) : G.Enforceable (pol x) b :=
  Cyberspace.Geography.enforceable_pol hP hx

variable {C : Contract W}

theorem unreached_forum_rejected {G : Cyberspace.Geography W} {pol : G.Site → G.Polity} (hP : G.Partition pol)
    {k t : W.Being} {lU lH : C.Law} {jU : G.Polity} (hjU : ∀ y ∈ G.hw k, pol y ≠ jU) {x : G.Site} (hx : x ∈ G.hw k)
    (harm : Contract.HarmInBadHands C lU lH k t) (hf : lH ∈ C.feasible) : ¬ C.Justified lU :=
  Cyberspace.unreached_rule_rejected hP hjU hx harm hf

end Jurisdiction

section Recognition

variable {W : World} {C : Contract W}

theorem unconditional_recognition_rejected {k t : W.Being} {lU lC : C.Law} (h : Contract.Harms C k t lU lC)
    (hk : W.actor k) (hf : lC ∈ C.feasible) : ¬ C.Justified lU :=
  h.not_justified hk hf

alias recognition_review_superior := Checks.Remedy.superior

theorem merits_review_waste {eF eD L k : ℝ} (hk : 0 < k) (he : eF ≤ eD) (hL : 0 ≤ L) : eF * L < eD * L + k := by
  nlinarith [mul_le_mul_of_nonneg_right he hL]

theorem refusal_rejected {x y : W.Being} {g h : ℝ} {lA lT : C.Law} (hS : LossyShift C x y g h lA lT)
    (hxy : x ≠ y) (hch : C.chance x = C.chance y) (hg : 0 ≤ g) (hgh : g < h) (hx : W.actor x)
    (hf : lT ∈ C.feasible) : ¬ C.Justified lA :=
  LossyShift.not_justified hS hxy hch hg hgh hx hf

theorem award_agreed_iff (g h : ℝ) : (∃ ρ, h ≤ ρ ∧ ρ ≤ g) ↔ h ≤ g :=
  Litigation.arbitration_agreed_iff g h

theorem unread_award_not_justified {x y : W.Being} {g h : ℝ} {lA lT : C.Law}
    (hT : Contracts.ExploitativeTerm C x y g h lA lT) (hxy : x ≠ y) (hch : C.chance x = C.chance y) (hg : 0 ≤ g)
    (hgh : g < h) (hx : W.actor x) (hf : lT ∈ C.feasible) : ¬ C.Justified lA :=
  Litigation.unread_clause_not_justified hT hxy hch hg hgh hx hf

end Recognition

section Through

variable {W : World} {C : Contract W}

theorem through_another {lX lD : C.Law} (hD : lD ∈ C.feasible) (heq : ∀ s b, C.welfare lX s b = C.welfare lD s b)
    (hn : ¬ C.Justified lD) : ¬ C.Justified lX :=
  fun hX => hn (Contract.justified_congr hX hD fun s b => (heq s b).symm)

theorem no_recognition_through_another {lR lD lB : C.Law} (hB : lB ∈ C.feasible) (hsup : C.Superior lB lD)
    (hle : ∀ s b, C.welfare lR s b ≤ C.welfare lD s b) : ¬ C.Justified lR :=
  Contract.through_another_le hB hsup hle

theorem evidence_through_another {lM lD lB : C.Law} (hB : lB ∈ C.feasible) (hsup : C.Superior lB lD)
    (hle : ∀ s b, C.welfare lM s b ≤ C.welfare lD s b) : ¬ C.Justified lM :=
  Contract.through_another_le hB hsup hle

end Through

section Abduction

noncomputable def abductPay (ret : Bool) (g e : ℝ) : ℝ := if ret then -e else g - e

theorem return_removes_gain (g g' e : ℝ) : abductPay true g e = abductPay true g' e := rfl

theorem return_deters {g e : ℝ} (he : 0 < e) : abductPay true g e < 0 := by
  simp only [abductPay, ite_true]
  linarith

theorem keep_invites {g e : ℝ} (hge : e < g) : 0 < abductPay false g e := by
  simp only [abductPay, Bool.false_eq_true, ite_false]
  linarith

theorem return_window {d : ℝ → ℝ} (hd : Monotone d) {B τ₁ τ : ℝ} (h1 : B < d τ₁) (hτ : τ₁ ≤ τ) : B < d τ :=
  lt_of_lt_of_le h1 (hd hτ)

variable {W : World} {C : Contract W}

theorem keep_rule_rejected {k t : W.Being} {lK lR : C.Law} (h : Contract.Harms C k t lK lR) (hk : W.actor k)
    (hf : lR ∈ C.feasible) : ¬ C.Justified lK :=
  h.not_justified hk hf

theorem grave_risk_exception {l l' : C.Law} (hl' : l' ∈ C.feasible) {s : C.State} {b : W.Being}
    (hless : C.suffering l' s b < C.suffering l s b) (hnc : ¬ C.consents l s b)
    (hexp : C.expWelfare l b < C.expWelfare l' b)
    (hno : ∀ b', Contract.expSuffering C l' b' < Contract.expSuffering C l b) : ¬ C.ProtectsExAnte l :=
  HumanRights.return_fails_step0 hl' hless hnc hexp hno

theorem custody_by_interest {lP lI : C.Law} {p c : W.Being} (hpc : p ≠ c) (hch : C.chance p = C.chance c)
    (hgive : ∀ s, C.welfare lP s c ≤ C.welfare lI s p) (hget : ∀ s, C.welfare lP s c ≤ C.welfare lI s c)
    (hstake : ∀ s, C.welfare lP s p + C.welfare lP s c ≤ C.welfare lI s p + C.welfare lI s c)
    (hrest : ∀ s b, b ≠ p → b ≠ c → C.welfare lP s b ≤ C.welfare lI s b)
    (hs : ∃ s, C.welfare lP s c < C.welfare lI s c ∧ C.welfare lI s c ≤ C.welfare lI s p) : C.Superior lI lP :=
  Family.best_interest hpc hch hgive hget hstake hrest hs

end Abduction

section Criminal

theorem membership_adds {p q : ℝ} (hp : p < 1) (hq : 0 < q) : p < p + (1 - p) * q := by
  have := mul_pos (sub_pos.2 hp) hq
  linarith

theorem membership_deters {p q g k : ℝ} (hp : p ≤ 1) (hq : 0 ≤ q) (hgk : 0 ≤ g + k)
    (hd : International.attackGain p g k ≤ 0) : International.attackGain (p + (1 - p) * q) g k ≤ 0 :=
  International.deterred_mono hgk (by nlinarith [mul_nonneg (sub_nonneg.2 hp) hq]) hd

theorem universal_adds {a b : ℝ} (ha : a ≤ 1) (hb : 0 ≤ b) : a ≤ 1 - (1 - a) * (1 - b) := by
  nlinarith [mul_nonneg (sub_nonneg.2 ha) hb]

theorem unreached_undeterred' {g f : ℝ} (hg : 0 < g) : 0 * f < g :=
  Cyberspace.unreached_undeterred hg

theorem cumulative_excess {f : ℝ} (hf : 0 < f) {n : ℕ} (hn : 2 ≤ n) : f < n * f := by
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith

theorem credit_restores (f₁ f₂ : ℝ) : f₁ + max (f₂ - f₁) 0 = max f₁ f₂ := by
  rcases le_total f₁ f₂ with h | h
  · rw [max_eq_left (sub_nonneg.2 h), max_eq_right h]
    ring
  · rw [max_eq_right (sub_nonpos.2 h), max_eq_left h]
    ring

variable {W : World} {C : Contract W}

theorem effects_level {t : C.Task} {j : C.Level} (ha : C.able j t) {k v : W.Being} (hk : k ∈ C.affected t)
    (hv : v ∈ C.affected t) : k ∈ C.scope j ∧ v ∈ C.scope j :=
  Cyberspace.cooperation_level ha hk hv

theorem cyber_offender_forum {G : Cyberspace.Geography W} {pol : G.Site → G.Polity} (hP : G.Partition pol)
    {k t : W.Being} {x : G.Site} (hk : G.hw k = {x}) {lU lH : C.Law} {jU : G.Polity} (hj : jU ≠ pol x)
    (harm : Contract.HarmInBadHands C lU lH k t) (hf : lH ∈ C.feasible) : ¬ C.Justified lU :=
  Cyberspace.hardware_rule hP hk hj harm hf

end Criminal

section Extradition

variable {W : World} {C : Contract W}

theorem double_criminality {lift : C.Law → W.Being → W.Liberty → C.Law} {l lX : C.Law} {b : W.Being}
    {x : W.Liberty} (hsov : ∀ s, C.welfare l s b ≤ C.welfare (lift l b x) s b) (hf : lift l b x ∈ C.feasible)
    (hsr : Criminal.SelfRegarding C lift l b x) (hu : Criminal.OfUse C lift l b x)
    (hle : ∀ s c, C.welfare lX s c ≤ C.welfare l s c) : ¬ C.Justified lX :=
  Contract.through_another_le hf (Criminal.criminalizing_not_justified (lift := lift) hsov hf hsr hu).1 hle

theorem extradition_to_captured_rejected {k t : W.Being} {lU lC : C.Law} (h : Contract.Harms C k t lU lC)
    (hk : W.actor k) (hf : lC ∈ C.feasible) : ¬ C.Justified lU :=
  h.not_justified hk hf

alias extradition_review_superior := Checks.Remedy.superior

theorem extradition_fails_step0 {l l' : C.Law} (hl' : l' ∈ C.feasible) {s : C.State} {b : W.Being}
    (hless : C.suffering l' s b < C.suffering l s b) (hnc : ¬ C.consents l s b)
    (hexp : C.expWelfare l b < C.expWelfare l' b)
    (hno : ∀ b', Contract.expSuffering C l' b' < Contract.expSuffering C l b) : ¬ C.ProtectsExAnte l :=
  HumanRights.return_fails_step0 hl' hless hnc hexp hno

theorem aut_dedere_aut_judicare {g f r : ℝ} (hg : 0 < g) (hr : 0 < r) :
    0 * f < g ∧ (g ≤ r * f ↔ g / r ≤ f) :=
  ⟨Cyberspace.unreached_undeterred hg, Cyberspace.cooperation_deters_iff hr⟩

end Extradition

section Colonies

theorem registry_fixes_forum {ι : Type*} {D : Set ι} {f : ι → ℝ} {d d₀ : ι} (hmin : ∀ j ∈ D, f d ≤ f j) {j : ι}
    (hj : j ∈ D) (hlax : f j < f d₀) : f d < f d₀ :=
  Cyberspace.reregistration_escapes hmin hj hlax

variable {W : World} {C : Contract W}

theorem colony_forum (V : Levels C) {delay : Place → Place → ℝ} {site : C.Task → Place} {response : C.Task → ℝ}
    (hD : International.LightDelay C V delay site response) {l : C.Law} (hP4 : C.SubsidiaryCapable V.move V.can l)
    {t : C.Task} (hfast : International.Fast delay site response t) : V.seat (C.assigned l t) = site t :=
  International.colony_decides V hD hP4 hfast

end Colonies

namespace Models

open Worlds (mk3 mk3_value mk3_badMinority mk3_justified_iff)

variable {kd : Fin 3 → Kind} {hna : ∀ b, kd b ≠ .animal}

noncomputable def wS (l : Bool) (_ : Fin 3 × Unit) : Fin 3 → ℝ := if l then ![2, 2, 2] else ![3, 0, 2]

theorem shift_consistent :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lA lT : C.Law), BadMinority C ∧ LossyShift C 0 1 1 2 lA lT ∧
      C.Justified lT ∧ ¬ C.Justified lA := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit wS (fun _ _ _ => ()) (fun _ _ => True)
  have hS : LossyShift C 0 1 1 2 false true := by
    refine ⟨fun s => ?_, fun s => ?_, fun s => ?_, fun s b h0 h1 => ?_⟩
    · show wS false s 0 = wS true s 0 + 1
      norm_num [wS]
    · show wS false s 1 = wS true s 1 - 2
      norm_num [wS]
    · show wS true s 1 - 2 ≤ wS true s 0
      norm_num [wS]
    · fin_cases b
      · exact absurd rfl h0
      · exact absurd rfl h1
      · show wS false s 2 ≤ wS true s 2
        norm_num [wS]
  have hsup : C.Superior true false :=
    LossyShift.superior hS (show (0 : Fin 3) ≠ 1 by decide) rfl (by norm_num) (by norm_num) trivial
  exact ⟨C, false, true, mk3_badMinority _ _ _, hS,
    (mk3_justified_iff _ _ _ true).2 (Contract.superior_asymm hsup),
    fun hj => hj.2 true (Set.mem_univ _) hsup⟩

noncomputable def wS' (l : Bool) (_ : Fin 3 × Unit) : Fin 3 → ℝ := if l then ![2, 2, 2] else ![4, 1, 2]

theorem shift_needed :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lA lT : C.Law), BadMinority C ∧ LossyShift C 0 1 2 1 lA lT ∧
      C.Justified lA := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit wS' (fun _ _ _ => ()) (fun _ _ => True)
  have hS : LossyShift C 0 1 2 1 false true := by
    refine ⟨fun s => ?_, fun s => ?_, fun s => ?_, fun s b h0 h1 => ?_⟩
    · show wS' false s 0 = wS' true s 0 + 2
      norm_num [wS']
    · show wS' false s 1 = wS' true s 1 - 1
      norm_num [wS']
    · show wS' true s 1 - 1 ≤ wS' true s 0
      norm_num [wS']
    · fin_cases b
      · exact absurd rfl h0
      · exact absurd rfl h1
      · show wS' false s 2 ≤ wS' true s 2
        norm_num [wS']
  refine ⟨C, false, true, mk3_badMinority _ _ _, hS, ?_⟩
  refine (mk3_justified_iff _ _ _ false).2 (Contract.not_superior_of_lt chooser_id
    (Filter.Eventually.of_forall fun T => ?_))
  rw [mk3_value, mk3_value]
  norm_num [wS']

noncomputable def wK (l : Bool) (s : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  if l = false ∧ s.1 = 0 ∧ b = 1 then 0 else 1

theorem capture_consistent :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lU lC : C.Law), BadMinority C ∧ Contract.Harms C 0 1 lU lC ∧
      C.Justified lC ∧ ¬ C.Justified lU := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit wK (fun _ _ _ => ()) (fun _ _ => True)
  have hH : Contract.Harms C 0 1 false true := by
    refine ⟨fun s => ?_, fun s hs => ?_, fun s c hc => ?_⟩
    · show wK false s 1 ≤ wK true s 1
      unfold wK
      split_ifs <;> simp_all
    · have h0 : s.1 = 0 := hs.symm
      show wK false s 1 < wK true s 1
      simp [wK, h0]
    · show wK false s c ≤ wK true s c
      simp [wK, hc]
  have hsup : C.Superior true false := hH.superior trivial
  exact ⟨C, false, true, mk3_badMinority _ _ _, hH,
    (mk3_justified_iff _ _ _ true).2 (Contract.superior_asymm hsup),
    hH.not_justified trivial (Set.mem_univ _)⟩

theorem capture_needed :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lU lC : C.Law), BadMinority C ∧ ¬ Contract.Harms C 0 1 lU lC ∧
      C.Justified lU := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit (fun _ _ _ => (1 : ℝ)) (fun _ _ _ => ()) (fun _ _ => True)
  refine ⟨C, false, true, mk3_badMinority _ _ _, fun h => ?_, ?_⟩
  · exact (lt_irrefl (1 : ℝ)) (h.lt_of_bad ((0 : Fin 3), ()) rfl)
  · exact (mk3_justified_iff _ _ _ false).2 (Contract.not_superior_of_le fun _ _ => le_rfl)

end Models

@[deprecated (since := "2026-12-11")] alias through_another_le := Contract.through_another_le

end Lex.ConflictOfLaws
