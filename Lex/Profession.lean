import Lex.Obligations
import Lex.Administration

open Finset Filter

namespace Lex.Profession

open Contract (not_justified_of_superior superior_of_paretoBetter superior_irrefl)

section Loyalty

theorem loyalty_deterred_iff {g q f D : ℝ} (hD : 0 < D) :
    (∀ d, 0 ≤ d → d ≤ D → Corporations.divert g q f d ≤ Corporations.divert g q f 0) ↔ g ≤ q * (1 + f) :=
  Obligations.fiduciary_deterred_iff hD

variable {W : World} {C : Contract W}

theorem one_counsel_superior {a x y : W.Being} {lI lC : C.Law} {t : C.State → ℝ}
    (h : Obligations.BothSides C a a x y lI lC t) (hxy : x ≠ y) (hch : C.chance x = C.chance y)
    (ha : W.actor a) : C.Superior lC lI :=
  h.superior_of_together hxy hch ha fun _ hs => hs

theorem one_counsel_not_justified {a x y : W.Being} {lI lC : C.Law} {t : C.State → ℝ}
    (h : Obligations.BothSides C a a x y lI lC t) (hxy : x ≠ y) (hch : C.chance x = C.chance y)
    (ha : W.actor a) (hf : lC ∈ C.feasible) : ¬ C.Justified lI :=
  not_justified_of_superior hf (one_counsel_superior h hxy hch ha)

theorem firm_conflict_superior {a₁ a₂ x y : W.Being} {lI lC : C.Law} {t : C.State → ℝ}
    (h : Obligations.BothSides C a₁ a₂ x y lI lC t) (hxy : x ≠ y) (hch : C.chance x = C.chance y)
    (hL : Corporations.LineageControl C) (K : Control C)
    (hown : ∀ s b, C.bad s b ↔ C.bad s (K.owner (.inl b))) (hS : K.Same a₁ a₂) (ha : W.actor a₁) :
    C.Superior lC lI :=
  h.control_superior hxy hch hL K hown hS ha

theorem screen_protects_nothing {a₁ a₂ x y : W.Being} {lI lC : C.Law} {t : C.State → ℝ}
    (h : Obligations.BothSides C a₁ a₂ x y lI lC t) (hno : ∀ s, ¬ (C.bad s a₁ ∧ C.bad s a₂)) (s : C.State) :
    C.welfare lC s x = C.welfare lI s x ∧ C.welfare lC s y = C.welfare lI s y :=
  h.no_transfer hno s

end Loyalty

section ConfidentialityClean

def Tells (conf : Bool) (a k : ℝ) : Prop := conf = true ∨ k ≤ a

noncomputable def evidence (conf : Bool) (a k e : ℝ) : ℝ := if conf = false ∧ k ≤ a then e else 0

noncomputable def advice (conf : Bool) (a k : ℝ) : ℝ := if conf = true ∨ k ≤ a then a else 0

theorem nothing_lost_from_unwilling {a k e : ℝ} (hk : a < k) (ha : 0 ≤ a) :
    evidence false a k e = evidence true a k e ∧ advice false a k ≤ advice true a k := by
  have hn : ¬ k ≤ a := not_le.2 hk
  refine ⟨?_, ?_⟩
  · simp [evidence, hn]
  · simp [advice, hn, ha]

theorem evidence_lost_only_from_willing {a k e : ℝ} (h : evidence false a k e ≠ evidence true a k e) : k ≤ a := by
  by_contra hn
  exact h (by simp [evidence, hn])

end ConfidentialityClean

section FutureHarmVeil

variable {W : World} {C : Contract W}

structure FutureHarm (C : Contract W) (c v : W.Being) (lA lE : C.Law) : Prop where
  client : ∀ s, C.welfare lE s c = C.welfare lA s c
  victim : ∀ s, C.welfare lA s v ≤ C.welfare lE s v
  rest : ∀ s b, b ≠ c → b ≠ v → C.welfare lA s b ≤ C.welfare lE s b
  prevents : ∃ s, C.bad s c ∧ C.welfare lA s v < C.welfare lE s v

variable {c v : W.Being} {lA lE : C.Law}

theorem FutureHarm.paretoBetter (h : FutureHarm C c v lA lE) : C.ParetoBetter lE lA :=
  let ⟨s, _, hs⟩ := h.prevents
  Contract.paretoBetter_of_pair (fun s => (h.client s).ge) h.victim h.rest ⟨s, Or.inr hs⟩

theorem FutureHarm.superior (h : FutureHarm C c v lA lE) : C.Superior lE lA :=
  superior_of_paretoBetter h.paretoBetter

theorem FutureHarm.not_justified (h : FutureHarm C c v lA lE) (hf : lE ∈ C.feasible) : ¬ C.Justified lA :=
  not_justified_of_superior hf h.superior

theorem selfish_counsel_silent {l : C.Law} {s : C.State} {k : W.Being} (hk : W.actor k) (hs : C.selfish s k)
    {disclose silent : C.Action} (hlt : C.payoffIf l s k disclose < C.payoffIf l s k silent) :
    C.act l s k ≠ disclose :=
  Contract.act_ne_of_lt hk hs hlt

end FutureHarmVeil

theorem duty_discloses_iff {k q S : ℝ} : -(q * S) ≤ -k ↔ k ≤ q * S := by
  constructor <;> intro h <;> linarith

theorem least_sanction_iff {k q S : ℝ} (hq : 0 < q) : k ≤ q * S ↔ k / q ≤ S := by
  rw [div_le_iff₀ hq, mul_comm]

section Candour

variable {W : World} {C : Contract W}

theorem candour_superior {F : Windfalls C} {opp cl : W.Being} {lN lK : C.Law} {t : C.State → ℝ}
    (h : Obligations.MistakenPayment C F opp cl lN lK t) : C.Superior lK lN :=
  h.superior

theorem candour_not_justified {F : Windfalls C} {opp cl : W.Being} {lN lK : C.Law} {t : C.State → ℝ}
    (h : Obligations.MistakenPayment C F opp cl lN lK t) (hf : lK ∈ C.feasible) : ¬ C.Justified lN :=
  h.not_justified hf

end Candour

section Fees

theorem contingency_strict {q x c f : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hc : 0 < c) (hqx : c ≤ q * x)
    (hf : f * (q * x) = c) :
    ∃ φ, Chooser φ ∧ q * φ (x - c) + (1 - q) * φ (-c) < q * φ ((1 - f) * x) + (1 - q) * φ 0 := by
  have hx : 0 < x := by
    by_contra hn
    push Not at hn
    nlinarith
  have h1 : 0 ≤ x - c := by nlinarith
  have hfx : (1 - f) * x * q = q * x - c := by linear_combination (-1 : ℝ) * hf
  have h2 : 0 ≤ (1 - f) * x := by
    by_contra hn
    push Not at hn
    nlinarith
  refine ⟨fun z => min z 0, chooser_min 0, ?_⟩
  simp only [min_eq_right h1, min_eq_right h2, min_eq_left (by linarith : -c ≤ 0), min_self]
  nlinarith

end Fees

section Regulation

theorem reserve_price {a b c : ℝ} (hb : 0 < b) (hac : c < a) :
    a - b * ((a - c) / (2 * b)) = (a + c) / 2 ∧ c < (a + c) / 2 := by
  refine ⟨?_, by linarith⟩
  have : b * ((a - c) / (2 * b)) = (a - c) / 2 := by
    field_simp
  rw [this]
  ring

theorem verify_pays_iff {k e r L : ℝ} : k + e * (1 - r) * L < e * L ↔ k < e * r * L := by
  constructor <;> intro h <;> nlinarith

variable {W : World} {C : Contract W}

theorem reserve_not_justified {lR lC : C.Law} (h : Administration.Informed C lR lC) (hf : lC ∈ C.feasible) :
    ¬ C.Justified lR :=
  h.licensing_not_justified hf

structure OwnerLiability (C : Contract W) (cl : W.Being) (lB lO : C.Law) : Prop where
  client : ∀ s, C.welfare lB s cl ≤ C.welfare lO s cl
  rest : ∀ s b, b ≠ cl → C.welfare lB s b ≤ C.welfare lO s b
  gain : ∃ s b, C.welfare lB s b < C.welfare lO s b

variable {cl : W.Being} {lB lO : C.Law}

theorem OwnerLiability.superior (h : OwnerLiability C cl lB lO) : C.Superior lO lB := by
  refine superior_of_paretoBetter ⟨fun s b => ?_, h.gain⟩
  by_cases hb : b = cl
  · rw [hb]; exact h.client s
  · exact h.rest s b hb

theorem OwnerLiability.ban_not_justified (h : OwnerLiability C cl lB lO) (hf : lO ∈ C.feasible) :
    ¬ C.Justified lB :=
  not_justified_of_superior hf h.superior

end Regulation

namespace Models

open Worlds.Kinds (B worldK mkF mkF_badMinority mkF_value mkP mkP_transfers pW)
open Contract (JointCost)

noncomputable def ocW : Bool → Fin 3 → B → ℝ
  | false, s, b => if b = 0 then (if s = 2 then 3 else 2) else if b = 1 then (if s = 2 then 0 else 1) else 0
  | true, _, b => if b = 0 then 2 else if b = 1 then 1 else 0

noncomputable def ocT (s : Fin 3) : ℝ := if s = 2 then 1 else 0

noncomputable abbrev cOC : Contract worldK := mkF Bool Set.univ ocW fun _ _ _ => True

theorem one_counsel_model :
    Obligations.BothSides cOC 2 2 0 1 false true ocT ∧ cOC.Superior true false ∧ ¬ cOC.Justified false ∧
      BadMinority cOC := by
  have hB : Obligations.BothSides cOC 2 2 0 1 false true ocT := by
    refine ⟨fun s => ?_, fun s => ?_, fun s => ?_, fun s => ?_, fun s b hb0 hb1 => ?_, fun s hp => ?_,
      fun s hs _ => ?_⟩
    · show ocW true s 0 = ocW false s 0 - ocT s
      fin_cases s <;> norm_num [ocW, ocT]
    · show ocW true s 1 = ocW false s 1 + ocT s
      fin_cases s <;> norm_num [ocW, ocT]
    · unfold ocT; split_ifs <;> norm_num
    · show ocW false s 1 ≤ ocW false s 0 - ocT s
      fin_cases s <;> norm_num [ocW, ocT]
    · show ocW false s b ≤ ocW true s b
      obtain rfl : b = 2 := by fin_cases b <;> simp_all
      norm_num [ocW]
    · have h2 : s = 2 := by
        by_contra hne
        simp [ocT, hne] at hp
      exact ⟨h2, h2⟩
    · have h2 : s = 2 := hs
      subst h2
      show 0 < ocT 2 ∧ ocW false 2 1 + ocT 2 ≤ ocW false 2 0 - ocT 2
      norm_num [ocW, ocT]
  have hs : cOC.Superior true false := one_counsel_superior hB (by decide) rfl trivial
  exact ⟨hB, hs, not_justified_of_superior (Set.mem_univ _) hs, mkF_badMinority⟩

noncomputable def fhW : Bool → Fin 3 → B → ℝ
  | false, s, b => if s = 1 ∧ b = 0 then -2 else 0
  | true, _, _ => 0

noncomputable abbrev cFH : Contract worldK := mkF Bool Set.univ fhW fun _ _ _ => True

theorem futureHarm_model :
    FutureHarm cFH 1 0 false true ∧ ¬ cFH.Justified false ∧ cFH.Justified true ∧ BadMinority cFH := by
  have hF : FutureHarm cFH 1 0 false true := by
    refine ⟨fun s => ?_, fun s => ?_, fun s b hb1 hb0 => ?_, ⟨1, rfl, ?_⟩⟩
    · show fhW true s 1 = fhW false s 1
      simp [fhW]
    · show fhW false s 0 ≤ fhW true s 0
      fin_cases s <;> norm_num [fhW]
    · show fhW false s b ≤ fhW true s b
      simp [fhW, hb0]
    · show fhW false 1 0 < fhW true 1 0
      norm_num [fhW]
  refine ⟨hF, hF.not_justified (Set.mem_univ _), ⟨Set.mem_univ _, fun l' _ => ?_⟩, mkF_badMinority⟩
  cases l'
  · exact Contract.not_superior_of_le fun s b => hF.paretoBetter.1 s b
  · exact superior_irrefl _

noncomputable def chW : Bool → Fin 3 → B → ℝ
  | false, s, b => if s = 1 ∧ b = 0 then -2 else 0
  | true, s, b => if s ≠ 1 ∧ b = 1 then -2 else 0

noncomputable abbrev cCH : Contract worldK := mkF Bool Set.univ chW fun _ _ _ => True

theorem chill_needed : ¬ FutureHarm cCH 1 0 false true ∧ cCH.Justified false ∧ BadMinority cCH := by
  refine ⟨fun h => ?_, ⟨Set.mem_univ _, fun l' _ => ?_⟩, mkF_badMinority⟩
  · have h0 := h.client 0
    revert h0
    show ¬ chW true 0 1 = chW false 0 1
    norm_num [chW]
  · cases l'
    · exact superior_irrefl _
    · refine Contract.not_superior_of_lt chooser_id (Filter.Eventually.of_forall fun T => ?_)
      rw [mkF_value, mkF_value]
      norm_num [Fin.sum_univ_three, chW]

noncomputable def apW : Bool → Fin 3 → B → ℝ
  | false, _, b => if b = 0 then -1 else 0
  | true, _, b => if b = 0 then -1 / 2 else if b = 1 then 1 / 2 else 0

noncomputable abbrev cAP : Contract worldK := mkF Bool Set.univ apW fun _ _ _ => True

theorem ai_provider_model :
    worldK.kind 1 = .ai ∧ Administration.Informed cAP false true ∧ ¬ cAP.Justified false ∧ cAP.Justified true ∧
      BadMinority cAP := by
  have hI : Administration.Informed cAP false true := by
    refine ⟨fun s b => ?_, ⟨0, 0, ?_⟩⟩
    · show apW false s b ≤ apW true s b
      fin_cases b <;> norm_num [apW]
    · show apW false 0 0 < apW true 0 0
      norm_num [apW]
  refine ⟨rfl, hI, reserve_not_justified hI (Set.mem_univ _), ⟨Set.mem_univ _, fun l' _ => ?_⟩,
    mkF_badMinority⟩
  cases l'
  · exact Contract.not_superior_of_le fun s b => hI.no_worse s b
  · exact superior_irrefl _

noncomputable def aeBase : Bool → Fin 3 → B → ℝ
  | false, _, b => if b = 0 then 3 else if b = 1 then 4 else 0
  | true, _, b => if b = 0 then 4 else if b = 1 then 5 else 0

theorem ai_error_model :
    worldK.kind 1 = .ai ∧
      JointCost (mkP aeBase) 0 1 (false, 0) (true, 0) (fun _ => 10) (fun _ => 3) (fun _ => 1) ∧
      ¬ (mkP aeBase).Justified (false, 0) ∧ BadMinority (mkP aeBase) := by
  have hJ : JointCost (mkP aeBase) 0 1 (false, 0) (true, 0) (fun _ => 10) (fun _ => 3) (fun _ => 1) := by
    refine ⟨fun s => ?_, fun s => ?_, fun s b hb0 hb1 => ?_⟩
    · show pW aeBase (false, 0) s 0 + pW aeBase (false, 0) s 1 = 10 - 3
      norm_num [pW, aeBase]
    · show pW aeBase (true, 0) s 0 + pW aeBase (true, 0) s 1 = 10 - 1
      norm_num [pW, aeBase]
    · show pW aeBase (false, 0) s b ≤ pW aeBase (true, 0) s b
      obtain rfl : b = 2 := by fin_cases b <;> simp_all
      norm_num [pW, aeBase]
  exact ⟨rfl, hJ, Obligations.cheaper_bearer_not_justified hJ (by decide) (mkP_transfers aeBase)
    (Set.mem_univ _) (by norm_num) 0, Worlds.Kinds.mk_badMinority⟩

noncomputable def owW : Bool → Fin 3 → B → ℝ
  | false, _, _ => 0
  | true, _, b => if b = 0 then 1 else if b = 1 then 1 / 2 else 0

noncomputable abbrev cOW : Contract worldK := mkF Bool Set.univ owW fun _ _ _ => True

theorem ownership_model :
    OwnerLiability cOW 0 false true ∧ ¬ cOW.Justified false ∧ cOW.Justified true ∧ BadMinority cOW := by
  have hO : OwnerLiability cOW 0 false true := by
    refine ⟨fun s => ?_, fun s b _ => ?_, ⟨0, 0, ?_⟩⟩
    · show owW false s 0 ≤ owW true s 0
      norm_num [owW]
    · show owW false s b ≤ owW true s b
      fin_cases b <;> norm_num [owW]
    · show owW false 0 0 < owW true 0 0
      norm_num [owW]
  refine ⟨hO, hO.ban_not_justified (Set.mem_univ _), ⟨Set.mem_univ _, fun l' _ => ?_⟩, mkF_badMinority⟩
  cases l'
  · refine Contract.not_superior_of_le fun s b => ?_
    show owW false s b ≤ owW true s b
    fin_cases b <;> norm_num [owW]
  · exact superior_irrefl _

noncomputable def prW : Bool → Fin 3 → B → ℝ
  | false, _, _ => 0
  | true, s, b => if b = 0 then (if s = 1 then -4 else 1) else if b = 1 then 1 / 2 else 0

noncomputable abbrev cPR : Contract worldK := mkF Bool Set.univ prW fun _ _ _ => True

theorem pressure_needed : ¬ OwnerLiability cPR 0 false true ∧ cPR.Justified false ∧ BadMinority cPR := by
  refine ⟨fun h => ?_, ⟨Set.mem_univ _, fun l' _ => ?_⟩, mkF_badMinority⟩
  · have h1 := h.client 1
    revert h1
    show ¬ prW false 1 0 ≤ prW true 1 0
    norm_num [prW]
  · cases l'
    · exact superior_irrefl _
    · refine Contract.not_superior_of_lt chooser_id (Filter.Eventually.of_forall fun T => ?_)
      rw [mkF_value, mkF_value]
      norm_num [Fin.sum_univ_three, prW]

end Models

end Lex.Profession
