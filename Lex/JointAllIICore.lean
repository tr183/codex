import Lex.JointAllIISociety

open Finset Filter

namespace Lex.JointAllII

open JointSociety

noncomputable def instT : Institutions C₃ where
  lift x _ _ := mapT (fun l => {l with liberty := true}) x
  isLift := ⟨fun x _ _ => Or.inl (by simp), fun x _ _ _ _ _ => Or.inl (by simp)⟩
  exact x b y hx _ := by
    have hb : linS b = (0, false) := by by_contra h; exact hx (Or.inr h)
    exact { frees := Or.inl (by simp)
            free_else := fun c _ hc => iff_of_true (Or.inl (by simp))
              (Or.inr fun e => hc ⟨linS_zero_false e hb, Subsingleton.elim _ _⟩)
            holds_eq := fun _ _ => by simp, checks_eq := fun _ _ => by simp, needs_eq := fun _ => by simp
            assigned_eq := fun _ => by simp, inForce_eq := fun _ => by simp }
  feasible_of_exact _ _ _ hx _ _ _ _ := FeasT.mapT (keepsD_liberty true) hx
  competent _ _ := True
  holder o := (o.val, 0)
  holder_actor _ := rfl
  move x _ j := mapT (fun l => {l with level := j}) x
  move_assigned x _ j := by simp
  can _ _ := True
  seat _ := .earth
  Ann := LawT
  ann x := x
  owner := ownerS
  owner_member _ := Set.mem_singleton _

@[simp] theorem holderT_def (o : Fin 2) : instT.holder o = (o.val, 0) := rfl
@[simp] theorem badT_iff (s : Fin 3) (b : ℕ × Fin 3) : C₃.bad s b ↔ b.2 = 0 ∧ b.1 % 3 = s.val := Iff.rfl

theorem not_sameT_01 : ¬ instT.toControl.Same (instT.holder 0) (instT.holder 1) := fun h => by
  rcases h with h | h
  · simp [linS] at h
  · simp [instT, ownerS] at h

theorem not_sameT_10 : ¬ instT.toControl.Same (instT.holder 1) (instT.holder 0) := fun h => by
  rcases h with h | h
  · simp [linS] at h
  · simp [instT, ownerS] at h

theorem welfareT_right {x : LawT} (hr : (baseT x).right = false) (s : Fin 3) (c : ℕ × Fin 3) :
    C₃.welfare (mapT (fun l => {l with right := true}) x) s c = C₃.welfare x s c + if c = (0, 0) then 1 else 0 := by
  rw [welfare_mapT (keepsD_right true)]
  have h := welfare_right hr s c
  simp only at h ⊢
  rw [h]
  ring

theorem nonRivalT (r : Unit) : EqualRights.NonRival C₃ r := ⟨fun x hf b _ hn => by
  have hn' : ¬ ((baseT x).right = true ∨ linS b ≠ (0, false)) := hn
  have hr : (baseT x).right = false := by
    cases h : (baseT x).right
    · rfl
    · exact absurd (Or.inl h) hn'
  have hb : b = (0, 0) := (linS_eq_ind b 0).1 (by by_contra h; exact hn' (Or.inr h))
  subst hb
  refine ⟨mapT _ x, FeasT.mapT (keepsD_right true) hf, fun s c hc => ?_, fun s => ?_, 0, ?_⟩
  · rw [welfareT_right hr, if_neg hc, add_zero]
  · rw [welfareT_right hr, if_pos rfl]; linarith
  · rw [welfareT_right hr, if_pos rfl]; linarith⟩

theorem premiseAmongT (alike : ℕ × Fin 3 → ℕ × Fin 3 → Prop) : EqualRights.PremiseAmong C₃ alike :=
  ⟨fun r => Or.inl (nonRivalT r)⟩

theorem measuresMatterT : Proportionality.MeasuresMatter C₃ :=
  ⟨fun x m hm hidle => by
    have h := hidle 0 (0, 0)
    have hm' : (baseT x).measure = true := hm
    rw [show C₃.without x m = mapT (fun l => {l with measure := false}) x from rfl,
      welfare_mapT (keepsD_measure false)] at h
    have e := welfare_measure hm' 0 (0, 0)
    simp only at h e
    have h1 : (if True then (1 : ℝ) else 0) = 1 := if_pos trivial
    rw [e, h1] at h
    linarith⟩

theorem remedy_eq (l : LawS) (hl : l.check = false) (s : Fin 3) (b : ℕ × Fin 3) :
    C₁.welfare {l with check := true} s b - C₁.welfare l s b =
      (if s = 0 ∧ b = (1, 0) then 8 else 0) - (if b.1 = 1 then 1 else 0) := by
  have h := (remedyS l hl).welfare_eq' s b
  rw [prevented_eq l hl] at h
  have hc : (remedyS l hl).cost s b = if b.1 = 1 then 1 else 0 := rfl
  rw [hc] at h
  linarith

theorem stopsT_iff (s : Fin 3) :
    (C₃.bad s (instT.holder 0) ∧ ¬ C₃.bad s (instT.holder 1)) ↔ s = 0 := by
  fin_cases s <;> simp [linS]

noncomputable def remedyT (x : LawT) (hl : (baseT x).check = false) :
    Checks.Remedy C₃ instT.holder x (mapT (fun l => {l with check := true}) x) where
  acting := 0
  checking := 1
  distinct := by decide
  affected := {(1, 0), (1, 1), (1, 2)}
  harm b := if b = (1, 0) then 8 else 0
  cost _ b := if b.1 = 1 then 1 else 0
  harm_nonneg b := by split_ifs <;> norm_num
  cost_nonneg _ b := by split_ifs <;> norm_num
  harm_out b hb := by
    have : b ≠ (1, 0) := fun h => hb (by simp [h])
    simp [this]
  cost_out _ b hb := by
    have : b.1 ≠ 1 := fun h => hb (by
      obtain ⟨n, i⟩ := b
      simp only at h
      subst h
      fin_cases i <;> simp)
    simp [this]
  welfare_eq s b := by
    rw [welfare_mapT (keepsD_check true)]
    have h := remedy_eq (baseT x) hl s b
    simp only at h ⊢
    rw [h]
    have hs := stopsT_iff s
    by_cases h0 : s = 0
    · rw [if_pos (hs.2 h0)]
      subst h0
      by_cases hb : b = (1, 0)
      · subst hb; simp <;> ring
      · simp [hb] <;> ring
    · rw [if_neg (fun h => h0 (hs.1 h))]
      simp [h0] <;> ring

theorem preventedT_eq (x : LawT) (hl : (baseT x).check = false) (s : Fin 3) (b : ℕ × Fin 3) :
    (remedyT x hl).prevented s b = if s = 0 ∧ b = (1, 0) then 8 else 0 := by
  unfold Checks.Remedy.prevented
  fin_cases s <;> simp [remedyT, linS]

theorem worthT (x : LawT) (hl : (baseT x).check = false) : (remedyT x hl).Worth := by
  unfold Checks.Remedy.Worth Checks.Remedy.burden Checks.Remedy.gain
  simp only [preventedT_eq]
  simp [remedyT, chS, Fin.sum_univ_three]
  norm_num

theorem progressiveT (x : LawT) (hl : (baseT x).check = false) : (remedyT x hl).Progressive := by
  intro s b s' b' hp hc
  have hb' : b'.1 = 1 := by
    by_contra h
    have : (remedyT x hl).cost s' b' = 0 := by simp [remedyT, h]
    linarith
  have hsb : s = 0 ∧ b = (1, 0) := by
    rw [preventedT_eq] at hp
    by_contra h
    rw [if_neg h] at hp
    exact lt_irrefl _ hp
  have hP := progressive (baseT x) hl s b s' b' (by rw [prevented_eq]; rw [preventedT_eq] at hp; exact hp)
    (by show (0 : ℝ) < if b'.1 = 1 then 1 else 0; rw [if_pos hb']; norm_num)
  have nb : ¬ DB b := by rw [hsb.2]; simp [DB]
  have nb' : ¬ DB b' := fun h => by have := h.2.1; omega
  have e1 : C₃.welfare x s b = C₁.welfare (baseT x) s b := welfare_out nb x s
  have e2 : C₃.welfare x s' b' = C₁.welfare (baseT x) s' b' := welfare_out nb' x s'
  have e3 : C₃.welfare (mapT (fun l => {l with check := true}) x) s' b' =
      C₁.welfare {baseT x with check := true} s' b' := by
    rw [welfare_out nb']; simp
  have p1 : (remedyT x hl).prevented s b = (remedyS (baseT x) hl).prevented s b := by
    rw [preventedT_eq, prevented_eq]
  have p2 : (remedyT x hl).prevented s' b' = (remedyS (baseT x) hl).prevented s' b' := by
    rw [preventedT_eq, prevented_eq]
  rw [e1, e2, e3, p1, p2]
  exact hP

theorem checkPremiseT : Checks.CheckPremiseC C₃ instT.holder instT.toControl where
  holder_actor _ := rfl
  office x hf o hn := by
    fin_cases o
    · have hl : (baseT x).check = false := by
        cases h : (baseT x).check
        · rfl
        · exact absurd ⟨1, not_sameT_10, Or.inl ⟨rfl, rfl, h⟩⟩ hn
      exact ⟨mapT _ x, FeasT.mapT (keepsD_check true) hf, remedyT x hl, rfl, Or.inl ⟨rfl, rfl, by simp⟩,
        worthT x hl, progressiveT x hl⟩
    · exact absurd ⟨0, not_sameT_01, Or.inr ⟨rfl, rfl⟩⟩ hn
  act x hf a _ hn := by
    have hl : (baseT x).check = false := by
      cases h : (baseT x).check
      · rfl
      · exact absurd ⟨0, 1, not_sameT_01, by simp [h], by simp [h]⟩ hn
    exact ⟨mapT _ x, FeasT.mapT (keepsD_check true) hf, remedyT x hl, by simp [remedyT], by simp [remedyT],
      worthT x hl, progressiveT x hl⟩

theorem reassignT : Subsidiarity.Reassign C₃ instT.move instT.can where
  feasible _ hf _ j _ := FeasT.mapT (keepsD_level j) hf
  assigned x _ j := by simp [instT]
  self x _ _ _ := by rcases x with l | q <;> rfl
  twice x _ _ _ _ _ := by rcases x with l | q <;> rfl

theorem welfareT_level (x : LawT) (s : Fin 3) (c : ℕ × Fin 3) :
    C₃.welfare (mapT (fun l => {l with level := 0}) x) s c =
      C₃.welfare (mapT (fun l => {l with level := 1}) x) s c + if c = (0, 0) then 1 else 0 := by
  rw [welfare_mapT (keepsD_level 0), welfare_mapT (keepsD_level 1)]
  have h := welfare_level (baseT x) s c
  have e : ({baseT x with level := 1} : LawS) = {{baseT x with level := 1} with level := 1} := rfl
  simp only at h ⊢
  rw [h]
  ring

theorem level_paretoBetterT (x : LawT) (t : Unit) :
    C₃.ParetoBetter (instT.move x t 0) (instT.move x t 1) :=
  ⟨fun s c => by
    show C₃.welfare (mapT (fun l => {l with level := 1}) x) s c ≤ C₃.welfare (mapT (fun l => {l with level := 0}) x) s c
    rw [welfareT_level]; split_ifs <;> norm_num,
  0, (0, 0), by
    show C₃.welfare (mapT (fun l => {l with level := 1}) x) 0 (0, 0) <
      C₃.welfare (mapT (fun l => {l with level := 0}) x) 0 (0, 0)
    rw [welfareT_level, if_pos rfl]; linarith⟩

theorem capableT_all (j : Fin 2) (t : Unit) : Contract.Capable C₃ instT.move instT.can j t := by
  refine ⟨fun _ _ => trivial, trivial, fun x _ k hjk _ => ?_⟩
  obtain ⟨rfl, rfl⟩ := Joint.smaller_eq (show j < k from hjk)
  exact Contract.prefers_of_le (level_paretoBetterT x t).1

theorem devolutionT : Subsidiarity.DevolutionC C₃ instT.move instT.can :=
  ⟨fun x _ t j k hjk _ _ => by
    obtain ⟨rfl, rfl⟩ := Joint.smaller_eq (show j < k from hjk)
    exact (Contract.superior_of_paretoBetter (level_paretoBetterT x t)).2⟩

theorem unableT : Subsidiarity.UnableC C₃ instT.move instT.can :=
  ⟨fun _ _ t hn => absurd (capableT_all _ t) hn⟩

theorem sufferingT_star (s : Fin 3) (b : ℕ × Fin 3) : C₃.suffering (.inl lStar) s b = 0 := sufS_star s _

theorem not_sparesT (x : LawT) : ¬ Suffering.Spares C₃ x (.inl lStar) :=
  Joint.not_spares_of_no_suffering (C := C₃) sufferingT_star x

theorem triageAtT : Suffering.TriageAt C₃ (.inl lStar) :=
  Joint.triageAt_of_no_suffering (C := C₃) sufferingT_star

theorem le_libertyT (x : LawT) (s : Fin 3) (c : ℕ × Fin 3) :
    C₃.welfare x s c ≤ C₃.welfare (mapT (fun l => {l with liberty := true}) x) s c := by
  rw [welfare_mapT (keepsD_liberty true)]
  have h := le_liberty (baseT x) s c
  simp only at h ⊢
  linarith

theorem sovereignT : Freedom.Sovereign C₃ instT.competent instT.lift :=
  ⟨fun x b _ s _ _ _ _ => le_libertyT x s b⟩

theorem oneEarthGenT : Environment.OneEarthGen C₃ := oneEarthGen_of_chS C₃ (fun _ => rfl) ⟨0⟩

theorem presentEnvT : PresentEnv C₃ 2 := ⟨fun x _ => by rcases x with l | q <;> rfl⟩

theorem mattersEnoughT : Environment.MattersEnough C₃ 2 2 0 1 0 :=
  Joint.mattersEnough_of_amenity (fun _ _ e _ _ => show e ≤ 2 + (e - 2) by linarith) (fun _ _ => le_rfl)

theorem badMinorityT : BadMinority C₃ := ⟨badMinority.1⟩

theorem premisesV3T : Derived.PremisesV3 C₃ instT (.inl lStar) where
  equal_rights := premiseAmongT _
  measures_matter := measuresMatterT
  checks := checkPremiseT
  reassign := reassignT
  devolution := devolutionT
  unable := unableT
  triage := triageAtT
  sovereign := sovereignT
  one_earth := oneEarthGenT
  environment := ⟨2, 2, 0, 1, 0, presentEnvT, mattersEnoughT, .inl lStar, star_feasibleT, floor_starT⟩

def permitsT (x : LawT) : Prop := (baseT x).check = false

def killsT (x : LawT) : Prop := (baseT x).measure = false

def bansUseT (x : LawT) : Prop := (baseT x).animal = 2

noncomputable abbrev rulesT : List (Set LawT) :=
  C₃.TRulesV5 instT.toLiberties (fun _ _ _ => False) (fun _ _ _ => False) permitsT killsT

theorem star_freeT : ∀ b y, C₃.free (.inl lStar) b y := fun _ _ => Or.inl rfl

theorem star_meets_rulesT : ∀ R ∈ rulesT, (.inl lStar : LawT) ∈ R := by
  intro R hR
  simp only [rulesT, Contract.TRulesV5, List.mem_cons, List.not_mem_nil, or_false] at hR
  rcases hR with rfl | rfl | rfl
  · exact Contract.mem_paternalismRules_of_free instT.toLiberties star_freeT
  · show ¬ permitsT (.inl lStar)
    simp [permitsT, baseT, lStar]
  · show ¬ killsT (.inl lStar)
    simp [killsT, baseT, lStar]

theorem star_mem_orderLT : (.inl lStar : LawT) ∈ C₃.OrderL instT 2 rulesT := by
  have hP := Derived.justified_principlesV3 instT justified_star premisesV3T
  exact Contract.mem_stepFloor (Contract.justifiedRules_of_justified justified_star star_meets_rulesT)
    (Derived.justified_veiledV3 instT justified_star premisesV3T) (Contract.weighedFreedomStrict_of_free star_freeT)
    hP.checks_and_balances hP.equal_rights floor_starT

theorem orderL_meetsT {x : LawT} (hl : x ∈ C₃.OrderL instT 2 rulesT) : ∀ R ∈ rulesT, x ∈ R :=
  Contract.orderL_mem_rules hl ⟨.inl lStar, star_feasibleT, star_meets_rulesT⟩

theorem orderLT_binds {x : LawT} (hl : x ∈ C₃.OrderL instT 2 rulesT) :
    x ∈ C₃.PaternalismRules instT.toLiberties (fun _ _ _ => False) (fun _ _ _ => False) ∧ ¬ permitsT x ∧
      ¬ killsT x :=
  ⟨orderL_meetsT hl (C₃.PaternalismRules instT.toLiberties (fun _ _ _ => False) (fun _ _ _ => False))
      (by simp [rulesT, Contract.TRulesV5]),
    orderL_meetsT hl (Contract.TortureRule C₃ permitsT) (by simp [rulesT, Contract.TRulesV5]),
    orderL_meetsT hl (Contract.SacrificeRule C₃ killsT) (by simp [rulesT, Contract.TRulesV5])⟩

noncomputable def furtherT : Set LawT := C₃.TortureRule permitsT ∩ C₃.SacrificeRule killsT

theorem star_mem_furtherT : (.inl lStar : LawT) ∈
    C₃.PaternalismRules instT.toLiberties (fun _ _ _ => False) (fun _ _ _ => False) ∩ furtherT :=
  ⟨Contract.mem_paternalismRules_of_free instT.toLiberties star_freeT,
    by show ¬ permitsT (.inl lStar); simp [permitsT, baseT, lStar],
    by show ¬ killsT (.inl lStar); simp [killsT, baseT, lStar]⟩

theorem star_mem_orderRT :
    (.inl lStar : LawT) ∈ C₃.OrderR instT 2 (fun _ _ _ => False) (fun _ _ _ => False) furtherT := by
  have hP := Derived.justified_principlesV3 instT justified_star premisesV3T
  exact Contract.mem_stepFloor
    ⟨fun _ => Contract.justifiedWithin_of_justified justified_star star_mem_furtherT,
      fun h => absurd ⟨.inl lStar, star_mem_furtherT, star_feasibleT⟩ h⟩
    (Derived.justified_veiledV3 instT justified_star premisesV3T) (Contract.weighedFreedomStrict_of_free star_freeT)
    hP.checks_and_balances hP.equal_rights floor_starT

theorem orderR_meetsT {x : LawT}
    (hl : x ∈ C₃.OrderR instT 2 (fun _ _ _ => False) (fun _ _ _ => False) furtherT) : x ∈ furtherT :=
  Contract.orderR_no_derogation hl ⟨.inl lStar, star_mem_furtherT, star_feasibleT⟩

theorem paternalism_bitesT :
    (.inl lBad : LawT) ∉ C₃.PaternalismRules instT.toLiberties (fun _ _ _ => False) (fun _ _ _ => False) := by
  refine fun h => h.1 (0, 0) () (by simp [baseT, lBad, lStar, linS]) (by simp [instT, mapT, FeasT, lBad, lStar]) ?_
  have e : C₃.judged instT.competent (.inl lBad) (instT.lift (.inl lBad) (0, 0) ()) (0, 0) =
      C₃.welfare (.inl {lBad with liberty := true}) := by
    funext s c
    simp only [Contract.judged]
    split_ifs
    · exact max_eq_left (le_liberty lBad s c)
    · rfl
  rw [e]
  exact (Contract.superior_of_paretoBetter (C := C₁) ⟨le_liberty lBad, 0, (0, 0), by
    rw [welfare_liberty rfl, if_pos rfl]; linarith⟩).1

noncomputable def fundT : Fund C₃ where
  victims := {(1, 0)}
  payers := {(2, 0)}
  base x s b := C₃.welfare x s b - (if b = (1, 0) then harmS (baseT x).check s (1, false) else 0) +
    (if b = (2, 0) then harmS (baseT x).check s (1, false) else 0)
  fromFines _ _ := 0
  levy x s b := if b = (2, 0) then harmS (baseT x).check s (1, false) else 0
  payout x s b := if b = (1, 0) then harmS (baseT x).check s (1, false) else 0
  fromFines_nonneg _ _ := le_rfl
  levy_nonneg x s b := by
    split_ifs
    · exact harmS_nonneg _ _ _
    · exact le_rfl
  payout_nonneg x s b := by
    split_ifs
    · exact harmS_nonneg _ _ _
    · exact le_rfl
  levy_out x s b hb := by
    simp only [Finset.mem_singleton] at hb
    simp [hb]
  payout_out x s b hb := by
    simp only [Finset.mem_singleton] at hb
    simp [hb]
  balance x s := by simp
  welfare_eq _ _ _ := by ring

theorem fundT_victims : fundT.victims.Nonempty := ⟨(1, 0), Finset.mem_singleton_self _⟩

end Lex.JointAllII
