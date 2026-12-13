/-
Lex.JointAllIICore: the core's premises in the society with transfers.

The society of `Lex.JointAllIISociety` (`JointAllII.C₃`) has every law of `JointSociety.C₁` and, besides, each of them
with transfers to the individuals of generation 2 on. Every premise of the core that speaks of all eligible laws is
proved here again over the laws with transfers: P1 (the right is non-rival), P2 (the measure matters), P3 (an unchecked office is
remedied by a check worth its cost, with progressive cost), P4 (reassignment, devolution, inability), P5 (local
triage), P7 (sovereignty) and E4. Transfers change none of these provisions' effects: each provision touches only the
individual of generation 0 or generation 1, whom transfers do not reach (`JointAllII.welfare_mapT`). Then the order of
decision with the three ranked rules, a victims' fund and the further rules, as in `JointSociety`.
-/
import Lex.JointAllIISociety

open Finset Filter

namespace Lex.JointAllII

open JointSociety

/-! ## The institutions -/

/-- **The society's institutions, with transfers.** As `JointSociety.instS`; a law's provisions change and its
transfers stay. -/
noncomputable def instT : Institutions C₃ where
  lift x _ _ := mapT (fun l => {l with liberty := true}) x
  isLift := ⟨fun x _ _ => Or.inl (by simp), fun x _ _ _ _ _ => Or.inl (by simp)⟩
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

/-! ## P1, P2 -/

theorem welfareT_right {x : LawT} (hr : (baseT x).right = false) (s : Fin 3) (c : ℕ × Fin 3) :
    C₃.welfare (mapT (fun l => {l with right := true}) x) s c = C₃.welfare x s c + if c = (0, 0) then 1 else 0 := by
  rw [welfare_mapT (keepsD_right true)]
  have h := welfare_right hr s c
  simp only at h ⊢
  rw [h]
  ring

/-- **P1's premise: the right is non-rival and worth having**, under every eligible law with transfers too. -/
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

/-- **P2's premise M**: removing the measure always costs the individual of generation 0. -/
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

/-! ## P3: the check, for every law with transfers -/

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

/-- **The check under a law with transfers** (`Checks.Remedy`): as `JointSociety.remedyS`. -/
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

/-- **The check's cost is progressive** under every law with transfers: all it touches are of generation 1, whom
transfers do not reach. -/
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

/-- **P3's premise with common control**, over every eligible law with transfers. -/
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

/-! ## P4, P5, P7, E4 -/

/-- **P4's premise R.** -/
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

/-- **P4's premise H.** -/
theorem devolutionT : Subsidiarity.DevolutionC C₃ instT.move instT.can :=
  ⟨fun x _ t j k hjk _ _ => by
    obtain ⟨rfl, rfl⟩ := Joint.smaller_eq (show j < k from hjk)
    exact (Contract.superior_of_paretoBetter (level_paretoBetterT x t)).2⟩

/-- **P4's premise U.** -/
theorem unableT : Subsidiarity.UnableC C₃ instT.move instT.can :=
  ⟨fun _ _ t hn => absurd (capableT_all _ t) hn⟩

theorem sufferingT_star (s : Fin 3) (b : ℕ × Fin 3) : C₃.suffering (.inl lStar) s b = 0 := sufS_star s _

theorem not_sparesT (x : LawT) : ¬ Suffering.Spares C₃ x (.inl lStar) := by
  rintro ⟨-, s, b, h⟩
  rw [sufferingT_star] at h
  exact absurd h (not_lt.2 (C₃.suffering_nonneg x s b))

/-- **P5's premise, local to the justified law.** -/
theorem triageAtT : Suffering.TriageAt C₃ (.inl lStar) where
  goods_fixed l' h := absurd h (not_sparesT l')
  stateless s s' b := by rw [sufferingT_star, sufferingT_star]
  stateless_sparing l' h := absurd h (not_sparesT l')
  one_victim s b _ h := by rw [sufferingT_star] at h; exact absurd h (lt_irrefl 0)
  one_victim_sparing l' h := absurd h (not_sparesT l')
  victims_equal l' h := absurd h (not_sparesT l')
  suffering_first l' h := absurd h (not_sparesT l')

theorem le_libertyT (x : LawT) (s : Fin 3) (c : ℕ × Fin 3) :
    C₃.welfare x s c ≤ C₃.welfare (mapT (fun l => {l with liberty := true}) x) s c := by
  rw [welfare_mapT (keepsD_liberty true)]
  have h := le_liberty (baseT x) s c
  simp only at h ⊢
  linarith

/-- **P7's premise, sovereignty.** -/
theorem sovereignT : Freedom.Sovereign C₃ instT.competent instT.lift :=
  ⟨fun x b _ s _ _ _ _ => le_libertyT x s b⟩

/-- **E4's premise, one Earth read per generation.** -/
theorem oneEarthGenT : Environment.OneEarthGen C₃ where
  on_earth _ := rfl
  gen_surjective n := ⟨(n, 0), rfl⟩
  weight_eq n := by
    rw [atGenS n, atGenS 0]
    simp [chS]
  nonempty := ⟨0⟩

theorem presentEnvT : PresentEnv C₃ 2 := ⟨fun x _ => by rcases x with l | q <;> rfl⟩

/-- **E4's premise, the environment matters enough.** -/
theorem mattersEnoughT : Environment.MattersEnough C₃ 2 2 0 1 0 where
  tangents :=
    { a_nonneg := le_rfl
      good_le := fun _ x e _ _ => by
        show e ≤ 2 + 0 * (x - (3 - 2)) + 1 * (e - 2)
        linarith
      regen_le := fun e _ => by
        show (3 : ℝ) ≤ 3 + 0 * (e - 2)
        linarith }
  margin := by norm_num

/-- **Bad actors are a minority** (G3). -/
theorem badMinorityT : BadMinority C₃ := ⟨badMinority.1⟩

/-- **Every premise of the core bundle** (`Derived.PremisesV3`) in the society with transfers, at the justified law. -/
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

/-! ## The order of decision with the three rules, and the further rules -/

/-- A law **permits torture** when it leaves office 0 unchecked. -/
def permitsT (x : LawT) : Prop := (baseT x).check = false

/-- A law **lets an innocent be sacrificed** when the measure protecting the individual of generation 0 is off. -/
def killsT (x : LawT) : Prop := (baseT x).measure = false

/-- A law **bans the use of animals as such**. -/
def bansUseT (x : LawT) : Prop := (baseT x).animal = 2

noncomputable abbrev rulesT : List (Set LawT) :=
  C₃.TRules instT.toLiberties (fun _ _ _ => False) (fun _ _ _ => False) permitsT killsT

theorem star_freeT : ∀ b y, C₃.free (.inl lStar) b y := fun _ _ => Or.inl rfl

theorem star_meets_rulesT : ∀ R ∈ rulesT, (.inl lStar : LawT) ∈ R := by
  intro R hR
  simp only [rulesT, Contract.TRules, List.mem_cons, List.not_mem_nil, or_false] at hR
  rcases hR with rfl | rfl | rfl
  · exact Contract.mem_paternalismRules_of_free instT.toLiberties star_freeT
  · show ¬ permitsT (.inl lStar)
    simp [permitsT, baseT, lStar]
  · show ¬ killsT (.inl lStar)
    simp [killsT, baseT, lStar]

/-- **The order of decision with the three rules admits the justified law.** -/
theorem star_mem_orderLT : (.inl lStar : LawT) ∈ C₃.OrderL instT 2 rulesT := by
  have hP := Derived.justified_principlesV3 instT justified_star premisesV3T
  exact Contract.mem_stepFloor (Contract.justifiedRules_of_justified justified_star star_meets_rulesT)
    hP.protection_from_suffering (Contract.weighedFreedomStrict_of_free star_freeT)
    hP.checks_and_balances hP.equal_rights floor_starT

theorem orderL_meetsT {x : LawT} (hl : x ∈ C₃.OrderL instT 2 rulesT) : ∀ R ∈ rulesT, x ∈ R :=
  Contract.orderL_mem_rules hl ⟨.inl lStar, star_feasibleT, star_meets_rulesT⟩

/-- **The three rules bind.** -/
theorem orderLT_binds {x : LawT} (hl : x ∈ C₃.OrderL instT 2 rulesT) :
    x ∈ C₃.PaternalismRules instT.toLiberties (fun _ _ _ => False) (fun _ _ _ => False) ∧ ¬ permitsT x ∧
      ¬ killsT x :=
  ⟨orderL_meetsT hl (C₃.PaternalismRules instT.toLiberties (fun _ _ _ => False) (fun _ _ _ => False))
      (by simp [rulesT, Contract.TRules]),
    orderL_meetsT hl (Contract.TortureRule C₃ permitsT) (by simp [rulesT, Contract.TRules]),
    orderL_meetsT hl (Contract.SacrificeRule C₃ killsT) (by simp [rulesT, Contract.TRules])⟩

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
    hP.protection_from_suffering (Contract.weighedFreedomStrict_of_free star_freeT)
    hP.checks_and_balances hP.equal_rights floor_starT

theorem orderR_meetsT {x : LawT}
    (hl : x ∈ C₃.OrderR instT 2 (fun _ _ _ => False) (fun _ _ _ => False) furtherT) : x ∈ furtherT :=
  Contract.orderR_no_derogation hl ⟨.inl lStar, star_mem_furtherT, star_feasibleT⟩

/-- The paternalism rules bite. -/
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

/-! ## A victims' fund -/

/-- **The victims' fund**, as `JointSociety.fundS`, over the laws with transfers. -/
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
