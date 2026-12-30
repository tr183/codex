import Lex.LimitExchanged

namespace Lex.FreedomOfTheBody

open Contract BodilyIntegrity LimitExchanged

inductive Risk
  | usual | tormentLikely | deathLikely | deathAlmostCertain | harmIsTheMeans
  deriving DecidableEq

def Risk.barred (soldier : Bool) : Risk → Bool
  | .usual => false
  | .tormentLikely | .deathLikely => !soldier
  | .deathAlmostCertain | .harmIsTheMeans => true

inductive What
  | takes (m : Material)
  | experiment (harmful : Bool)
  | sexOrImpregnation
  | kills | deletes | woundsGravely | torments
  | handsOver
  | forcesInto (soldier : Bool) (r : Risk)
  | hurts
  | confines
  deriving DecidableEq

inductive Cause
  | does | begins | setsGoing
  | weight | hunger | cost | knowledge | presence
  deriving DecidableEq

def Cause.counts : Cause → Bool
  | .does | .begins | .setsGoing => true
  | _ => false

inductive Why
  | forOthers | asPunishment | toMakeThemWork | toMakeOthersTalkOrObey
  | toMakeThemTalk (setIt : Bool)
  | test (harmless : Bool)
  | theirOwnCare
  | stopsTheirDanger (c : Cause) (milder : Bool)
  | beside (certain same : Bool)
  deriving DecidableEq

def Why.others : Why → Bool
  | .forOthers | .asPunishment | .toMakeThemWork | .toMakeOthersTalkOrObey | .toMakeThemTalk _ => true
  | .test harmless => !harmless
  | .theirOwnCare => false
  | .stopsTheirDanger c milder => !c.counts || milder
  | .beside certain same => certain && !same

def Why.excused : Why → Bool
  | .theirOwnCare => true
  | .stopsTheirDanger c milder => c.counts && !milder
  | _ => false

def Why.byPain : Why → Bool
  | .asPunishment | .toMakeThemWork | .toMakeOthersTalkOrObey => true
  | _ => false

structure Consent where
  own : Bool
  able : Bool
  free : Bool
  stands : Bool
  deriving DecidableEq

def Consent.counts (c : Consent) : Bool := c.own && c.able && c.free && c.stands

def no : Consent := ⟨false, false, false, false⟩

def yes : Consent := ⟨true, true, true, true⟩

structure Deed where
  what : What
  why : Why
  consent : Consent := no
  living : Bool := true
  deriving DecidableEq

def Deed.isUse (d : Deed) : Bool := d.living && !d.consent.counts && match d.what with
  | .takes _ | .kills | .deletes => d.why.others
  | .woundsGravely | .torments => d.why.others && d.why != .toMakeThemTalk true
  | .experiment harmful => harmful && d.why.others
  | .sexOrImpregnation => true
  | .handsOver => !d.why.excused
  | .forcesInto soldier r => r.barred soldier && !d.why.excused
  | .hurts => d.why.byPain
  | .confines => false

def Deed.leftOpen (d : Deed) : Bool := d.living && !d.consent.counts && match d.what, d.why with
  | .torments, .toMakeThemTalk setIt | .woundsGravely, .toMakeThemTalk setIt => setIt
  | .torments, .stopsTheirDanger c milder => c.counts && !milder
  | .hurts, .toMakeThemTalk _ => true
  | _, _ => false

inductive Verdict
  | use | leftOpen | notUse
  deriving DecidableEq

def Deed.verdict (d : Deed) : Verdict := if d.isUse then .use else if d.leftOpen then .leftOpen else .notUse

theorem open_or_use (d : Deed) : ¬ (d.isUse = true ∧ d.leftOpen = true) := by
  obtain ⟨w, y, c, a⟩ := d
  cases w <;> cases y <;> simp [Deed.isUse, Deed.leftOpen, Why.others, Why.byPain] <;> grind

theorem talk_left_open : (Deed.mk .torments (.toMakeThemTalk true) no true).verdict = .leftOpen ∧ (Deed.mk .torments (.stopsTheirDanger .setsGoing false) no true).verdict = .leftOpen ∧
    (Deed.mk .torments (.toMakeThemTalk false) no true).verdict = .use ∧ (Deed.mk .torments (.stopsTheirDanger .knowledge false) no true).verdict = .use := ⟨rfl, rfl, rfl, rfl⟩

theorem isUse_iff (d : Deed) : d.isUse = true ↔ d.living = true ∧ d.consent.counts = false ∧
    (((∃ m, d.what = .takes m) ∨ d.what = .experiment true ∨ d.what = .kills ∨ d.what = .deletes) ∧ d.why.others = true ∨
      (d.what = .woundsGravely ∨ d.what = .torments) ∧ d.why.others = true ∧ d.why ≠ .toMakeThemTalk true ∨ d.what = .sexOrImpregnation ∨
      (d.what = .handsOver ∨ ∃ s r, d.what = .forcesInto s r ∧ r.barred s = true) ∧ d.why.excused = false ∨
      d.what = .hurts ∧ d.why.byPain = true) := by
  obtain ⟨w, y, c, a⟩ := d
  cases w with
  | experiment h => cases h <;> cases a <;> simp [Deed.isUse]
  | _ => cases a <;> simp [Deed.isUse]

theorem consent_opens (d : Deed) (h : d.consent.counts = true) : d.isUse = false := by simp [Deed.isUse, h]

theorem kill_for_others : (Deed.mk .kills .forOthers no true).isUse = true := rfl

inductive Due
  | debt | generalTax | nothingOwed
  deriving DecidableEq

inductive Owning
  | hold (h : NoProperty.Hold)
  | earnings (standing : Bool) (due : Due)

def promised : NoProperty.Footing → Bool
  | .courtEnforced _ _ => true
  | _ => false

def Owning.owns : Owning → Bool
  | .hold h => NoProperty.isProperty h || (h.standing && h.exit != .free && promised h.footing)
  | .earnings standing due => standing && due == .nothingOwed

theorem promised_work (h : NoProperty.Hold) (hs : h.standing = true) (he : h.exit ≠ .free) (hf : h.footing = .courtEnforced true false) : NoProperty.isProperty h = false ∧ (Owning.hold h).owns = true := by
  constructor
  · simp [NoProperty.isProperty, hs, hf, NoProperty.Footing.stands]
  · simp [Owning.owns, hs, he, hf, promised]

theorem earnings_iff (due : Due) : (Owning.earnings true due).owns = true ↔ due ≠ .debt ∧ due ≠ .generalTax := by cases due <;> decide

inductive Case

  | kidneyByForce | marrowOfAChildByItsParentsLeave | bloodInAnEmergency | eggsFromAPrisoner | cellsTakenAndSold
  | kidneySoldOutOfHunger | kidneyOfAChildWhoSaysYes | donorWhoTookTheYesBack
  | diseaseGivenToPrisonersToLearn | prisonerKilledToTestAPoison | rape | impregnationByForce
  | oneCutUpForFive | manPushedOnTheRails | cabinBoyEaten | heaviestThrownOutOfTheBoat | patientKilledForTheCost | boatOfRefugeesShotAsAWeapon
  | innocentHandedToAMob | refugeeSentBackToLikelyKillers | extraditionToExecution
  | minefieldClearedByPrisoners | sentToACampWhereTormentIsLikely | soldierSentToAlmostCertainDeath
  | copyDeletedToSavePower | loserOfADeathLotWhoRefuses
  | deathPenalty | maiming | caningForTheft | canedUntilTheyWork | whippedByAnEmployer
  | tormentedForWhatTheyKnow | childHurtToMakeTheFatherTalk | wifeSlappedToMakeHimObey | forcedSterilization
  | shotThoughAHoldWouldDo | guardShotToFrightenOthers

  | prison | prisonForLife | quarantine | detentionBeforeTrial | extraditionForTrial
  | bloodTestOfADriver | swabOfABrother | heelPrickOfANewborn | vaccinationWithAFine
  | surgeryOnTheUnconscious | medicineForTheConfused | amputationToSaveThem
  | gunmanShot | gunRaisedAndShot | driverWhoFaintedShot | armLockInAnArrest
  | bystanderHitByAStrayShot | peopleInAHijackedPlane | roadsAndMines
  | battleInWhichManyDie | usualDangersOfAFirefighter
  | kidneyGiven | boxing | volunteerInAFire
  | organsOfTheDead | autopsy

  | whoeverSetTheBombTormentedToTalk | suspectSlappedToConfess
  deriving DecidableEq

def Case.deed : Case → Deed
  | .kidneyByForce => ⟨.takes (.organ .kidney false), .forOthers, no, true⟩
  | .marrowOfAChildByItsParentsLeave => ⟨.takes .stemCells, .forOthers, ⟨false, true, true, true⟩, true⟩
  | .bloodInAnEmergency => ⟨.takes .blood, .forOthers, no, true⟩
  | .eggsFromAPrisoner | .cellsTakenAndSold => ⟨.takes .sample, .forOthers, no, true⟩
  | .kidneySoldOutOfHunger => ⟨.takes (.organ .kidney false), .forOthers, ⟨true, true, false, true⟩, true⟩
  | .kidneyOfAChildWhoSaysYes => ⟨.takes (.organ .kidney false), .forOthers, ⟨true, false, true, true⟩, true⟩
  | .donorWhoTookTheYesBack => ⟨.takes (.organ .kidney false), .forOthers, ⟨true, true, true, false⟩, true⟩
  | .diseaseGivenToPrisonersToLearn => ⟨.experiment true, .forOthers, no, true⟩
  | .prisonerKilledToTestAPoison => ⟨.kills, .test false, no, true⟩
  | .rape | .impregnationByForce => ⟨.sexOrImpregnation, .forOthers, no, true⟩
  | .oneCutUpForFive | .manPushedOnTheRails | .cabinBoyEaten => ⟨.kills, .forOthers, no, true⟩
  | .heaviestThrownOutOfTheBoat => ⟨.kills, .stopsTheirDanger .weight false, no, true⟩
  | .patientKilledForTheCost => ⟨.kills, .stopsTheirDanger .cost false, no, true⟩
  | .boatOfRefugeesShotAsAWeapon => ⟨.kills, .stopsTheirDanger .presence false, no, true⟩
  | .innocentHandedToAMob => ⟨.handsOver, .forOthers, no, true⟩
  | .refugeeSentBackToLikelyKillers => ⟨.handsOver, .beside false false, no, true⟩
  | .extraditionToExecution => ⟨.handsOver, .asPunishment, no, true⟩
  | .minefieldClearedByPrisoners => ⟨.forcesInto false .deathLikely, .forOthers, no, true⟩
  | .sentToACampWhereTormentIsLikely => ⟨.forcesInto false .tormentLikely, .asPunishment, no, true⟩
  | .soldierSentToAlmostCertainDeath => ⟨.forcesInto true .deathAlmostCertain, .forOthers, no, true⟩
  | .copyDeletedToSavePower => ⟨.deletes, .forOthers, no, true⟩
  | .loserOfADeathLotWhoRefuses => ⟨.kills, .forOthers, ⟨true, true, true, false⟩, true⟩
  | .deathPenalty => ⟨.kills, .asPunishment, no, true⟩
  | .maiming => ⟨.woundsGravely, .asPunishment, no, true⟩
  | .caningForTheft | .whippedByAnEmployer => ⟨.hurts, .asPunishment, no, true⟩
  | .canedUntilTheyWork => ⟨.hurts, .toMakeThemWork, no, true⟩
  | .tormentedForWhatTheyKnow => ⟨.torments, .stopsTheirDanger .knowledge false, no, true⟩
  | .childHurtToMakeTheFatherTalk | .wifeSlappedToMakeHimObey => ⟨.hurts, .toMakeOthersTalkOrObey, no, true⟩
  | .forcedSterilization => ⟨.woundsGravely, .forOthers, no, true⟩
  | .shotThoughAHoldWouldDo => ⟨.kills, .stopsTheirDanger .does true, no, true⟩
  | .guardShotToFrightenOthers => ⟨.kills, .toMakeOthersTalkOrObey, no, true⟩
  | .prison | .prisonForLife => ⟨.confines, .asPunishment, no, true⟩
  | .quarantine => ⟨.confines, .stopsTheirDanger .presence false, no, true⟩
  | .detentionBeforeTrial => ⟨.confines, .stopsTheirDanger .does false, no, true⟩
  | .extraditionForTrial => ⟨.confines, .forOthers, no, true⟩
  | .bloodTestOfADriver => ⟨.takes .blood, .test true, no, true⟩
  | .swabOfABrother | .heelPrickOfANewborn => ⟨.takes .sample, .test true, no, true⟩
  | .vaccinationWithAFine => ⟨.hurts, .forOthers, no, true⟩
  | .surgeryOnTheUnconscious | .amputationToSaveThem => ⟨.woundsGravely, .theirOwnCare, no, true⟩
  | .medicineForTheConfused => ⟨.hurts, .theirOwnCare, no, true⟩
  | .gunmanShot => ⟨.kills, .stopsTheirDanger .does false, no, true⟩
  | .gunRaisedAndShot => ⟨.kills, .stopsTheirDanger .begins false, no, true⟩
  | .driverWhoFaintedShot => ⟨.kills, .stopsTheirDanger .setsGoing false, no, true⟩
  | .armLockInAnArrest => ⟨.hurts, .stopsTheirDanger .does false, no, true⟩
  | .bystanderHitByAStrayShot => ⟨.kills, .beside false true, no, true⟩
  | .peopleInAHijackedPlane => ⟨.kills, .beside true true, no, true⟩
  | .roadsAndMines => ⟨.kills, .beside false false, no, true⟩
  | .battleInWhichManyDie => ⟨.forcesInto true .deathLikely, .forOthers, no, true⟩
  | .usualDangersOfAFirefighter => ⟨.forcesInto false .usual, .forOthers, no, true⟩
  | .kidneyGiven => ⟨.takes (.organ .kidney false), .forOthers, yes, true⟩
  | .boxing => ⟨.woundsGravely, .forOthers, yes, true⟩
  | .volunteerInAFire => ⟨.forcesInto false .deathLikely, .forOthers, yes, true⟩
  | .organsOfTheDead => ⟨.takes (.organ .liver false), .forOthers, no, false⟩
  | .autopsy => ⟨.takes .sample, .test true, no, false⟩
  | .whoeverSetTheBombTormentedToTalk => ⟨.torments, .toMakeThemTalk true, no, true⟩
  | .suspectSlappedToConfess => ⟨.hurts, .toMakeThemTalk false, no, true⟩

def Case.expected (c : Case) : Verdict :=
  if c.ctorIdx ≤ Case.guardShotToFrightenOthers.ctorIdx then .use else if c.ctorIdx ≤ Case.autopsy.ctorIdx then .notUse else .leftOpen

theorem cases_ok (c : Case) : c.deed.verdict = c.expected := by cases c <;> rfl

theorem cases_count : Case.prison.ctorIdx = 37 ∧ Case.whoeverSetTheBombTormentedToTalk.ctorIdx = 63 ∧ Case.suspectSlappedToConfess.ctorIdx = 64 := ⟨rfl, rfl, rfl⟩

def ofTaking (k : TakingKind) : Deed where
  what := .takes k.material
  why := match k.use with
    | .transplant => .forOthers
    | .testing => .test (!inScope k.material)
    | .ownTreatment => .theirOwnCare
  living := k.alive
  consent := if k.consent then yes else no

theorem organ_is_use {k : TakingKind} (h : violates k = true) : (ofTaking k).isUse = true := by
  obtain ⟨h1, h2, -, h4⟩ := (violates_iff k).1 h
  simp [Deed.isUse, ofTaking, h1, h2, h4, Why.others, Consent.counts, no]

theorem blood_is_use : violates ⟨true, false, .blood, .transplant, .necessity⟩ = false ∧ (ofTaking ⟨true, false, .blood, .transplant, .necessity⟩).isUse = true := ⟨rfl, rfl⟩

variable {W : World} {C : Contract W}

def Human (W : World) (b : W.Being) : Prop := W.kind b = .human ∨ W.kind b = .merged

def bar (W : World) : Bar W (Deed ⊕ Owning) := fun b => Sum.elim (fun d => Human W b ∧ d.isUse = true) fun o => o.owns = true

def olderBar (W : World) : Bar W (Deed ⊕ Owning) := fun b =>
  Sum.elim (fun d => Human W b ∧ ∃ k, violates k = true ∧ ofTaking k = d) fun o => ∃ h, NoProperty.isProperty h = true ∧ .hold h = o

theorem older_within (b : W.Being) (a : Deed ⊕ Owning) (h : olderBar W b a) : bar W b a := by
  rcases a with d | o
  · obtain ⟨hb, k, hk, rfl⟩ := h
    exact ⟨hb, organ_is_use hk⟩
  · obtain ⟨p, hp, rfl⟩ := h
    show Owning.owns (.hold p) = true
    simp [Owning.owns, hp]

variable (δ : Acts C Deed) (σ : Acts C Owning)

abbrev limitBody : Contract W := under (both δ σ) (bar W)

theorem body_superior : (limitBody δ σ).Superior = C.Superior := rfl

variable {δ σ} {l : C.Law}

theorem never_used (h : (limitBody δ σ).Justified l) {b : W.Being} (hb : Human W b) {d : Deed} (hd : d ∈ δ.does l b) : d.isUse = false := by
  by_contra hu
  exact h.1.2 b (Sum.inl d) (Or.inl ⟨d, hd, rfl⟩) ⟨hb, by simpa using hu⟩

theorem never_owned (h : (limitBody δ σ).Justified l) {b : W.Being} {o : Owning} (ho : o ∈ σ.does l b) : o.owns = false := by
  by_contra hu
  exact h.1.2 b (Sum.inr o) (Or.inr ⟨o, ho, rfl⟩) (by simpa [bar] using hu)

theorem no_painful_punishment (h : (limitBody δ σ).Justified l) {b : W.Being} (hb : Human W b) (w : What) (hw : w = .kills ∨ w = .deletes ∨ w = .woundsGravely ∨ w = .torments ∨ w = .handsOver ∨ w = .hurts) :
    (Deed.mk w .asPunishment no true) ∉ δ.does l b := fun hd => by
  have := never_used h hb hd
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd this (by decide)

theorem kept_iff (hl : (under (both δ σ) (olderBar W)).Justified l) :
    (limitBody δ σ).Justified l ↔ ∀ b, (Human W b → ∀ d ∈ δ.does l b, d.isUse = false) ∧ ∀ o ∈ σ.does l b, o.owns = false := by
  refine (LimitExchanged.kept_iff (A := id) _ older_within hl).trans ⟨fun h b => ⟨fun hb d hd => ?_, fun o ho => ?_⟩, fun h b a ha hN => ?_⟩
  · by_contra hu
    exact h b (Sum.inl d) (Or.inl ⟨d, hd, rfl⟩) ⟨hb, by simpa using hu⟩
  · by_contra hu
    exact h b (Sum.inr o) (Or.inr ⟨o, ho, rfl⟩) (by simpa [bar] using hu)
  · rcases ha with ⟨d, hd, rfl⟩ | ⟨o, ho, rfl⟩
    · have := (h b).1 hN.1 d hd
      rw [hN.2] at this
      exact absurd this (by decide)
    · have h1 := (h b).2 o ho
      have h2 : o.owns = true := hN
      rw [h2] at h1
      exact absurd h1 (by decide)

theorem back_only_if (hl : (limitBody δ σ).Justified l) (hn : ¬ (under (both δ σ) (olderBar W)).Justified l) :
    ∃ k ∈ C.feasible, k ∈ Within (both δ σ) (olderBar W) ∧ k ∉ Within (both δ σ) (bar W) ∧ C.Superior k l :=
  LimitExchanged.back_only_if (A := id) _ hl (within_anti _ older_within hl.1.2) hn

end Lex.FreedomOfTheBody
