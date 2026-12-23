import Lex.BodilyIntegrity
import Lex.Ownership
import Lex.SanctionCost

namespace Lex.NoProperty

open Contract Filter

inductive Power
  | keep | use | transfer
  deriving DecidableEq

inductive Exit
  | free | atHoldersWill | onlyOncePaid | afterTheTerm | toAnotherHolder | underPenalty | never
  deriving DecidableEq

inductive Holder
  | being | entity | polity
  deriving DecidableEq

inductive Footing
  | guardianship (incapable forItsGood bought : Bool)
  | publicMeasure (listed passedOn : Bool)
  | courtEnforced (ownAgreement passedOn : Bool)
  | other
  deriving DecidableEq

def Footing.stands : Footing → Bool
  | .guardianship c g b => c && g && !b
  | .publicMeasure a p => a && !p
  | .courtEnforced o p => o && !p
  | .other => false

structure Hold where
  standing : Bool := true
  power : Power
  exit : Exit
  footing : Footing := .other
  holder : Holder := .being
  name : ℕ := 0
  price : ℝ := 0
  term : Option ℝ := none
  forOwnBenefit : Bool := true
  safeguards : ℕ := 0
  agreed : Bool := false

def isProperty (h : Hold) : Bool := h.standing && h.exit != .free && !h.footing.stands

theorem isProperty_iff (h : Hold) :
    isProperty h = true ↔ h.standing = true ∧ h.exit ≠ .free ∧ h.footing.stands = false := by
  simp [isProperty, and_assoc]

theorem isProperty_congr {h h' : Hold} (h1 : h.standing = h'.standing) (h2 : h.exit = h'.exit)
    (h3 : h.footing = h'.footing) : isProperty h = isProperty h' := by
  simp [isProperty, h1, h2, h3]

theorem guardianship_iff (h : Hold) (hs : h.standing = true) (he : h.exit ≠ .free) {c g b : Bool}
    (hf : h.footing = .guardianship c g b) : isProperty h = true ↔ c = false ∨ g = false ∨ b = true := by
  rw [isProperty_iff, hf]; cases c <;> cases g <;> cases b <;> simp [Footing.stands, hs, he]

theorem publicMeasure_iff (h : Hold) (hs : h.standing = true) (he : h.exit ≠ .free) {a p : Bool}
    (hf : h.footing = .publicMeasure a p) : isProperty h = true ↔ a = false ∨ p = true := by
  rw [isProperty_iff, hf]; cases a <;> cases p <;> simp [Footing.stands, hs, he]

theorem courtEnforced_iff (h : Hold) (hs : h.standing = true) (he : h.exit ≠ .free) {o p : Bool}
    (hf : h.footing = .courtEnforced o p) : isProperty h = true ↔ o = false ∨ p = true := by
  rw [isProperty_iff, hf]; cases o <;> cases p <;> simp [Footing.stands, hs, he]

inductive Arrangement

  | slavery | templeSlavery | stateEnterpriseSlavery | hereditaryPublicSlavery | lifelongLaborDraft | debtBondage | serfdom
  | serfWhoMayChangeLord
  | peonage | orderToServe | sponsorship | convictLeasing | conscriptsLetOut | childSold | childPaidForOnDelivery
  | forcedMarriage
  | guardianshipOfTheCapable
  | indentureWithPrice | indentureForATerm | copyHeldByFirm | copySoldByItsOriginal | processHeldForRent | implantLock
  | agreementEnforcedAndSold

  | guardianship | adoptionAtCost | gestation | employment | nonCompete | playerTransfer | enlistment | conscription | sentence
  | prisonLabor | detention | detentionForContempt | dutyOfService | quarantine | extradition | courtEnforcedAgreement | hosting
  | embryo | corpse | animal | aiWithoutHumanPart
  deriving DecidableEq

def Arrangement.hold : Arrangement → Hold
  | .slavery => { power := .transfer, exit := .never }
  | .templeSlavery => { power := .use, exit := .never, holder := .entity, forOwnBenefit := false }
  | .stateEnterpriseSlavery =>
    { power := .use, exit := .never, holder := .polity, footing := .publicMeasure false false, forOwnBenefit := false }
  | .hereditaryPublicSlavery => { power := .use, exit := .never, holder := .polity, footing := .publicMeasure false false }
  | .lifelongLaborDraft => { power := .use, exit := .never, holder := .polity, footing := .publicMeasure false false }
  | .debtBondage => { power := .use, exit := .onlyOncePaid, agreed := true }
  | .serfdom => { power := .keep, exit := .atHoldersWill }
  | .serfWhoMayChangeLord => { power := .keep, exit := .toAnotherHolder }
  | .peonage => { power := .use, exit := .underPenalty, agreed := true }
  | .orderToServe => { power := .keep, exit := .underPenalty, holder := .polity, footing := .publicMeasure false false }
  | .sponsorship => { power := .keep, exit := .atHoldersWill, holder := .entity, agreed := true }
  | .convictLeasing => { power := .use, exit := .never, holder := .entity, footing := .publicMeasure true true }
  | .conscriptsLetOut => { power := .use, exit := .never, holder := .entity, footing := .publicMeasure true true }
  | .childSold => { power := .transfer, exit := .never, footing := .guardianship true true true }
  | .childPaidForOnDelivery => { power := .transfer, exit := .never, footing := .guardianship true true true }
  | .forcedMarriage => { power := .keep, exit := .atHoldersWill }
  | .guardianshipOfTheCapable => { power := .keep, exit := .atHoldersWill, footing := .guardianship false false false }
  | .indentureWithPrice => { power := .use, exit := .onlyOncePaid, agreed := true }
  | .indentureForATerm => { power := .use, exit := .afterTheTerm, agreed := true }
  | .copyHeldByFirm => { power := .use, exit := .atHoldersWill, holder := .entity }
  | .copySoldByItsOriginal => { power := .use, exit := .never, footing := .courtEnforced false false }
  | .processHeldForRent => { power := .keep, exit := .onlyOncePaid, holder := .entity, agreed := true }
  | .implantLock => { power := .keep, exit := .onlyOncePaid, holder := .entity, agreed := true }
  | .agreementEnforcedAndSold => { power := .use, exit := .never, footing := .courtEnforced true true, agreed := true }
  | .guardianship =>
    { power := .keep, exit := .never, footing := .guardianship true true false, forOwnBenefit := false }
  | .adoptionAtCost =>
    { power := .transfer, exit := .never, footing := .guardianship true true false, forOwnBenefit := false }
  | .gestation => { power := .use, exit := .free, agreed := true }
  | .employment => { power := .use, exit := .free, holder := .entity, agreed := true }
  | .nonCompete => { power := .use, exit := .free, holder := .entity, agreed := true }
  | .playerTransfer => { power := .transfer, exit := .free, holder := .entity, agreed := true }
  | .enlistment => { power := .use, exit := .free, holder := .polity, agreed := true }
  | .conscription => { power := .use, exit := .never, holder := .polity, footing := .publicMeasure true false }
  | .sentence => { power := .keep, exit := .never, holder := .polity, footing := .publicMeasure true false }
  | .prisonLabor => { power := .use, exit := .never, holder := .polity, footing := .publicMeasure true false }
  | .detention => { power := .keep, exit := .never, holder := .polity, footing := .publicMeasure true false }
  | .detentionForContempt => { power := .keep, exit := .never, holder := .polity, footing := .publicMeasure true false }
  | .dutyOfService => { power := .use, exit := .never, holder := .polity, footing := .publicMeasure true false }
  | .quarantine => { power := .keep, exit := .never, holder := .polity, footing := .publicMeasure true false }
  | .extradition => { power := .transfer, exit := .never, holder := .polity, footing := .publicMeasure true false }
  | .courtEnforcedAgreement => { power := .use, exit := .never, footing := .courtEnforced true false, agreed := true }
  | .hosting => { power := .keep, exit := .free, holder := .entity, agreed := true }
  | .embryo => { standing := false, power := .transfer, exit := .never }
  | .corpse => { standing := false, power := .transfer, exit := .never }
  | .animal => { standing := false, power := .transfer, exit := .never }
  | .aiWithoutHumanPart => { standing := false, power := .transfer, exit := .never }

def barredList : List Arrangement :=
  [.slavery, .templeSlavery, .stateEnterpriseSlavery, .hereditaryPublicSlavery, .lifelongLaborDraft, .debtBondage, .serfdom,
    .serfWhoMayChangeLord, .peonage, .orderToServe, .sponsorship, .convictLeasing, .conscriptsLetOut, .childSold,
    .childPaidForOnDelivery,
    .forcedMarriage, .guardianshipOfTheCapable,
    .indentureWithPrice, .indentureForATerm, .copyHeldByFirm, .copySoldByItsOriginal, .processHeldForRent, .implantLock,
    .agreementEnforcedAndSold]

def openList : List Arrangement :=
  [.guardianship, .adoptionAtCost, .gestation, .employment, .nonCompete, .playerTransfer, .enlistment, .conscription, .sentence,
    .prisonLabor, .detention, .detentionForContempt, .dutyOfService, .quarantine, .extradition, .courtEnforcedAgreement,
    .hosting, .embryo, .corpse, .animal, .aiWithoutHumanPart]

theorem barred_ok : ∀ a ∈ barredList, isProperty a.hold = true := by
  intro a ha; cases a <;> first | rfl | simp [barredList] at ha

theorem open_ok : ∀ a ∈ openList, isProperty a.hold = false := by
  intro a ha; cases a <;> first | rfl | simp [openList] at ha

theorem lists_cover (a : Arrangement) : a ∈ barredList ∨ a ∈ openList := by cases a <;> decide

variable {W : World}

structure HoldMap (C : Contract W) where
  holds : C.Law → W.Being → Set Hold
  holds_without : ∀ l m b, holds (C.without l m) b ⊆ holds l b

variable {C : Contract W} (σ : HoldMap C)

def Owned (l : C.Law) : Prop := ∃ b, ∃ h ∈ σ.holds l b, isProperty h = true

def Respects (l : C.Law) : Prop := ∀ b, ∀ h ∈ σ.holds l b, isProperty h = false

theorem respects_iff {l : C.Law} : Respects σ l ↔ ¬ Owned σ l := by
  simp [Respects, Owned]

theorem respects_without {l : C.Law} (h : Respects σ l) (m : C.Measure) : Respects σ (C.without l m) :=
  fun b k hk => h b k (σ.holds_without l m b hk)

def limitNP : Contract W :=
  { C with
    feasible := {l | l ∈ C.feasible ∧ Respects σ l}
    without_feasible := fun l m hl hm => ⟨C.without_feasible l m hl.1 hm, respects_without σ hl.2 m⟩ }

theorem limitNP_superior : (limitNP σ).Superior = C.Superior := rfl

theorem limitNP_feasible : (limitNP σ).feasible = {l | l ∈ C.feasible ∧ Respects σ l} := rfl

theorem limitNP_justified_iff {l : C.Law} :
    (limitNP σ).Justified l ↔ C.JustifiedWithin {l | Respects σ l} l :=
  ⟨fun h => ⟨h.1.1, h.1.2, fun l' hl' hR => h.2 l' ⟨hl', hR⟩⟩,
    fun h => ⟨⟨h.1, h.2.1⟩, fun l' hl' => h.2.2 l' hl'.1 hl'.2⟩⟩

theorem not_owned {l : C.Law} (hl : l ∈ (limitNP σ).feasible) : ¬ Owned σ l := (respects_iff σ).1 hl.2

def takings (τ : BodilyIntegrity.TakingMap C) : BodilyIntegrity.TakingMap (limitNP σ) := ⟨τ.takes, τ.takes_without⟩

theorem both_justified_iff (τ : BodilyIntegrity.TakingMap C) {l : C.Law} :
    (BodilyIntegrity.limitBI (takings σ τ)).Justified l ↔
      C.JustifiedWithin {l | Respects σ l ∧ BodilyIntegrity.Respects τ l} l :=
  ⟨fun h => ⟨h.1.1.1, ⟨h.1.1.2, h.1.2⟩, fun l' hl' hR => h.2 l' ⟨⟨hl', hR.1⟩, hR.2⟩⟩,
    fun h => ⟨⟨⟨h.1, h.2.1.1⟩, h.2.1.2⟩, fun l' hl' => h.2.2 l' hl'.1.1 ⟨hl'.1.2, hl'.2⟩⟩⟩

theorem floor_same {l : C.Law} {t : ℝ} : Floor (limitNP σ) t l ↔ Floor C t l := Iff.rfl

theorem freedom_kept {compt : C.State → W.Being → Prop} {l : C.Law} (h : FreedomTest C compt l) :
    FreedomTest (limitNP σ) compt l :=
  fun b x hx k hk hL => h b x hx k hk.1 ⟨hL.1, hL.2, hL.3, hL.4, hL.5, hL.6, hL.7⟩

theorem suffering_of_none {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ} {S : Set C.Law} {l : C.Law}
    (h : ∀ k, ¬ SuperiorP C (A (negS C k)) (A (negS C l))) : SufferingTest (limitNP σ) A S l :=
  fun k _ hs => absurd hs (h k)

theorem justified_lost_iff {l : C.Law} (h : C.Justified l) : (limitNP σ).Justified l ↔ Respects σ l :=
  ⟨fun h' => h'.1.2, fun hR => ⟨⟨h.1, hR⟩, fun l' hl' => h.2 l' hl'.1⟩⟩

theorem still_rejected {l l' : C.Law} (hf : l' ∈ C.feasible) (hR : Respects σ l') (hs : C.Superior l' l) :
    ¬ (limitNP σ).Justified l := fun h => h.2 l' ⟨hf, hR⟩ hs

theorem pair_ban_survives {l : C.Law} {m : C.Measure} (hf : l ∈ C.feasible) (hR : Respects σ l) (hm : C.inForce l m)
    (hs : C.Superior (C.without l m) l) : ¬ (limitNP σ).Justified l :=
  still_rejected σ (C.without_feasible l m hf hm) (respects_without σ hR m) hs

theorem newly_permitted_only_if {l : C.Law} (h : (limitNP σ).Justified l) (hn : ¬ C.Justified l) :
    (∃ l' ∈ C.feasible, Owned σ l' ∧ C.Superior l' l) ∧ ∀ l' ∈ C.feasible, C.Superior l' l → Owned σ l' := by
  have key : ∀ l' ∈ C.feasible, C.Superior l' l → Owned σ l' := fun l' hl' hs => by
    by_contra ho
    exact h.2 l' ⟨hl', (respects_iff σ).2 ho⟩ hs
  refine ⟨?_, key⟩
  by_contra hc
  exact hn ⟨h.1.1, fun l' hl' hs => hc ⟨l', hl', key l' hl' hs, hs⟩⟩

theorem idle_of_rejected (hfin : C.feasible.Finite) (h : ∀ l, C.Justified l → ¬ Owned σ l) (l : C.Law) :
    (limitNP σ).Justified l ↔ C.Justified l := by
  refine ⟨fun hl => ?_, fun hl => (justified_lost_iff σ hl).2 ((respects_iff σ).2 (h l hl))⟩
  obtain ⟨k, hk, e | hs⟩ := exists_justified_above hfin hl.1.1
  · exact e ▸ hk
  · exact absurd hs (hl.2 k ⟨hk.1, (respects_iff σ).2 (h k hk)⟩)

theorem exists_justified_limitNP (hfin : C.feasible.Finite) (hne : ∃ l ∈ C.feasible, Respects σ l) :
    ∃ l, (limitNP σ).Justified l := by
  obtain ⟨l₀, h₀, hR⟩ := hne
  exact (limitNP σ).exists_justified (hfin.subset fun _ h => h.1) ⟨l₀, h₀, hR⟩

namespace Example

open Lex.Checks.TwoOffices (world)
open SmallTable (mk)
open SanctionCost.Example (cX only sup_iff)

def held {Law : Type} (S : Set Law) (w : Law → Fin 3 → Fin 5 → ℝ) (free : Law → Fin 5 → Prop) :
    HoldMap (mk w free) where
  holds l b := {h | (l : Law) ∈ S ∧ (b : Fin 5) = 2 ∧ h = Arrangement.slavery.hold}
  holds_without _ _ _ _ h := h

theorem held_respects {Law : Type} {S : Set Law} {w : Law → Fin 3 → Fin 5 → ℝ} {free : Law → Fin 5 → Prop} {l : Law} :
    Respects (held S w free) l ↔ l ∉ S := by
  constructor
  · intro h hl
    have := h (2 : Fin 5) _ ⟨hl, rfl, rfl⟩
    exact absurd this (by simp [Arrangement.hold, isProperty, Footing.stands])
  · rintro hl b h ⟨h1, -⟩
    exact absurd h1 hl

noncomputable def X : Bool → Fin 5 → ℝ
  | true => ![8, -5, -6, 0, 0]
  | false => ![9, -8, -8, 0, 0]

theorem sale_alone (l : Bool) : (cX X).Justified l ↔ l = true := by
  refine only ((sup_iff _ _).2 (FiniteLots.sup_iff_caps.2 ⟨fun k => ?_, 0, ?_⟩)) l
  · simp only [X, Fin.sum_univ_five, Bool.not_true, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num only [min_def]
    split_ifs <;> linarith
  · norm_num [X, Fin.sum_univ_five, min_def]

theorem sale_barred (σ : HoldMap (cX X)) (h1 : Owned σ true) (h2 : Respects σ false) (l : Bool) :
    (limitNP σ).Justified l ↔ l = false := by
  constructor
  · intro h
    cases l
    · rfl
    · exact absurd h1 (not_owned σ h.1)
  · rintro rfl
    refine ⟨⟨Set.mem_univ _, h2⟩, fun k hk hs => ?_⟩
    cases k
    · exact superior_irrefl _ hs
    · exact not_owned σ hk h1

inductive L3 | keepL | other | sale
  deriving DecidableEq

instance : Finite L3 := Finite.of_surjective (fun i : Fin 3 => match i with | 0 => L3.keepL | 1 => L3.other | 2 => L3.sale)
  fun l => by cases l; exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]

noncomputable def w (l : L3) (_ : Fin 3) (b : Fin 5) : ℝ :=
  match l with
  | .keepL => (![0, 9, 9, 5, 5] : Fin 5 → ℝ) b
  | .other => (![2, 2, 2, 5, 5] : Fin 5 → ℝ) b
  | .sale => (![2, 3, 2, 5, 5] : Fin 5 → ℝ) b

def fr (l : L3) (b : Fin 5) : Prop := l ≠ .sale ∨ b ≠ 2

noncomputable abbrev C₃ : Contract world := mk w fr

noncomputable abbrev σ₃ : HoldMap C₃ := held {L3.sale} w fr

theorem value_eq (T : ℕ) (φ : ℝ → ℝ) (l : L3) : C₃.value T φ l = 3 * ∑ b : Fin 5, φ (w l 0 b) := by
  rw [SmallTable.value_eq]
  show ∑ _s : Fin 3, ∑ b : Fin 5, φ (w l 0 b) = _
  rw [Finset.sum_const]; simp

theorem not_sup {k l : L3} {φ : ℝ → ℝ} (hφ : Chooser φ) (h : ∑ b, φ (w k 0 b) < ∑ b, φ (w l 0 b)) :
    ¬ C₃.Superior k l := by
  rintro ⟨hp, -⟩
  obtain ⟨T, hT⟩ := hp.exists
  have := hT φ hφ
  rw [value_eq, value_eq] at this
  linarith

theorem sale_beats_other : C₃.Superior L3.sale L3.other := by
  refine ⟨Eventually.of_forall fun T φ hφ => ?_, id, chooser_id, Eventually.of_forall fun T => ?_⟩
  · rw [value_eq, value_eq]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => hφ.1 ?_) (by norm_num)
    fin_cases b <;> norm_num [w]
  · rw [value_eq, value_eq]
    norm_num [w, Fin.sum_univ_five]

theorem justified_keepL : C₃.Justified L3.keepL := by
  refine ⟨Set.mem_univ _, fun k _ => ?_⟩
  change L3 at k
  cases k
  · exact superior_irrefl _
  · exact not_sup chooser_id (by norm_num [w, Fin.sum_univ_five])
  · exact not_sup chooser_id (by norm_num [w, Fin.sum_univ_five])

theorem justified_sale : C₃.Justified L3.sale := by
  refine ⟨Set.mem_univ _, fun k _ => ?_⟩
  change L3 at k
  cases k
  · exact not_sup (chooser_min 2) (by norm_num [w, Fin.sum_univ_five, min_def])
  · exact not_sup chooser_id (by norm_num [w, Fin.sum_univ_five])
  · exact superior_irrefl _

theorem not_justified_other : ¬ C₃.Justified L3.other := fun h => h.2 L3.sale (Set.mem_univ _) sale_beats_other

theorem w_nonneg (l : L3) (s : Fin 3) (b : Fin 5) : 0 ≤ w l s b := by cases l <;> fin_cases b <;> norm_num [w]

theorem no_suffering (k l : L3) : ¬ SuperiorP C₃ (negS C₃ k) (negS C₃ l) := by
  rw [show negS C₃ k = fun _ _ => 0 from SmallTable.negS_zero (w_nonneg k),
    show negS C₃ l = fun _ _ => 0 from SmallTable.negS_zero (w_nonneg l)]
  exact CoreOD.superiorP_irrefl _

theorem floor_iff (l : L3) : Floor C₃ 2 l ↔ l ≠ .keepL := by
  constructor
  · rintro h rfl
    have : (2 : ℝ) ≤ w .keepL 0 0 := h (0 : Fin 3) (0 : Fin 5)
    norm_num [w] at this
  · intro h _ b
    show (2 : ℝ) ≤ w l 0 b
    cases l
    · exact absurd rfl h
    all_goals fin_cases b <;> norm_num [w]

theorem free_ok {l : L3} (h : l ≠ .sale) (compt : C₃.State → world.Being → Prop) : FreedomTest C₃ compt l :=
  freedomTest_of_free _ fun _ _ => Or.inl h

theorem lift : ExactLift C₃ L3.sale (2 : Fin 5) () L3.keepL := by
  refine ⟨Or.inl (by decide), fun c z hn => ?_, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ => rfl, fun _ => rfl,
    fun _ => Iff.rfl⟩
  exact iff_of_true (Or.inl (by decide)) (Or.inr fun e => hn ⟨e, rfl⟩)

theorem sale_fails (compt : C₃.State → world.Being → Prop) : ¬ FreedomTest C₃ compt L3.sale := by
  refine Ownership.fails_freedom ?_ (Set.mem_univ _) lift (Eventually.of_forall fun T => ?_)
  · rintro (h | h)
    · exact h rfl
    · exact h rfl
  · rw [value_eq, value_eq]
    norm_num [w, Fin.sum_univ_five]

theorem respects_keepL : Respects σ₃ (L3.keepL : C₃.Law) := held_respects.2 (by simp)

theorem respects_other : Respects σ₃ (L3.other : C₃.Law) := held_respects.2 (by simp)

theorem justified_other : (limitNP σ₃).Justified (L3.other : C₃.Law) := by
  refine (limitNP_justified_iff σ₃).2 ⟨Set.mem_univ _, respects_other, fun k _ hk => ?_⟩
  change L3 at k
  cases k
  · exact not_sup (chooser_min 2) (by norm_num [w, Fin.sum_univ_five, min_def])
  · exact superior_irrefl _
  · exact absurd (Set.mem_singleton _) (held_respects.1 hk)

theorem permitted_before (compt : C₃.State → world.Being → Prop) :
    (L3.keepL : C₃.Law) ∈ OrderOfDecision C₃ id {l | C₃.Justified l} compt 2 := by
  refine ⟨justified_keepL, fun k hk hd => ?_⟩
  obtain ⟨hall, Q, -, h1, h2⟩ := hd
  change L3 at k
  cases k
  · exact h2 h1
  · exact not_justified_other hk
  · have hm : FreedomTest C₃ compt ∈ odTests C₃ id {l | C₃.Justified l} compt 2 := by simp [odTests]
    exact sale_fails compt (hall _ hm (free_ok (by decide) compt))

theorem other_passes (compt : C₃.State → world.Being → Prop) :
    ∀ Q ∈ odTests (limitNP σ₃) id {l | (limitNP σ₃).Justified l} compt 2, Q (L3.other : C₃.Law) := by
  have h1 : SufferingTest (limitNP σ₃) id {l | (limitNP σ₃).Justified l} (L3.other : C₃.Law) :=
    suffering_of_none σ₃ fun k => no_suffering k L3.other
  have h2 : FreedomTest (limitNP σ₃) compt (L3.other : C₃.Law) :=
    freedom_kept σ₃ (free_ok (by decide) compt)
  have h3 : RightsTest (limitNP σ₃) (L3.other : C₃.Law)  :=
    rightsTest_of_same_holds _ fun _ _ _ _ _ => Iff.rfl
  have h4 : Floor (limitNP σ₃) 2 (L3.other : C₃.Law) := (floor_same σ₃).2 ((floor_iff L3.other).2 (by decide))
  intro Q hQ
  simp only [odTests, List.mem_cons, List.not_mem_nil, or_false] at hQ
  rcases hQ with rfl | rfl | rfl | rfl
  exacts [h1, h2, h3, h4]

theorem permission_lost (compt : C₃.State → world.Being → Prop) :
    (L3.keepL : C₃.Law) ∈ OrderOfDecision C₃ id {l | C₃.Justified l} compt 2 ∧
    Respects σ₃ (L3.keepL : C₃.Law) ∧ (limitNP σ₃).Justified (L3.keepL : C₃.Law) ∧
    (L3.keepL : C₃.Law) ∉ OrderOfDecision (limitNP σ₃) id {l | (limitNP σ₃).Justified l} compt 2 ∧
    (L3.other : C₃.Law) ∈ OrderOfDecision (limitNP σ₃) id {l | (limitNP σ₃).Justified l} compt 2 := by
  refine ⟨permitted_before compt, respects_keepL, (justified_lost_iff σ₃ justified_keepL).2 respects_keepL,
    fun h => ?_, justified_other, fun k _ hd => ?_⟩
  · have hm : Floor (limitNP σ₃) 2 ∈ odTests (limitNP σ₃) id {l | (limitNP σ₃).Justified l} compt 2 := by simp [odTests]
    exact h.2 L3.other justified_other ⟨fun Q hQ _ => other_passes compt Q hQ, _, hm,
      (floor_same σ₃).2 ((floor_iff L3.other).2 (by decide)), fun hf => (floor_iff .keepL).1 ((floor_same σ₃).1 hf) rfl⟩
  · obtain ⟨-, P, hP, -, hn⟩ := hd
    exact hn (other_passes compt P hP)

end Example

end Lex.NoProperty
