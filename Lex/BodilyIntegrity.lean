import Lex.CDNSC

open Finset

namespace Lex
namespace BodilyIntegrity

inductive Organ
  | kidney | liver | lung | pancreas | intestine | other
  deriving DecidableEq

inductive Material
  | organ (o : Organ) (part : Bool)
  | stemCells
  | blood
  | plasma
  | sample
  deriving DecidableEq

inductive Use
  | transplant | testing | ownTreatment
  deriving DecidableEq

inductive Ground
  | statute | order | necessity
  deriving DecidableEq

structure TakingKind where
  alive : Bool
  consent : Bool
  material : Material
  use : Use
  ground : Ground
  deriving DecidableEq

def inScope : Material → Bool
  | .organ _ _ => true
  | .stemCells => true
  | _ => false

def violates (k : TakingKind) : Bool :=
  k.alive && !k.consent && inScope k.material && (k.use == .transplant)

theorem violates_iff (k : TakingKind) :
    violates k = true ↔ k.alive = true ∧ k.consent = false ∧ inScope k.material = true ∧ k.use = .transplant := by
  cases k with
  | mk a c m u g => cases a <;> cases c <;> cases u <;> simp [violates]

variable {W : World}

structure TakingMap (C : Contract W) where
  takes : C.Law → W.Being → Set TakingKind
  takes_without : ∀ l m b, takes (C.without l m) b ⊆ takes l b

variable {C : Contract W} (τ : TakingMap C)

def Respects (l : C.Law) : Prop := ∀ b, ∀ k ∈ τ.takes l b, violates k = false

theorem respects_without {l : C.Law} (h : Respects τ l) (m : C.Measure) : Respects τ (C.without l m) :=
  fun b k hk => h b k (τ.takes_without l m b hk)

def limitBI : Contract W :=
  { C with
    feasible := {l | l ∈ C.feasible ∧ Respects τ l}
    without_feasible := fun l m hl hm => ⟨C.without_feasible l m hl.1 hm, respects_without τ hl.2 m⟩ }

theorem limitBI_superior : (limitBI τ).Superior = C.Superior := rfl

theorem limitBI_feasible : (limitBI τ).feasible = {l | l ∈ C.feasible ∧ Respects τ l} := rfl

theorem limitBI_justified_iff {l : C.Law} :
    (limitBI τ).Justified l ↔ C.JustifiedWithin {l | Respects τ l} l :=
  ⟨fun h => ⟨h.1.1, h.1.2, fun l' hl' hR => h.2 l' ⟨hl', hR⟩⟩,
    fun h => ⟨⟨h.1, h.2.1⟩, fun l' hl' => h.2.2 l' hl'.1 hl'.2⟩⟩

theorem banned_of_limitBI {l : C.Law} (hl : l ∈ (limitBI τ).feasible) (b : W.Being) {k : TakingKind}
    (hk : k ∈ τ.takes l b) (ha : k.alive = true) (hs : inScope k.material = true) (hu : k.use = .transplant) :
    k.consent = true := by
  by_contra hc
  have hv : violates k = true := (violates_iff k).2 ⟨ha, by simpa using hc, hs, hu⟩
  have := hl.2 b k hk
  simp [hv] at this

theorem not_takes_of_violates {l : C.Law} (hl : l ∈ (limitBI τ).feasible) (b : W.Being) {k : TakingKind}
    (hv : violates k = true) : k ∉ τ.takes l b := fun hk => by
  have := hl.2 b k hk
  simp [hv] at this

theorem kidney_banned {l : C.Law} (hl : l ∈ (limitBI τ).feasible) (b : W.Being) (g : Ground) :
    ⟨true, false, .organ .kidney false, .transplant, g⟩ ∉ τ.takes l b :=
  not_takes_of_violates τ hl b rfl

theorem liver_part_banned {l : C.Law} (hl : l ∈ (limitBI τ).feasible) (b : W.Being) (g : Ground) :
    ⟨true, false, .organ .liver true, .transplant, g⟩ ∉ τ.takes l b :=
  not_takes_of_violates τ hl b rfl

theorem solid_organ_banned {l : C.Law} (hl : l ∈ (limitBI τ).feasible) (b : W.Being) (o : Organ) (p : Bool)
    (g : Ground) : ⟨true, false, .organ o p, .transplant, g⟩ ∉ τ.takes l b :=
  not_takes_of_violates τ hl b rfl

theorem marrow_residue_banned {l : C.Law} (hl : l ∈ (limitBI τ).feasible) (b : W.Being) :
    ⟨true, false, .stemCells, .transplant, .statute⟩ ∉ τ.takes l b ∧
      ⟨true, false, .stemCells, .transplant, .order⟩ ∉ τ.takes l b :=
  ⟨not_takes_of_violates τ hl b rfl, not_takes_of_violates τ hl b rfl⟩

theorem emergency_stem_cells_banned {l : C.Law} (hl : l ∈ (limitBI τ).feasible) (b : W.Being) :
    ⟨true, false, .stemCells, .transplant, .necessity⟩ ∉ τ.takes l b :=
  not_takes_of_violates τ hl b rfl

theorem justified_limitBI_closures {l : C.Law} (hl : (limitBI τ).Justified l) (b : W.Being) (g : Ground) (o : Organ)
    (p : Bool) :
    ⟨true, false, .organ o p, .transplant, g⟩ ∉ τ.takes l b ∧
      ⟨true, false, .stemCells, .transplant, g⟩ ∉ τ.takes l b :=
  ⟨not_takes_of_violates τ hl.1 b rfl, not_takes_of_violates τ hl.1 b rfl⟩

theorem justified_lost_iff {l : C.Law} (h : C.Justified l) : (limitBI τ).Justified l ↔ Respects τ l :=
  ⟨fun h' => h'.1.2, fun hR => ⟨⟨h.1, hR⟩, fun l' hl' => h.2 l' hl'.1⟩⟩

theorem pair_permit_survives {l : C.Law} (h : C.Justified l) (hR : Respects τ l) : (limitBI τ).Justified l :=
  (justified_lost_iff τ h).2 hR

theorem pair_ban_survives {l : C.Law} (hf : l ∈ C.feasible) (hR : Respects τ l) {m : C.Measure}
    (hm : C.inForce l m) (hs : C.Superior (C.without l m) l) : ¬ (limitBI τ).Justified l :=
  fun h => h.2 _ ⟨C.without_feasible l m hf hm, respects_without τ hR m⟩ hs

theorem newly_permitted_only_if {l : C.Law} (h : (limitBI τ).Justified l) (hn : ¬ C.Justified l) :
    ∃ l' ∈ C.feasible, ¬ Respects τ l' ∧ C.Superior l' l := by
  by_contra hc
  refine hn ⟨h.1.1, fun l' hl' hs => ?_⟩
  by_cases hR : Respects τ l'
  · exact h.2 l' ⟨hl', hR⟩ hs
  · exact hc ⟨l', hl', hR, hs⟩

inductive Provision

  | kidneyCompelled | liverPartCompelled | solidPartCompelled | marrowResidue | emergencyStemCells

  | bloodCompelled | plasmaCompelled | evidenceSample | testingSample | quarantineOrder | treatmentOrder
  | vaccination | conscription | tortureForInformation | deceasedOptOut | regulatedSale | pregnancyRules
  deriving DecidableEq

def Provision.taking : Provision → Option TakingKind
  | .kidneyCompelled => some ⟨true, false, .organ .kidney false, .transplant, .statute⟩
  | .liverPartCompelled => some ⟨true, false, .organ .liver true, .transplant, .statute⟩
  | .solidPartCompelled => some ⟨true, false, .organ .lung true, .transplant, .statute⟩
  | .marrowResidue => some ⟨true, false, .stemCells, .transplant, .order⟩
  | .emergencyStemCells => some ⟨true, false, .stemCells, .transplant, .necessity⟩
  | .bloodCompelled => some ⟨true, false, .blood, .transplant, .statute⟩
  | .plasmaCompelled => some ⟨true, false, .plasma, .transplant, .statute⟩
  | .evidenceSample => some ⟨true, false, .sample, .testing, .order⟩
  | .testingSample => some ⟨true, false, .sample, .testing, .statute⟩
  | .quarantineOrder => none
  | .treatmentOrder => some ⟨true, false, .sample, .ownTreatment, .order⟩
  | .vaccination => none
  | .conscription => none
  | .tortureForInformation => none
  | .deceasedOptOut => some ⟨false, false, .organ .kidney false, .transplant, .statute⟩
  | .regulatedSale => some ⟨true, true, .organ .kidney false, .transplant, .statute⟩
  | .pregnancyRules => none

def Provision.forbidden (p : Provision) : Bool := match p.taking with
  | some k => violates k
  | none => false

def changedList : List Provision :=
  [.kidneyCompelled, .liverPartCompelled, .solidPartCompelled, .marrowResidue, .emergencyStemCells]

def unchangedList : List Provision :=
  [.bloodCompelled, .plasmaCompelled, .evidenceSample, .testingSample, .quarantineOrder, .treatmentOrder,
    .vaccination, .conscription, .tortureForInformation, .deceasedOptOut, .regulatedSale, .pregnancyRules]

theorem Provision.changed_forbidden : ∀ p ∈ changedList, p.forbidden = true := by decide

theorem Provision.unchanged_ok : ∀ p ∈ unchangedList, p.forbidden = false := by decide

theorem Provision.lists_cover (p : Provision) : p ∈ changedList ∨ p ∈ unchangedList := by
  cases p <;> decide

theorem unchanged_respects {l : C.Law}
    (h : ∀ b, ∀ k ∈ τ.takes l b, ∃ p ∈ unchangedList, p.taking = some k) : Respects τ l := by
  intro b k hk
  obtain ⟨p, hp, hpk⟩ := h b k hk
  have := Provision.unchanged_ok p hp
  simpa [Provision.forbidden, hpk] using this

theorem verdict_unchanged {l : C.Law}
    (h : ∀ b, ∀ k ∈ τ.takes l b, ∃ p ∈ unchangedList, p.taking = some k) :
    (C.Justified l → (limitBI τ).Justified l) ∧
      (∀ m, l ∈ C.feasible → C.inForce l m → C.Superior (C.without l m) l → ¬ (limitBI τ).Justified l) :=
  ⟨fun hj => pair_permit_survives τ hj (unchanged_respects τ h),
    fun _ hf hm hs => pair_ban_survives τ hf (unchanged_respects τ h) hm hs⟩

theorem blood_out_of_scope_ban_derived :
    Provision.bloodCompelled.forbidden = false ∧ Provision.plasmaCompelled.forbidden = false ∧
      CDNSC.marketCost 0.0006 0.0006 4 0 ≤ CDNOpen.perTaking 0.007 0 3 0 0 :=
  ⟨rfl, rfl, CDNSC.plasma_market_cheaper⟩

theorem exists_justified_limitBI (hfin : C.feasible.Finite) (hne : ∃ l ∈ C.feasible, Respects τ l) :
    ∃ l, (limitBI τ).Justified l := by
  obtain ⟨l₀, h₀, hR⟩ := hne
  exact (limitBI τ).exists_justified (hfin.subset fun _ h => h.1) ⟨l₀, h₀, hR⟩

end BodilyIntegrity
end Lex
