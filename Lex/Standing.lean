import Lex.Assemble
import Lex.Animals
import Lex.EqualRights
import Lex.GeneralTheorems

open Finset Filter

namespace Lex.Standing

open Contract (ruleGain delta_id_eq not_superior_of_ruleGain superior_iff_ruleGain ruleGain_sure mass_pos_of
  sure_superior_iff Band ExactRule band_iff_real band_iff exact_iff exact_iff_proportional chance_exact band_rejected
  sorted_up sorted_down sorted_of_eq)
open Weighting (weighting_decides)

section ByCap

variable {W : World} {C : Contract W}

variable {cap : W.Being → ℝ} {w : ℝ → ℝ}

theorem ByCapacity.mirror_justified (hK : ByCapacity C cap w) {b b' : W.Being} (h : cap b = cap b')
    (hk : copies b = copies b') {l m : C.Law} (hl : C.Justified l) (hm : EqualRights.Mirrors C b b' l m)
    (hmF : m ∈ C.feasible) : C.Justified m :=
  EqualRights.Justified.of_mirror hl (hK.chance_eq h hk) hm hmF

end ByCap

section Entities

variable {W : World} {C : Contract W}

noncomputable def withEntity (C : Contract W) (κ : ℝ) (ν : W.Being → ℝ) (b : W.Being) : ℝ :=
  C.chance b + κ * ν b

theorem withEntity_exact_iff {κ : ℝ} (hκ : 0 ≤ κ) {ν : W.Being → ℝ} (hν : ∀ b, 0 ≤ ν b) {y : W.Being}
    (hy : ν y = 0) : ExactRule C (withEntity C κ ν) ↔ ∀ b, κ * ν b = 0 := by
  have hω : ∀ b, 0 ≤ withEntity C κ ν b := fun b => add_nonneg (C.chance_pos b).le (mul_nonneg hκ (hν b))
  rw [exact_iff _ hω]
  constructor
  · intro h b
    have e := h b y
    simp only [withEntity, hy, mul_zero, add_zero] at e
    have : κ * ν b * C.chance y = 0 := by linear_combination e
    rcases mul_eq_zero.1 this with h0 | h0
    · exact h0
    · exact absurd h0 (C.chance_pos y).ne'
  · intro h a b
    simp only [withEntity, h, add_zero]
    ring

theorem withEntity_band {κ : ℝ} (hκ : 0 < κ) {ν : W.Being → ℝ} {a y : W.Being} (ha : 0 < ν a) (hy : ν y = 0) :
    Band C (withEntity C κ ν) a y := by
  rw [band_iff _ a y (by simp only [withEntity, hy, mul_zero, add_zero]; exact (C.chance_pos y).le)]
  simp only [withEntity, hy, mul_zero, add_zero]
  have := mul_pos (mul_pos hκ ha) (C.chance_pos y)
  nlinarith

theorem representative_exact_iff {cG cy κe : ℝ} (hG : 0 < cG) (hy : 0 < cy) (hκ : 0 ≤ κe) :
    (¬ (∃ g L : ℝ, 0 ≤ g ∧ 0 < L ∧ g * cG ≤ L * cy ∧ L * cy < g * κe) ∧
      ¬ (∃ g L : ℝ, 0 ≤ g ∧ 0 < L ∧ g * cy ≤ L * cG ∧ L * κe < g * cy)) ↔ κe = cG := by
  rw [band_iff_real hG hy hy.le, band_iff_real hy hG hκ]
  constructor
  · rintro ⟨h1, h2⟩
    push Not at h1 h2
    have e : κe * cy = cG * cy := by linarith [mul_comm cy cG]
    exact mul_right_cancel₀ hy.ne' e
  · rintro rfl
    constructor <;> intro h <;> linarith

theorem members_superior_iff {G : Finset W.Being} {y : W.Being} (hyG : y ∉ G) {l l' : C.Law} {g L m : ℝ}
    (hL : 0 < L) (hout : ∀ s b, b ∉ G → b ≠ y → C.welfare l s b = C.welfare l' s b)
    (hG : ∀ s, ∀ b ∈ G, C.welfare l s b = C.welfare l' s b + g)
    (hyL : ∀ s, C.welfare l s y = C.welfare l' s y - L) (hR : Contract.Regressive C l l' m) (s₀ : C.State) :
    C.Superior l' l ↔ g * ∑ b ∈ G, C.chance b ≤ L * C.chance y :=
  General.group_one_superior_iff hyG hL hout hG hyL hR s₀

theorem entityStanding_pos (e : W.Entity) {G : Finset W.Being} (hG : ∀ b, b ∈ G ↔ b ∈ W.members e) :
    0 < ∑ b ∈ G, C.chance b := by
  obtain ⟨b, hb⟩ := W.entity_backed e
  exact Finset.sum_pos (fun b _ => C.chance_pos b) ⟨b, (hG b).2 hb⟩

end Entities

section Onset

structure Candidates (K : Type) where
  U : Type
  kind : U → K
  cap : U → ℝ

def Candidates.ByCap {K : Type} (Y : Candidates K) (st : Y.U → ℝ) : Prop :=
  ∃ w : ℝ → ℝ, Monotone w ∧ ∀ u, st u = w (Y.cap u)

variable {K : Type} {X : Candidates K}

theorem onset_up {st : X.U → ℝ} (h : X.ByCap st) {u u' : X.U} (hle : X.cap u ≤ X.cap u') (hu : 0 < st u) :
    0 < st u' := by
  obtain ⟨w, hw, hst⟩ := h
  rw [hst] at hu ⊢
  exact lt_of_lt_of_le hu (hw hle)

theorem onset_same {st : X.U → ℝ} (h : X.ByCap st) {u u' : X.U} (heq : X.cap u = X.cap u') :
    0 < st u ↔ 0 < st u' :=
  ⟨onset_up h heq.le, onset_up h heq.ge⟩

theorem onset_threshold {st : X.U → ℝ} (h : X.ByCap st) :
    ∃ I : Set ℝ, IsUpperSet I ∧ ∀ u, 0 < st u ↔ X.cap u ∈ I := by
  obtain ⟨w, hw, hst⟩ := h
  exact ⟨{x | 0 < w x}, fun x y hxy hx => show 0 < w y from lt_of_lt_of_le (show 0 < w x from hx) (hw hxy),
    fun u => by simp only [hst, Set.mem_ofPred_eq]⟩

theorem holds_of_threshold {w : ℝ → ℝ} (hw : Monotone w) {θ : ℝ} (hθ : 0 < w θ) {u : X.U} (hu : θ ≤ X.cap u) :
    0 < w (X.cap u) :=
  lt_of_lt_of_le hθ (hw hu)

theorem perKind_not_byCap (θ : K → ℝ) {st : X.U → ℝ} (hst : ∀ u, 0 < st u ↔ θ (X.kind u) ≤ X.cap u)
    {u u' : X.U} (heq : X.cap u = X.cap u') (hu : θ (X.kind u) ≤ X.cap u) (hu' : X.cap u' < θ (X.kind u')) :
    ¬ X.ByCap st := by
  intro h
  have := (onset_same h heq).1 ((hst u).2 hu)
  exact absurd ((hst u').1 this) (not_le.2 hu')

theorem byCap_of_byCapacity {W : World} {C : Contract W} {cap : W.Being → ℝ} {w : ℝ → ℝ}
    (hK : ByCapacity C cap w) :
    (⟨W.Being, W.kind, cap⟩ : Candidates Kind).ByCap (fun b => C.standing (W.lineage b)) :=
  ⟨w, hK.mono, hK.standing_eq⟩

end Onset

theorem closed_list_excludes :
    (∀ (W : World) (b : W.Being), W.gen b = 0 → W.place b = .earth) ∧
    (∀ (W : World) (C : Contract W) (h b : W.Being), W.kind h = .human → W.substrate b ≠ .body →
      C.standing (W.lineage b) = C.standing (W.lineage h)) :=
  ⟨fun W b h0 => W.earth_now b h0, fun _ C h b hh hb =>
    C.persons_equal b h (World.not_animal_of_not_body hb) (by rw [hh]; decide)⟩

inductive OKind
  | core (k : Kind)
  | extraterrestrial
  | hybrid
  deriving DecidableEq

def OKind.Lives : OKind → Substrate → Prop
  | .core k, s => k.Lives s
  | .extraterrestrial, _ => True
  | .hybrid, _ => True

def etKind : Fin 4 → OKind := ![.core .human, .extraterrestrial, .hybrid, .extraterrestrial]

def etSubstrate : Fin 4 → Substrate := ![.body, .body, .cyber, .body]

def etPlace : Fin 4 → Place := ![.earth, .colony 0, .earth, .colony 0]

noncomputable def etChance (α β : ℝ) (b : Fin 4) : ℝ := if b = 2 then α else if b = 3 then β else 1

noncomputable abbrev etWorld (α β : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) :
    OpenWorld OKind where
  Being := Fin 4
  kind := etKind
  listed k := match k with
    | .core k₀ => some k₀
    | _ => none
  Lives := OKind.Lives
  substrate := etSubstrate
  place := etPlace
  gen _ := 0
  terrestrial b := b = 0 ∨ b = 2
  sentient _ := True
  party b := b = 0 ∨ b = 1
  person b := b = 0 ∨ b = 1
  copyable b := b = 2
  Lineage := Fin 4
  lineage b := b
  chance := etChance α β
  standing := etChance α β
  lives b := by fin_cases b <;> simp [etKind, etSubstrate, OKind.Lives, Kind.Lives]
  lives_listed k k₀ hk s := by
    cases k with
    | core k' =>
      have e : k' = k₀ := Option.some_injective _ hk
      subst e
      exact Iff.rfl
    | extraterrestrial => exact absurd hk (by simp)
    | hybrid => exact absurd hk (by simp)
  person_listed b k₀ hk := by
    fin_cases b
    · have e : Kind.human = k₀ := Option.some_injective _ hk
      subst e
      simp
    all_goals exact absurd hk (by simp [etKind])
  finite_upto _ := Set.toFinite _
  finite_lineage _ := Set.toFinite _
  ground _ := Or.inr trivial
  party_person _ h := h
  earth_now b _ hb := by rcases hb with rfl | rfl <;> simp [etPlace]
  lineage_person b b' h := by rw [show b = b' from h]
  lineage_single _ _ h _ := h
  chance_pos b := by unfold etChance; split_ifs <;> linarith
  standing_split L := by
    rw [Finset.sum_eq_single_of_mem L (by simp)
      (fun b hb hne => absurd ((Set.Finite.mem_toFinset _).1 hb) hne)]
  copies_equal b b' h := by rw [show b = b' from h]
  persons_equal b b' hb hb' := by
    rcases hb with rfl | rfl <;> rcases hb' with rfl | rfl <;> simp [etChance]
  lower b b' hb hb' := by
    apply le_of_lt
    rcases hb' with rfl | rfl <;> fin_cases b <;> simp_all [etChance]

section ETModel

variable {α β : ℝ} {hα0 : 0 < α} {hα1 : α < 1} {hβ0 : 0 < β} {hβ1 : β < 1}

theorem et_upto (T : ℕ) : (etWorld α β hα0 hα1 hβ0 hβ1).upto T = univ :=
  eq_univ_of_forall fun _ => (etWorld α β hα0 hα1 hβ0 hβ1).mem_upto.2 (Nat.zero_le T)

theorem et_positions (b : Fin 4) (T : ℕ) :
    0 < (etWorld α β hα0 hα1 hβ0 hβ1).chance b ∧ b ∈ (etWorld α β hα0 hα1 hβ0 hβ1).upto T :=
  ⟨(etWorld α β hα0 hα1 hβ0 hβ1).chance_pos b, by rw [et_upto]; exact mem_univ b⟩

theorem et_outside_core :
    (etWorld α β hα0 hα1 hβ0 hβ1).gen 1 = 0 ∧ (etWorld α β hα0 hα1 hβ0 hβ1).place 1 ≠ .earth ∧
    (etWorld α β hα0 hα1 hβ0 hβ1).gen 3 = 0 ∧ (etWorld α β hα0 hα1 hβ0 hβ1).place 3 ≠ .earth ∧
    (etWorld α β hα0 hα1 hβ0 hβ1).substrate 2 ≠ .body ∧
    (etWorld α β hα0 hα1 hβ0 hβ1).standing ((etWorld α β hα0 hα1 hβ0 hβ1).lineage 2) <
      (etWorld α β hα0 hα1 hβ0 hβ1).standing ((etWorld α β hα0 hα1 hβ0 hβ1).lineage 0) := by
  refine ⟨rfl, ?_, rfl, ?_, ?_, ?_⟩
  · show etPlace 1 ≠ .earth
    simp [etPlace]
  · show etPlace 3 ≠ .earth
    simp [etPlace]
  · show etSubstrate 2 ≠ .body
    simp [etSubstrate]
  · show etChance α β 2 < etChance α β 0
    have h2 : etChance α β 2 = α := by simp [etChance]
    have h0 : etChance α β 0 = 1 := by simp [etChance]
    rw [h2, h0]
    exact hα1

noncomputable def etW (g L : ℝ) : Bool → Fin 4 → ℝ
  | true, b => if b = 0 then g else if b = 3 then -L else 0
  | false, _ => 0

noncomputable def etVeil (α β : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (g L : ℝ) :
    OpenVeil (etWorld α β hα0 hα1 hβ0 hβ1) where
  Law := Bool
  feasible := Set.univ
  State := Unit
  states := univ
  mem_states := mem_univ
  prob _ := 1
  prob_pos _ := one_pos
  welfare l _ b := etW g L l b

theorem et_harm_rejected {L : ℝ} (hL : 0 < L) : ¬ (etVeil α β hα0 hα1 hβ0 hβ1 0 L).Justified true := by
  refine OpenVeil.not_justified_of_better _ (Set.mem_univ false) ⟨fun s b => ?_, (), 3, ?_⟩
  · show etW 0 L true b ≤ etW 0 L false b
    simp only [etW]
    split_ifs <;> linarith
  · show etW 0 L true 3 < etW 0 L false 3
    simp [etW]
    linarith

theorem et_util (g L : ℝ) (T : ℕ) :
    (etVeil α β hα0 hα1 hβ0 hβ1 g L).value T id true - (etVeil α β hα0 hα1 hβ0 hβ1 g L).value T id false =
      g - β * L := by
  unfold OpenVeil.value
  rw [et_upto]
  simp [etVeil, etW, etWorld, etChance, Fin.sum_univ_four]
  ring

end ETModel

namespace M

abbrev B := Fin 5

def kindM : B → Kind := ![.human, .human, .human, .animal, .animal]

abbrev world : World where
  Being := B
  Entity := Unit
  kind := kindM
  substrate _ := .body
  place _ := .earth
  gen _ := 0
  sentient _ := True
  party b := b.val < 3
  actor b := b.val < 3
  members _ := {0, 1}
  Right := Unit
  capable _ _ := True
  Liberty := Unit
  Lineage := B
  lineage b := b
  lives b := by fin_cases b <;> simp [kindM, Kind.Lives]
  entity_backed _ := ⟨0, by simp⟩
  animal_sentient _ _ := trivial
  animal_not_party b hb := by fin_cases b <;> simp_all [kindM]
  earth_now _ _ := rfl
  finite_upto _ := Set.toFinite _
  lineage_kind b b' h := by rw [show b = b' from h]
  finite_lineage _ := Set.toFinite _
  lineage_single b b' h _ := h

noncomputable def chanceM (α β : ℝ) (b : B) : ℝ := if b = 3 then α else if b = 4 then β else 1

def badM (s : Fin 3) (b : B) : Prop := b.val = s.val

noncomputable abbrev con (L : Type) (α β : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (g : L → B → ℝ) (hg0 : ∀ l b, 0 ≤ g l b) (hg1 : ∀ l b, g l b ≤ 1) : Contract world :=
  Assemble.assemble L Set.univ
    { State := Fin 3, states := univ, bad := badM
      bad_actor := fun s b h => by
        show b.val < 3
        rw [show b.val = s.val from h]
        exact s.isLt
      some_bad := fun s => ⟨⟨s.val, by omega⟩, rfl⟩
      some_good := fun s => by
        fin_cases s
        exacts [⟨1, by decide, by unfold badM; decide⟩, ⟨0, by decide, by unfold badM; decide⟩,
          ⟨0, by decide, by unfold badM; decide⟩]
      bad_possible := fun b hb => by
        fin_cases b
        · exact ⟨⟨0, by unfold badM; decide⟩, ⟨1, by unfold badM; decide⟩⟩
        · exact ⟨⟨1, by unfold badM; decide⟩, ⟨0, by unfold badM; decide⟩⟩
        · exact ⟨⟨2, by unfold badM; decide⟩, ⟨0, by unfold badM; decide⟩⟩
        · simp at hb
        · simp at hb
      chance := chanceM α β, chance_pos := fun b => by unfold chanceM; split_ifs <;> linarith
      standing := chanceM α β
      standing_split := fun L => by
        rw [show (world.finite_lineage L).toFinset = {L} by ext b; simp, Finset.sum_singleton]
      copies_equal := fun b b' h => by rw [show b = b' from h]
      persons_equal := fun b b' hb hb' => by
        fin_cases b <;> fin_cases b' <;> simp_all [kindM, chanceM]
      animal_lower := fun b b' hb hb' => by
        apply le_of_lt
        fin_cases b <;> fin_cases b' <;> simp_all [kindM, chanceM] }
    { welfare := fun l _ b => g l b, suffering := fun _ _ _ => 0, share := fun l _ b => g l b
      good := fun _ x e => x + e, env := fun _ _ _ _ => 0, use := fun _ _ _ _ => 5, regen := fun _ x => x + 5
      welfare_eq := fun _ _ _ => by simp, good_mono_share := fun _ _ _ _ h => by simpa using h
      good_mono_env := fun _ _ _ _ h => by simpa using h, use_nonneg := fun _ _ _ _ => by norm_num
      regen_mono := fun _ _ _ h => by simpa using h, share_nonneg := fun l _ b => hg0 l b
      budget := fun l s _ _ G _ => by
        calc ∑ b ∈ G, g l b ≤ ∑ _b ∈ G, (1 : ℝ) := Finset.sum_le_sum fun b _ => hg1 l b
          _ = G.card := by simp
          _ ≤ 5 := by
            have : G.card ≤ 5 := (Finset.card_le_univ G).trans (by simp)
            exact_mod_cast this }
    (N := .basic (chk := False) (nd := ∅))

section Builder

variable {L : Type} {α β : ℝ} {hα0 : 0 < α} {hα1 : α < 1} {hβ0 : 0 < β} {hβ1 : β < 1} {g : L → B → ℝ}
  {hg0 : ∀ l b, 0 ≤ g l b} {hg1 : ∀ l b, g l b ≤ 1}

theorem badMinority : BadMinority (con L α β hα0 hα1 hβ0 hβ1 g hg0 hg1) := by
  refine ⟨fun b hb => ?_⟩
  have hb' : b.val < 3 := hb
  have h1 : Contract.pBad (con L α β hα0 hα1 hβ0 hβ1 g hg0 hg1) b = 1 := by
    unfold Contract.pBad
    rw [Finset.sum_filter]
    fin_cases b <;> simp_all [badM, Fin.sum_univ_three]
  rw [h1]
  show (2 : ℝ) * 1 < ∑ _s ∈ (univ : Finset (Fin 3)), (1 : ℝ)
  simp
  norm_num

end Builder

theorem chanceM_person (α β : ℝ) (b : B) (hb : b.val < 3) : chanceM α β b = 1 := by
  have h3 : b ≠ 3 := fun h => by rw [h] at hb; exact absurd hb (by decide)
  have h4 : b ≠ 4 := fun h => by rw [h] at hb; exact absurd hb (by decide)
  simp [chanceM, h3, h4]

theorem chanceM_three (α β : ℝ) : chanceM α β 3 = α := by simp [chanceM]

theorem chanceM_four (α β : ℝ) : chanceM α β 4 = β := by simp [chanceM]

noncomputable def capM (b : B) : ℝ := if b.val < 3 then 1 else 0

noncomputable abbrev C0 (α β : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) : Contract world :=
  con Unit α β hα0 hα1 hβ0 hβ1 (fun _ _ => 0) (fun _ _ => le_rfl) (fun _ _ => zero_le_one)

theorem byCapacity_consistent (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    ByCapacity (C0 α α hα0 hα1 hα0 hα1) capM (fun x => α + (1 - α) * x) := by
  refine ⟨fun x y hxy => ?_, fun b => ?_⟩
  · have := mul_le_mul_of_nonneg_left hxy (sub_nonneg.2 hα1.le)
    show α + (1 - α) * x ≤ α + (1 - α) * y
    linarith
  · show chanceM α α b = α + (1 - α) * capM b
    fin_cases b <;> simp [chanceM, capM]

theorem byCapacity_needed (α β : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hne : α ≠ β) :
    ExactRule (C0 α β hα0 hα1 hβ0 hβ1) (C0 α β hα0 hα1 hβ0 hβ1).chance ∧
      (C0 α β hα0 hα1 hβ0 hβ1).chance 3 ≠ (C0 α β hα0 hα1 hβ0 hβ1).chance 4 ∧ capM 3 = capM 4 ∧
      ∀ w, ¬ ByCapacity (C0 α β hα0 hα1 hβ0 hβ1) capM w := by
  have hc : capM 3 = capM 4 := by simp [capM]
  refine ⟨chance_exact, ?_, hc, fun w hK => ?_⟩
  · show chanceM α β 3 ≠ chanceM α β 4
    rw [chanceM_three, chanceM_four]
    exact hne
  · have e3 : chanceM α β 3 = w (capM 3) := hK.standing_eq 3
    have e4 : chanceM α β 4 = w (capM 4) := hK.standing_eq 4
    rw [hc, ← e4, chanceM_three, chanceM_four] at e3
    exact hne e3

noncomputable def gD (α : ℝ) (l : Bool) (b : B) : ℝ :=
  if b = 0 then (if l then 1 / 2 + α / 2 else 1 / 2) else if b = 3 then (if l then 0 else 1 / 2) else 0

theorem gD_nonneg {α : ℝ} (hα0 : 0 ≤ α) (l : Bool) (b : B) : 0 ≤ gD α l b := by
  unfold gD; split_ifs <;> linarith

theorem gD_le {α : ℝ} (hα1 : α < 1) (l : Bool) (b : B) : gD α l b ≤ 1 := by
  unfold gD; split_ifs <;> linarith

noncomputable abbrev CD (α β : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) : Contract world :=
  con Bool α β hα0 hα1 hβ0 hβ1 (gD α) (gD_nonneg hα0.le) (gD_le hα1)

noncomputable def discount (α β : ℝ) (b : B) : ℝ := if b = 3 then α / 2 else chanceM α β b

theorem gD_regressive (α β : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) :
    Contract.Regressive (CD α β hα0 hα1 hβ0 hβ1) true false (1 / 2) := by
  intro s c
  show Contract.Sorted (1 / 2) (gD α true c) (gD α false c)
  fin_cases c
  · exact sorted_up (by simp [gD]; linarith) (by simp [gD])
  · exact sorted_of_eq (by simp [gD])
  · exact sorted_of_eq (by simp [gD])
  · exact sorted_down (by simp [gD]) (by simp [gD])
  · exact sorted_of_eq (by simp [gD])

theorem discount_model (α β : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) :
    0 < ruleGain (CD α β hα0 hα1 hβ0 hβ1) (discount α β) {0, 3} true false ∧
      (CD α β hα0 hα1 hβ0 hβ1).Superior false true ∧ ¬ (CD α β hα0 hα1 hβ0 hβ1).Justified true := by
  refine band_rejected (C := CD α β hα0 hα1 hβ0 hβ1) (discount α β) (a := 0) (b := 3) (by decide)
    (Set.mem_univ false) (g := α / 2) (L := 1 / 2) (by norm_num) (fun s c h0 h3 => ?_) (fun s => ?_)
    (fun s => ?_) (gD_regressive α β hα0 hα1 hβ0 hβ1) 0 ?_ ?_
  · show gD α true c = gD α false c
    simp only [gD, ite_eq_right h0, ite_eq_right h3]
  · show gD α true 0 = gD α false 0 + α / 2
    simp [gD]
  · show gD α true 3 = gD α false 3 - 1 / 2
    simp [gD]
  · show α / 2 * chanceM α β 0 ≤ 1 / 2 * chanceM α β 3
    rw [chanceM_person α β 0 (by decide), chanceM_three]
    linarith
  · show 1 / 2 * discount α β 3 < α / 2 * discount α β 0
    have h3 : discount α β 3 = α / 2 := by simp [discount]
    have h0 : discount α β 0 = 1 := by simp [discount, chanceM]
    rw [h3, h0]
    linarith

theorem weighting_model (α β : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) :
    (CD α β hα0 hα1 hβ0 hβ1).Superior false true ∧
      ∃ ω : Weighting world, ¬ (ω.weigh (CD α β hα0 hα1 hβ0 hβ1)).Superior false true := by
  refine ⟨(discount_model α β hα0 hα1 hβ0 hβ1).2.1, ?_⟩
  refine weighting_decides (C := CD α β hα0 hα1 hβ0 hβ1) {0, 3} (fun s c hc => ?_) (fun s c hc hk => ?_)
    ⟨0, 0, by simp, by simp [kindM], ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    show gD α true c = gD α false c
    simp only [gD, ite_eq_right hc.1, ite_eq_right hc.2]
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with h | h
    · rw [h]
      show gD α false 0 ≤ gD α true 0
      simp [gD]
      linarith
    · rw [h] at hk
      exact (hk (by simp [kindM])).elim
  · show gD α false 0 < gD α true 0
    simp [gD]
    linarith

noncomputable def gE (l : Bool) (b : B) : ℝ :=
  if b = 0 then (if l then 1 else 1 / 2) else if b = 2 then (if l then 0 else 1 / 2) else 0

theorem gE_nonneg (l : Bool) (b : B) : 0 ≤ gE l b := by unfold gE; split_ifs <;> norm_num

theorem gE_le (l : Bool) (b : B) : gE l b ≤ 1 := by unfold gE; split_ifs <;> norm_num

noncomputable abbrev CE (α β : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) : Contract world :=
  con Bool α β hα0 hα1 hβ0 hβ1 gE gE_nonneg gE_le

noncomputable def shares (b : B) : ℝ := if b = 0 ∨ b = 1 then 1 else 0

theorem entity_model (α β : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) :
    ¬ ExactRule (CE α β hα0 hα1 hβ0 hβ1) (withEntity (CE α β hα0 hα1 hβ0 hβ1) 1 shares) ∧
      0 < ruleGain (CE α β hα0 hα1 hβ0 hβ1) (withEntity (CE α β hα0 hα1 hβ0 hβ1) 1 shares) {0, 2} true false ∧
      (CE α β hα0 hα1 hβ0 hβ1).Superior false true ∧ ¬ (CE α β hα0 hα1 hβ0 hβ1).Justified true := by
  have hs0 : shares 0 = 1 := by simp [shares]
  have hs2 : shares 2 = 0 := by simp [shares]
  refine ⟨fun hE => hE 0 2 (withEntity_band one_pos (by rw [hs0]; exact one_pos) hs2), ?_⟩
  have hreg : Contract.Regressive (CE α β hα0 hα1 hβ0 hβ1) true false (1 / 2) := by
    intro s c
    show Contract.Sorted (1 / 2) (gE true c) (gE false c)
    fin_cases c
    · exact sorted_up (by norm_num [gE]) (by norm_num [gE])
    · exact sorted_of_eq (by simp [gE])
    · exact sorted_down (by norm_num [gE]) (by norm_num [gE])
    · exact sorted_of_eq (by simp [gE])
    · exact sorted_of_eq (by simp [gE])
  refine band_rejected (C := CE α β hα0 hα1 hβ0 hβ1) _ (a := 0) (b := 2) (by decide) (Set.mem_univ false)
    (g := 1 / 2) (L := 1 / 2) (by norm_num) (fun s c h0 h2 => ?_) (fun s => ?_) (fun s => ?_) hreg 0 ?_ ?_
  · show gE true c = gE false c
    simp only [gE, ite_eq_right h0, ite_eq_right h2]
  · show gE true 0 = gE false 0 + 1 / 2
    norm_num [gE]
  · show gE true 2 = gE false 2 - 1 / 2
    norm_num [gE]
  · show 1 / 2 * chanceM α β 0 ≤ 1 / 2 * chanceM α β 2
    simp only [chanceM_person α β 0 (by decide), chanceM_person α β 2 (by decide), le_refl]
  · show 1 / 2 * (chanceM α β 2 + 1 * shares 2) < 1 / 2 * (chanceM α β 0 + 1 * shares 0)
    rw [chanceM_person α β 2 (by decide), chanceM_person α β 0 (by decide), hs0, hs2]
    norm_num

@[deprecated (since := "2026-12-11")] alias sorted_up := Contract.sorted_up
@[deprecated (since := "2026-12-11")] alias sorted_down := Contract.sorted_down
@[deprecated (since := "2026-12-11")] alias sorted_of_eq := Contract.sorted_of_eq

end M

inductive Cand
  | foetus
  | aiTraining
  | formingCopy
  | etOrganism

def candKind : Cand → OKind
  | .foetus => .core .human
  | .aiTraining => .core .ai
  | .formingCopy => .core .ai
  | .etOrganism => .extraterrestrial

noncomputable abbrev onsetCandidates : Candidates OKind := ⟨Cand, candKind, fun _ => 1 / 2⟩

noncomputable def θK (k : OKind) : ℝ := if k = .core .human then 0 else 1

noncomputable def stPerKind (u : Cand) : ℝ := if θK (candKind u) ≤ (1 / 2 : ℝ) then 1 else 0

noncomputable def stOne (u : Cand) : ℝ := if (1 / 2 : ℝ) ≤ onsetCandidates.cap u then 1 else 0

theorem onsetModel :
    onsetCandidates.ByCap stOne ∧ (∀ u, 0 < stOne u) ∧ ¬ onsetCandidates.ByCap stPerKind ∧
      0 < stPerKind .foetus ∧ ¬ 0 < stPerKind .aiTraining := by
  have hfo : 0 < stPerKind .foetus := by
    norm_num [stPerKind, θK, candKind]
  have hai : ¬ 0 < stPerKind .aiTraining := by
    norm_num [stPerKind, θK, candKind]
  refine ⟨⟨fun x => if (1 / 2 : ℝ) ≤ x then 1 else 0, fun x y hxy => ?_, fun u => rfl⟩,
    fun u => by norm_num [stOne], ?_, hfo, hai⟩
  · show (if (1 / 2 : ℝ) ≤ x then (1 : ℝ) else 0) ≤ (if (1 / 2 : ℝ) ≤ y then (1 : ℝ) else 0)
    split_ifs with h1 h2 <;> linarith
  · refine perKind_not_byCap (X := onsetCandidates) θK (st := stPerKind) (fun u => ?_)
      (u := Cand.foetus) (u' := Cand.aiTraining) rfl ?_ ?_
    · show 0 < stPerKind u ↔ θK (candKind u) ≤ (1 / 2 : ℝ)
      unfold stPerKind
      split_ifs with h
      · exact ⟨fun _ => h, fun _ => one_pos⟩
      · exact ⟨fun h0 => absurd h0 (lt_irrefl 0), fun h' => absurd h' h⟩
    · show θK (candKind .foetus) ≤ (1 / 2 : ℝ)
      norm_num [θK, candKind]
    · show (1 / 2 : ℝ) < θK (candKind .aiTraining)
      norm_num [θK, candKind]

@[deprecated (since := "2026-12-11")] alias ruleGain := Lex.Contract.ruleGain
@[deprecated (since := "2026-12-11")] alias delta_id_eq := Lex.Contract.delta_id_eq
@[deprecated (since := "2026-12-11")] alias not_superior_of_ruleGain := Lex.Contract.not_superior_of_ruleGain
@[deprecated (since := "2026-12-11")] alias superior_iff_ruleGain := Lex.Contract.superior_iff_ruleGain
@[deprecated (since := "2026-12-11")] alias ruleGain_sure := Lex.Contract.ruleGain_sure
@[deprecated (since := "2026-12-11")] alias mass_pos_of := Lex.Contract.mass_pos_of
@[deprecated (since := "2026-12-11")] alias sure_superior_iff := Lex.Contract.sure_superior_iff
@[deprecated (since := "2026-12-11")] alias Band := Lex.Contract.Band
@[deprecated (since := "2026-12-11")] alias ExactRule := Lex.Contract.ExactRule
@[deprecated (since := "2026-12-11")] alias band_iff_real := Lex.Contract.band_iff_real
@[deprecated (since := "2026-12-11")] alias band_iff := Lex.Contract.band_iff
@[deprecated (since := "2026-12-11")] alias exact_iff := Lex.Contract.exact_iff
@[deprecated (since := "2026-12-11")] alias exact_iff_proportional := Lex.Contract.exact_iff_proportional
@[deprecated (since := "2026-12-11")] alias chance_exact := Lex.Contract.chance_exact
@[deprecated (since := "2026-12-11")] alias band_rejected := Lex.Contract.band_rejected
@[deprecated (since := "2026-12-11")] alias ByCapacity := Lex.ByCapacity
@[deprecated (since := "2026-12-11")] alias ByCapacity.standing_eq_of_cap := Lex.ByCapacity.standing_eq_of_cap
@[deprecated (since := "2026-12-11")] alias ByCapacity.chance_eq := Lex.ByCapacity.chance_eq
@[deprecated (since := "2026-12-11")] alias ByCapacity.exact_eq := Lex.ByCapacity.exact_eq
@[deprecated (since := "2026-12-11")] alias ByCapacity.standing_lt_iff := Lex.ByCapacity.standing_lt_iff
@[deprecated (since := "2026-12-11")] alias core_person_cap := Lex.ByCapacity.core_person_cap
@[deprecated (since := "2026-12-11")] alias core_animal_cap := Lex.ByCapacity.core_animal_cap
@[deprecated (since := "2026-12-11")] alias core_not_body_not_animal := Lex.World.not_animal_of_not_body
@[deprecated (since := "2026-12-11")] alias core_low_cap_animal := Lex.ByCapacity.core_low_cap_animal
@[deprecated (since := "2026-12-11")] alias Weighting := Lex.Weighting
@[deprecated (since := "2026-12-11")] alias Weighting.weigh := Lex.Weighting.weigh
@[deprecated (since := "2026-12-11")] alias Weighting.ofContract := Lex.Weighting.ofContract
@[deprecated (since := "2026-12-11")] alias on_ofContract := Lex.Weighting.on_ofContract
@[deprecated (since := "2026-12-11")] alias robust := Lex.Weighting.robust
@[deprecated (since := "2026-12-11")] alias paretoBetter_on := Lex.Weighting.paretoBetter_on
@[deprecated (since := "2026-12-11")] alias efficient_on := Lex.Weighting.efficient_on
@[deprecated (since := "2026-12-11")] alias protectsExAnte_on := Lex.Weighting.protectsExAnte_on
@[deprecated (since := "2026-12-11")] alias floor_on := Lex.Weighting.floor_on
@[deprecated (since := "2026-12-11")] alias not_justified_on_of_better := Lex.Weighting.not_justified_on_of_better
@[deprecated (since := "2026-12-11")] alias not_superior_on_of_floor := Lex.Weighting.not_superior_on_of_floor
@[deprecated (since := "2026-12-11")] alias superior_on_mono := Lex.Weighting.superior_on_mono
@[deprecated (since := "2026-12-11")] alias superior_on_of_raise := Lex.Weighting.superior_on_of_raise
@[deprecated (since := "2026-12-11")] alias factor := Lex.Weighting.factor
@[deprecated (since := "2026-12-11")] alias standing_pos := Lex.Weighting.standing_pos
@[deprecated (since := "2026-12-11")] alias sum_lineage_factor := Lex.Weighting.sum_lineage_factor
@[deprecated (since := "2026-12-11")] alias scaleAnimals := Lex.Weighting.scaleAnimals
@[deprecated (since := "2026-12-11")] alias ruleGain_scale := Lex.Weighting.ruleGain_scale
@[deprecated (since := "2026-12-11")] alias pos_add_share := Lex.Weighting.pos_add_share
@[deprecated (since := "2026-12-11")] alias weighting_decides := Lex.Weighting.weighting_decides
@[deprecated (since := "2026-12-11")] alias OpenWorld := Lex.OpenWorld
@[deprecated (since := "2026-12-11")] alias OpenWorld.upto := Lex.OpenWorld.upto
@[deprecated (since := "2026-12-11")] alias OpenWorld.mem_upto := Lex.OpenWorld.mem_upto
@[deprecated (since := "2026-12-11")] alias OpenWorld.ofCore := Lex.OpenWorld.ofCore
@[deprecated (since := "2026-12-11")] alias OpenVeil := Lex.OpenVeil
@[deprecated (since := "2026-12-11")] alias OpenVeil.value := Lex.OpenVeil.value
@[deprecated (since := "2026-12-11")] alias OpenVeil.Prefers := Lex.OpenVeil.Prefers
@[deprecated (since := "2026-12-11")] alias OpenVeil.Superior := Lex.OpenVeil.Superior
@[deprecated (since := "2026-12-11")] alias OpenVeil.Justified := Lex.OpenVeil.Justified
@[deprecated (since := "2026-12-11")] alias OpenVeil.ParetoBetter := Lex.OpenVeil.ParetoBetter
@[deprecated (since := "2026-12-11")] alias OpenVeil.superior_of_paretoBetter := Lex.OpenVeil.superior_of_paretoBetter
@[deprecated (since := "2026-12-11")] alias OpenVeil.not_justified_of_better := Lex.OpenVeil.not_justified_of_better
@[deprecated (since := "2026-12-11")] alias OpenVeil.ofContract := Lex.OpenVeil.ofContract
@[deprecated (since := "2026-12-11")] alias OpenVeil.justified_ofContract := Lex.OpenVeil.justified_ofContract

end Lex.Standing
