import Lex.Suffering
import Lex.Checks
import Lex.ChoicesSettled
import Lex.General.Cascade

open Finset Filter

namespace Lex.StepOrder

open Contract Suffering

variable {W : World} {C : Contract W}

theorem filterOr_idle {S : Set C.Law} {P : C.Law → Prop} (h : ∀ l ∈ S, P l) : filterOr C S P = S :=
  General.Cascade.filterOr_of_all h

def Conflict (S : Set C.Law) (P Q : C.Law → Prop) : Prop :=
  (∃ l ∈ S, P l) ∧ (∃ l ∈ S, Q l) ∧ ¬ ∃ l ∈ S, P l ∧ Q l

theorem filterOr_comm_of_not_conflict {S : Set C.Law} {P Q : C.Law → Prop} (h : ¬ Conflict S P Q) :
    filterOr C (filterOr C S P) Q = filterOr C (filterOr C S Q) P := by
  by_cases hP : ∃ l ∈ S, P l
  · by_cases hQ : ∃ l ∈ S, Q l
    · have hPQ : ∃ l ∈ S, P l ∧ Q l := by
        by_contra hn
        exact h ⟨hP, hQ, hn⟩
      obtain ⟨l₀, hl₀, hp₀, hq₀⟩ := hPQ
      ext l
      constructor
      · intro hl
        have hlP : P l := filterOr_of_exists hP hl.1
        have hlQ : Q l := filterOr_of_exists ⟨l₀, mem_filterOr hl₀ hp₀, hq₀⟩ hl
        exact mem_filterOr (mem_filterOr hl.1.1 hlQ) hlP
      · intro hl
        have hlQ : Q l := filterOr_of_exists hQ hl.1
        have hlP : P l := filterOr_of_exists ⟨l₀, mem_filterOr hl₀ hq₀, hp₀⟩ hl
        exact mem_filterOr (mem_filterOr hl.1.1 hlP) hlQ
    · rw [filterOr_eq_of_not hQ]
      have : ¬ ∃ l ∈ filterOr C S P, Q l := fun ⟨l, hl, hq⟩ => hQ ⟨l, hl.1, hq⟩
      rw [filterOr_eq_of_not this]
  · rw [filterOr_eq_of_not hP]
    have : ¬ ∃ l ∈ filterOr C S Q, P l := fun ⟨l, hl, hp⟩ => hP ⟨l, hl.1, hp⟩
    rw [filterOr_eq_of_not this]

theorem filterOr_comm_iff {S : Set C.Law} {P Q : C.Law → Prop} :
    filterOr C (filterOr C S P) Q = filterOr C (filterOr C S Q) P ↔ ¬ Conflict S P Q := by
  refine ⟨fun he hc => ?_, filterOr_comm_of_not_conflict⟩
  obtain ⟨⟨l, hl, hp⟩, hQ, hn⟩ := hc
  have hlP : l ∈ filterOr C S P := mem_filterOr hl hp
  have hnQ : ¬ ∃ k ∈ filterOr C S P, Q k := fun ⟨k, hk, hq⟩ => hn ⟨k, hk.1, filterOr_of_exists ⟨l, hl, hp⟩ hk, hq⟩
  have hl2 : l ∈ filterOr C (filterOr C S P) Q := by rw [filterOr_eq_of_not hnQ]; exact hlP
  rw [he] at hl2
  exact hn ⟨l, hl, hp, filterOr_of_exists hQ hl2.1⟩

theorem filterOr_idle_sub {S₀ S : Set C.Law} {P : C.Law → Prop} (h : ∀ l ∈ S₀, P l) (hS : S ⊆ S₀) :
    filterOr C S P = S :=
  filterOr_idle fun l hl => h l (hS hl)

theorem idle_commute {S₀ S : Set C.Law} {P : C.Law → Prop} (h : ∀ l ∈ S₀, P l) (hS : S ⊆ S₀) (Q : C.Law → Prop) :
    filterOr C (filterOr C S P) Q = filterOr C (filterOr C S Q) P := by
  rw [filterOr_idle_sub h hS, filterOr_idle_sub h ((filterOr_subset S Q).trans hS)]

def Cautious (C : Contract W) (S : Set C.Law) : Set C.Law :=
  {l | l ∈ S ∧ ∀ l' ∈ S, ∀ m : ℝ, (∀ s c, m ≤ C.welfare l' s c) → ∀ s c, m ≤ C.welfare l s c}

def UtilEnd (C : Contract W) (S : Set C.Law) : Set C.Law :=
  {l | l ∈ S ∧ ∀ l' ∈ S, ∀ᶠ T in atTop, C.value T id l' ≤ C.value T id l}

abbrev J (C : Contract W) : Set C.Law := {l | C.Justified l}

theorem utilEnd_eq_of {S : Set C.Law} {l₀ : C.Law} (h0 : l₀ ∈ S)
    (hge : ∀ l ∈ S, ∀ T, C.value T id l ≤ C.value T id l₀)
    (hlt : ∀ l ∈ S, l ≠ l₀ → ∀ T, C.value T id l < C.value T id l₀) : UtilEnd C S = {l₀} := by
  ext l
  refine ⟨fun ⟨hl, h⟩ => by_contra fun hne => ?_, fun hl => ?_⟩
  · obtain ⟨T, hT⟩ := (h l₀ h0).exists
    exact absurd hT (not_le.2 (hlt l hl hne T))
  · rw [Set.mem_singleton_iff] at hl
    exact hl ▸ ⟨h0, fun l' hl' => Eventually.of_forall (hge l' hl')⟩

theorem cautious_eq_of {S : Set C.Law} {l₀ : C.Law} (h0 : l₀ ∈ S)
    (hge : ∀ l ∈ S, ∀ m : ℝ, (∀ s c, m ≤ C.welfare l s c) → ∀ s c, m ≤ C.welfare l₀ s c)
    (hlt : ∀ l ∈ S, l ≠ l₀ → ∃ m : ℝ, (∀ s c, m ≤ C.welfare l₀ s c) ∧ ¬ ∀ s c, m ≤ C.welfare l s c) :
    Cautious C S = {l₀} := by
  ext l
  refine ⟨fun ⟨hl, h⟩ => by_contra fun hne => ?_, fun hl => ?_⟩
  · obtain ⟨m, hm0, hm⟩ := hlt l hl hne
    exact hm (h l₀ h0 m hm0)
  · rw [Set.mem_singleton_iff] at hl
    exact hl ▸ ⟨h0, hge⟩

theorem floor_of_prefers {l l₀ : C.Law} (h : C.Prefers l l₀) {m : ℝ} (hm : ∀ s c, m ≤ C.welfare l₀ s c) :
    ∀ s c, m ≤ C.welfare l s c := by
  intro s c
  by_contra hlt
  push Not at hlt
  obtain ⟨T, hT1, hT2⟩ := ((h.apply _ (chooser_min m)).and (eventually_ge_atTop (W.gen c))).exists
  exact absurd hT1 (not_le.2 (value_min_lt hm hlt hT2))

theorem exists_justified_maxFloor (hfin : C.feasible.Finite) (hne : C.feasible.Nonempty) (hfa : FloorAttained C) :
    ∃ l, C.Justified l ∧ MaxFloor C l := by
  obtain ⟨l₀, h₀⟩ := exists_maxFloor hfin hne hfa
  obtain ⟨l, hl, h | hs⟩ := exists_justified_above hfin h₀.1
  · subst h
    exact ⟨l, hl, h₀⟩
  · exact ⟨l, hl, hl.1, fun l' hl' m hm => floor_of_prefers hs.1 (h₀.2 l' hl' m hm)⟩

theorem cautious_iff {l : C.Law} (hex : ∃ l, C.Justified l ∧ MaxFloor C l) :
    l ∈ Cautious C (J C) ↔ C.Justified l ∧ MaxFloor C l := by
  obtain ⟨l₀, hJ₀, hM₀⟩ := hex
  constructor
  · intro hl
    exact ⟨hl.1, hl.1.1, fun l' hl' m hm => hl.2 l₀ hJ₀ m (hM₀.2 l' hl' m hm)⟩
  · rintro ⟨hJ, hM⟩
    exact ⟨hJ, fun l' hl' m hm => hM.2 l' hl'.1 m hm⟩

theorem cautious_subset_protects (hfin : C.feasible.Finite) (hne : C.feasible.Nonempty) (hfa : FloorAttained C)
    (hsf : SufferingFirst C) (hst : Stateless C) (hov : OneVictim C) :
    Cautious C (J C) ⊆ {l | ProtectsExAnte C l} := fun _ hl =>
  maxFloor_protectsExAnte ((cautious_iff (exists_justified_maxFloor hfin hne hfa)).1 hl).2 hsf hfa hst hov

theorem step1_idle_after_cautious (hfin : C.feasible.Finite) (hne : C.feasible.Nonempty) (hfa : FloorAttained C)
    (hsf : SufferingFirst C) (hst : Stateless C) (hov : OneVictim C) :
    filterOr C (Cautious C (J C)) (ProtectsExAnte C) = Cautious C (J C) :=
  filterOr_idle fun _ hl => cautious_subset_protects hfin hne hfa hsf hst hov hl

theorem cautious_between {S S' : Set C.Law} (hne : (Cautious C S).Nonempty) (h1 : Cautious C S ⊆ S') (h2 : S' ⊆ S) :
    Cautious C S' = Cautious C S := by
  obtain ⟨l₀, hl₀⟩ := hne
  ext l
  constructor
  · intro hl
    exact ⟨h2 hl.1, fun l' hl' m hm => hl.2 l₀ (h1 hl₀) m (hl₀.2 l' hl' m hm)⟩
  · intro hl
    exact ⟨h1 hl, fun l' hl' m hm => hl.2 l' (h2 hl') m hm⟩

theorem cautious_after_step1 (hfin : C.feasible.Finite) (hne : C.feasible.Nonempty) (hfa : FloorAttained C)
    (hsf : SufferingFirst C) (hst : Stateless C) (hov : OneVictim C) :
    Cautious C (filterOr C (J C) (ProtectsExAnte C)) = Cautious C (J C) := by
  have hex := exists_justified_maxFloor hfin hne hfa
  obtain ⟨l₀, hJ₀, hM₀⟩ := hex
  have hc : l₀ ∈ Cautious C (J C) := (cautious_iff ⟨l₀, hJ₀, hM₀⟩).2 ⟨hJ₀, hM₀⟩
  refine cautious_between ⟨l₀, hc⟩ (fun l hl => mem_filterOr hl.1 ?_) (filterOr_subset _ _)
  exact cautious_subset_protects hfin hne hfa hsf hst hov hl

theorem cautious_floor {S : Set C.Law} {t : ℝ} (h : ∃ l ∈ S, Floor C t l) {l : C.Law} (hl : l ∈ Cautious C S) :
    Floor C t l := by
  obtain ⟨l₀, hl₀, hf₀⟩ := h
  exact hl.2 l₀ hl₀ t hf₀

theorem floor_idle_after_cautious (S : Set C.Law) (t : ℝ) :
    filterOr C (Cautious C S) (Floor C t) = Cautious C S := by
  by_cases h : ∃ l ∈ S, Floor C t l
  · exact filterOr_idle fun l hl => cautious_floor h hl
  · refine filterOr_eq_of_not fun ⟨l, hl, hf⟩ => h ⟨l, hl.1, hf⟩

theorem cautious_after_floor {S : Set C.Law} (t : ℝ) (hne : (Cautious C S).Nonempty) :
    Cautious C (filterOr C S (Floor C t)) = Cautious C S := by
  by_cases h : ∃ l ∈ S, Floor C t l
  · exact cautious_between hne (fun l hl => mem_filterOr hl.1 (cautious_floor h hl)) (filterOr_subset _ _)
  · rw [filterOr_eq_of_not h]

theorem no_conflict_suffering_floor (hfin : C.feasible.Finite) (hne : C.feasible.Nonempty) (hfa : FloorAttained C)
    (hsf : SufferingFirst C) (hst : Stateless C) (hov : OneVictim C) (t : ℝ) :
    ¬ Conflict (J C) (ProtectsExAnte C) (Floor C t) := by
  rintro ⟨-, hF, hn⟩
  obtain ⟨l₀, hJ₀, hM₀⟩ := exists_justified_maxFloor hfin hne hfa
  have hc : l₀ ∈ Cautious C (J C) := (cautious_iff ⟨l₀, hJ₀, hM₀⟩).2 ⟨hJ₀, hM₀⟩
  exact hn ⟨l₀, hJ₀, cautious_subset_protects hfin hne hfa hsf hst hov hc, cautious_floor hF hc⟩

theorem checks_idle (I : Institutions C) (P : Checks.CheckPremiseC C I.holder I.toControl) {S : Set C.Law}
    (hS : S ⊆ J C) : filterOr C S (CheckedC C I.holder I.toControl) = S :=
  filterOr_idle fun _ hl => Checks.justified_checkedC (hS hl) P

theorem stepChecks_eq (I : Institutions C) (P : Checks.CheckPremiseC C I.holder I.toControl) {S : Set C.Law}
    (hS : S ⊆ J C) : stepChecks C I S = stepFreedom C I S :=
  checks_idle I P ((filterOr_subset _ _).trans ((filterOr_subset _ _).trans hS))

theorem checks_commute (I : Institutions C) (P : Checks.CheckPremiseC C I.holder I.toControl) {S : Set C.Law}
    (hS : S ⊆ J C) (Q : C.Law → Prop) :
    filterOr C (filterOr C S (CheckedC C I.holder I.toControl)) Q =
      filterOr C (filterOr C S Q) (CheckedC C I.holder I.toControl) :=
  idle_commute (fun _ hl => Checks.justified_checkedC hl P) hS Q

theorem steps123_orders (I : Institutions C) (P : Checks.CheckPremiseC C I.holder I.toControl) {S : Set C.Law}
    (hS : S ⊆ J C) (P₁ P₂ : C.Law → Prop) :
    filterOr C (filterOr C (filterOr C S P₁) P₂) (CheckedC C I.holder I.toControl) =
        filterOr C (filterOr C S P₁) P₂ ∧
      filterOr C (filterOr C (filterOr C S P₁) (CheckedC C I.holder I.toControl)) P₂ =
        filterOr C (filterOr C S P₁) P₂ ∧
      filterOr C (filterOr C (filterOr C S (CheckedC C I.holder I.toControl)) P₁) P₂ =
        filterOr C (filterOr C S P₁) P₂ ∧
      (filterOr C (filterOr C S P₁) P₂ = filterOr C (filterOr C S P₂) P₁ ↔ ¬ Conflict S P₁ P₂) := by
  have hid : ∀ l ∈ J C, CheckedC C I.holder I.toControl l := fun _ hl => Checks.justified_checkedC hl P
  have h1 : filterOr C S P₁ ⊆ J C := (filterOr_subset _ _).trans hS
  have h2 : filterOr C (filterOr C S P₁) P₂ ⊆ J C := (filterOr_subset _ _).trans h1
  refine ⟨filterOr_idle_sub hid h2, ?_, ?_, filterOr_comm_iff⟩
  · rw [filterOr_idle_sub hid h1]
  · rw [filterOr_idle_sub hid hS]

theorem filterOr_singleton (l : C.Law) (P : C.Law → Prop) : filterOr C {l} P = {l} :=
  General.filterOr_singleton l P

theorem filterOr_eq_single {S : Set C.Law} {P : C.Law → Prop} {l : C.Law} (hl : l ∈ S) (hP : P l)
    (hu : ∀ l' ∈ S, P l' → l' = l) : filterOr C S P = {l} :=
  General.filterOr_eq_singleton hl hP hu

theorem cascade_of_two {I : Institutions C} {t : ℝ} {l : C.Law}
    (h : stepFreedom C I (J C) = {l}) : C.Cascade I t = {l} :=
  General.cascade_of_two_steps h

theorem weighing_fails' {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law}
    {lK lF : C.Law} {b : W.Being} {x : W.Liberty} (hx : ¬ C.free lK b x) (hl : lift lK b x = lF)
    (hf : lF ∈ C.feasible) (hu : ∀ᶠ T in atTop, C.value T id lK ≤ C.value T id lF) :
    ¬ WeighedFreedomStrict C compt lift lK :=
  ChoicesSettled.weighing_fails hx hl hf hu

section Small

variable {B : Type} [Fintype B]

noncomputable def instOf (S : Spec B) : Institutions (contract S) where
  lift l _ _ := l
  isLift := ⟨fun _ _ _ => trivial, fun _ _ _ _ _ _ => trivial⟩
  exact _ _ _ hx _ := absurd trivial hx
  feasible_of_exact _ _ _ _ hx := absurd trivial hx
  competent _ _ := True
  holder _ := .inl 0
  holder_actor _ := by simp [kindX]
  move l _ _ := l
  move_assigned _ t _ := t.elim
  can _ _ := True
  seat _ := .earth
  Ann := Unit
  ann _ := ()
  owner _ := .inl 0
  owner_member _ := trivial

theorem floorAttained_spec (S : Spec B) : FloorAttained (contract S) := by
  intro l _
  obtain ⟨p, -, h⟩ := Set.exists_min_image (Set.univ : Set (Fin 2 × (Fin 2 ⊕ B)))
    (fun p => (contract S).welfare l p.1 p.2) Set.finite_univ ⟨(0, .inl 0), trivial⟩
  exact ⟨p.1, p.2, fun s' c => h (s', c) trivial⟩

theorem floor_iff (S : Spec B) (l : S.Law) (m : ℝ) :
    (∀ s c, m ≤ (contract S).welfare l s c) ↔ m ≤ 0 ∧ ∀ s x, m ≤ S.goods l s x - S.suffering l s x := by
  constructor
  · intro h
    refine ⟨?_, fun s x => ?_⟩
    · simpa using h 0 (.inl 0)
    · simpa using h s (.inr x)
  · rintro ⟨h0, h⟩ s c
    cases c with
    | inl i => simpa using h0
    | inr x => simpa using h s x

theorem step2_all (S : Spec B) (I : Institutions (contract S)) (l : S.Law) :
    WeighedFreedomStrict (contract S) I.competent I.lift l :=
  weighedFreedomStrict_of_free fun _ _ => trivial

theorem protects_of_least {l : C.Law} (h : ∀ l' ∈ C.feasible, ∀ s b, C.suffering l s b ≤ C.suffering l' s b) :
    ProtectsExAnte C l :=
  fun s b l' hl' hlt => absurd (h l' hl' s b) (not_le.2 hlt)

end Small

namespace W1

noncomputable abbrev spec : Spec (Fin 2) where
  kind _ := .human
  Law := Bool
  goods l _ x := if x = 0 then (if l = true then 0 else 1 / 2) else (if l = true then 5 else 0)
  suffering _ _ x := if x = 0 then 1 else 0
  animalChance := 1 / 2
  cap := 5
  goods_nonneg _ _ _ := by split_ifs <;> norm_num
  suffering_nonneg _ _ _ := by split_ifs <;> norm_num
  animalChance_pos := by norm_num
  animalChance_lt := by norm_num
  budget l _ := by cases l <;> norm_num [Fin.sum_univ_two]

theorem justified_all (l : Bool) : (contract spec).Justified l := by
  refine justified_of_val spec l (fun l' h => ?_)
  cases l <;> cases l'
  · exact absurd rfl h
  · exact ⟨fun x => min x (-1 / 2), chooser_min _, by norm_num [Suffering.val, Fin.sum_univ_two]⟩
  · exact ⟨id, chooser_id, by norm_num [Suffering.val, Fin.sum_univ_two]⟩
  · exact absurd rfl h

theorem J_eq : J (contract spec) = Set.univ := Set.eq_univ_of_forall justified_all

theorem premises : SufferingFirst (contract spec) ∧ Stateless (contract spec) ∧ OneVictim (contract spec) ∧
    FloorAttained (contract spec) ∧ (contract spec).feasible.Finite := by
  refine ⟨sufferingFirst_of spec (fun l l' s x s' y h => ?_) (fun l s x h => ?_),
    stateless_of spec (fun _ _ _ _ => rfl), oneVictim_of spec (fun l s x y hx hy => ?_), floorAttained_spec spec,
    Set.toFinite _⟩
  · fin_cases x <;> fin_cases y <;> cases l <;> cases l' <;> norm_num at h <;> norm_num
  · fin_cases x <;> cases l <;> norm_num at h <;> norm_num
  · fin_cases x <;> fin_cases y <;> first | rfl | simp_all

theorem step1_all_p5 (l : Bool) : ProtectsExAnte (contract spec) l :=
  protects_of_least fun _ _ _ b => by cases b <;> exact le_rfl

theorem step1_all (l : Bool) : VeiledProtects (contract spec) l :=
  veiledProtects_of_le fun _ _ _ b => by cases b <;> exact le_rfl

theorem cautious_eq : Cautious (contract spec) (J (contract spec)) = {false} := by
  rw [J_eq]
  refine cautious_eq_of trivial (fun l' _ m hm => ?_) fun l _ hl => ⟨-1 / 2, ?_, fun h => ?_⟩
  · rw [floor_iff] at hm ⊢
    refine ⟨hm.1, fun s x => ?_⟩
    have h0 := hm.2 s 0
    have h1 := hm.2 s 1
    have := hm.1
    cases l' <;> fin_cases x <;> norm_num at h0 h1 ⊢ <;> linarith
  · exact (floor_iff spec false _).2 ⟨by norm_num, fun s x => by fin_cases x <;> norm_num⟩
  · cases l
    · exact hl rfl
    · have := ((floor_iff spec true _).1 h).2 0 0
      norm_num at this

theorem utilEnd_eq : UtilEnd (contract spec) (J (contract spec)) = {true} := by
  rw [J_eq]
  refine utilEnd_eq_of trivial (fun l _ T => ?_) (fun l _ hl T => ?_) <;> rw [Suffering.value_eq, Suffering.value_eq]
  · cases l <;> norm_num [Suffering.val, Fin.sum_univ_two]
  · cases l <;> first | exact absurd rfl hl | norm_num [Suffering.val, Fin.sum_univ_two]

theorem step1_wider :
    stepSuffering (contract spec) (J (contract spec)) = Set.univ ∧
      Cautious (contract spec) (J (contract spec)) = {false} := by
  refine ⟨?_, cautious_eq⟩
  rw [stepSuffering, J_eq]
  exact filterOr_idle fun l _ => step1_all l

theorem step2_not_utilEnd (I : Institutions (contract spec)) :
    filterOr (contract spec) (J (contract spec)) (WeighedFreedomStrict (contract spec) I.competent I.lift) =
        Set.univ ∧ false ∉ UtilEnd (contract spec) (J (contract spec)) := by
  refine ⟨?_, by rw [utilEnd_eq]; simp⟩
  rw [J_eq]
  exact filterOr_idle fun l _ => step2_all spec I l

theorem steps1to4 : stepRights (contract spec) (instOf spec) (J (contract spec)) = Set.univ := by
  have h1 : stepSuffering (contract spec) (J (contract spec)) = Set.univ := step1_wider.1
  have h2 : stepFreedom (contract spec) (instOf spec) (J (contract spec)) = Set.univ := by
    unfold stepFreedom
    rw [h1]
    exact filterOr_idle fun l _ => step2_all spec _ l
  have h3 : stepChecks (contract spec) (instOf spec) (J (contract spec)) = Set.univ := by
    unfold stepChecks
    rw [h2]
    refine filterOr_eq_of_not ?_
    rintro ⟨l, -, hc⟩
    obtain ⟨o', ho, -⟩ := hc.1 ()
    exact ho (Control.same_refl _ _)
  unfold stepRights
  rw [h3]
  exact filterOr_idle fun l _ => fun _ _ _ _ _ _ => Iff.rfl

theorem floor_does_work : (contract spec).Cascade (instOf spec) (-3 / 4) = {false} := by
  show filterOr _ (stepRights (contract spec) (instOf spec) (J (contract spec))) _ = _
  rw [steps1to4]
  refine General.filterOr_eq_singleton trivial ?_ ?_
  · exact (floor_iff spec false _).2 ⟨by norm_num, fun s x => by fin_cases x <;> norm_num⟩
  · intro l' _ hf
    cases l'
    · rfl
    · exfalso
      have := ((floor_iff spec true _).1 hf).2 0 0
      norm_num at this

end W1

namespace W2

noncomputable abbrev spec : Spec (Fin 2) where
  kind _ := .human
  Law := Bool
  goods _ _ x := if x = 0 then 0 else 10
  suffering l _ x := if l = true then (if x = 0 then 2 else 0) else (if x = 0 then 0 else 5)
  animalChance := 1 / 2
  cap := 10
  goods_nonneg _ _ _ := by split_ifs <;> norm_num
  suffering_nonneg _ _ _ := by split_ifs <;> norm_num
  animalChance_pos := by norm_num
  animalChance_lt := by norm_num
  budget _ _ := by norm_num [Fin.sum_univ_two]

theorem justified_all (l : Bool) : (contract spec).Justified l := by
  refine justified_of_val spec l (fun l' h => ?_)
  cases l <;> cases l'
  · exact absurd rfl h
  · exact ⟨fun x => min x 0, chooser_min _, by norm_num [Suffering.val, Fin.sum_univ_two]⟩
  · exact ⟨id, chooser_id, by norm_num [Suffering.val, Fin.sum_univ_two]⟩
  · exact absurd rfl h

theorem J_eq : J (contract spec) = Set.univ := Set.eq_univ_of_forall justified_all

theorem premises : GoodsFixed (contract spec) ∧ Stateless (contract spec) ∧ OneVictim (contract spec) ∧
    VictimsEqual (contract spec) ∧ ¬ SufferingFirst (contract spec) := by
  refine ⟨goodsFixed_of spec fun _ _ _ _ => rfl, stateless_of spec fun _ _ _ _ => rfl,
    oneVictim_of spec fun l s x y hx hy => ?_, victimsEqual_of_persons spec fun _ => by simp, fun h => ?_⟩
  · fin_cases x <;> fin_cases y <;> cases l <;> first | rfl | simp_all
  · have := h false trivial true trivial 0 (.inr 1) 0 (.inr 0) (by norm_num)
    norm_num at this

theorem true_passes : ProtectsExAnte (contract spec) true := by
  intro s b l' _ hlt
  cases l'
  · refine Or.inr (Or.inr ⟨.inr 1, ?_, ?_⟩)
    · rw [expSuffering_inr, expSuffering_inr]
      norm_num [Fin.sum_univ_two]
    · rcases b with i | y
      · rw [expSuffering_inl, expSuffering_inr]
        norm_num [Fin.sum_univ_two]
      · rw [expSuffering_inr, expSuffering_inr]
        fin_cases y <;> norm_num [Fin.sum_univ_two]
  · exact absurd hlt (lt_irrefl _)

theorem false_fails : ¬ ProtectsExAnte (contract spec) false :=
  not_protectsExAnte spec (l := false) (l' := true) (s := 0) (x := 1) (by norm_num)
    (by norm_num [Fin.sum_univ_two]) (fun y => by fin_cases y <;> norm_num [Fin.sum_univ_two])

theorem true_vSuperior : VSuperior (contract spec) true false := by
  have e : ∀ φ : ℝ → ℝ, sval spec φ true = 2 * φ (-2) + 2 * φ 0 ∧ sval spec φ false = 2 * φ 0 + 2 * φ (-5) :=
    fun φ => ⟨by simp [sval, Fin.sum_univ_two] <;> ring, by simp [sval, Fin.sum_univ_two] <;> ring⟩
  refine vSuperior_of_sval spec (fun φ hφ => ?_) chooser_id ?_
  · rw [(e φ).1, (e φ).2]
    have := hφ.1 (show (-5 : ℝ) ≤ -2 by norm_num)
    linarith
  · rw [(e id).1, (e id).2]
    norm_num

theorem true_passes_veiled : VeiledProtects (contract spec) true :=
  General.Cascade.veiledProtects_of_vSuperior_pair (fun k _ => General.Cascade.bool_cover true k) true_vSuperior

theorem false_fails_veiled : ¬ VeiledProtects (contract spec) false :=
  fun h => (Contract.veiledProtects_iff_of_noConsent (fun _ _ h => h)).1 h true (Set.mem_univ _) true_vSuperior

theorem step1_eq : stepSuffering (contract spec) (J (contract spec)) = {true} := by
  rw [stepSuffering, J_eq]
  exact General.Cascade.filterOr_eq_of_cover trivial (fun k _ => General.Cascade.bool_cover true k) true_passes_veiled
    false_fails_veiled

theorem cautious_eq : Cautious (contract spec) (J (contract spec)) = {false} := by
  rw [J_eq]
  refine cautious_eq_of trivial (fun l' _ m hm => ?_) fun l _ hl => ⟨0, ?_, fun h => ?_⟩
  · rw [floor_iff] at hm ⊢
    refine ⟨hm.1, fun s x => ?_⟩
    have := hm.1
    fin_cases x <;> norm_num <;> linarith
  · exact (floor_iff spec false _).2 ⟨le_rfl, fun s x => by fin_cases x <;> norm_num⟩
  · cases l
    · exact hl rfl
    · have := ((floor_iff spec true _).1 h).2 0 0
      norm_num at this

theorem utilEnd_eq : UtilEnd (contract spec) (J (contract spec)) = {true} := by
  rw [J_eq]
  refine utilEnd_eq_of trivial (fun l _ T => ?_) (fun l _ hl T => ?_) <;> rw [Suffering.value_eq, Suffering.value_eq]
  · cases l <;> norm_num [Suffering.val, Fin.sum_univ_two]
  · cases l <;> first | exact absurd rfl hl | norm_num [Suffering.val, Fin.sum_univ_two]

theorem disjoint :
    stepSuffering (contract spec) (J (contract spec)) = UtilEnd (contract spec) (J (contract spec)) ∧
      Cautious (contract spec) (J (contract spec)) = {false} ∧
      stepSuffering (contract spec) (J (contract spec)) = {true} :=
  ⟨by rw [step1_eq, utilEnd_eq], cautious_eq, step1_eq⟩

theorem cascade_vs_cautious (t : ℝ) :
    (contract spec).Cascade (instOf spec) t = {true} ∧ Cautious (contract spec) (J (contract spec)) = {false} :=
  ⟨General.cascade_of_suffering step1_eq, cautious_eq⟩

end W2

namespace W3

noncomputable abbrev spec : Spec (Fin 3) where
  kind _ := .human
  Law := Bool
  goods l _ x := if x = 0 then 0 else if x = 1 then 1 else (if l = true then 3 else 0)
  suffering l _ x := if x = 0 then 5 else if x = 1 then (if l = true then 2 else 0) else 0
  animalChance := 1 / 2
  cap := 4
  goods_nonneg _ _ _ := by split_ifs <;> norm_num
  suffering_nonneg _ _ _ := by split_ifs <;> norm_num
  animalChance_pos := by norm_num
  animalChance_lt := by norm_num
  budget l _ := by cases l <;> norm_num [Fin.sum_univ_three]

theorem justified_all (l : Bool) : (contract spec).Justified l := by
  refine justified_of_val spec l (fun l' h => ?_)
  cases l <;> cases l'
  · exact absurd rfl h
  · exact ⟨fun x => min x 0, chooser_min _, by norm_num [Suffering.val, Fin.sum_univ_two, Fin.sum_univ_three]⟩
  · exact ⟨id, chooser_id, by norm_num [Suffering.val, Fin.sum_univ_two, Fin.sum_univ_three]⟩
  · exact absurd rfl h

theorem J_eq : J (contract spec) = Set.univ := Set.eq_univ_of_forall justified_all

theorem premises : SufferingFirst (contract spec) ∧ Stateless (contract spec) ∧ FloorAttained (contract spec) ∧
    ¬ OneVictim (contract spec) := by
  refine ⟨sufferingFirst_of spec (fun l l' s x s' y h => ?_) (fun l s x h => ?_),
    stateless_of spec (fun _ _ _ _ => rfl), floorAttained_spec spec, fun h => ?_⟩
  · fin_cases x <;> fin_cases y <;> cases l <;> cases l' <;> norm_num at h <;> norm_num
  · fin_cases x <;> cases l <;> norm_num at h <;> norm_num
  · have := h true trivial 0 (.inr 0) (.inr 1) (by norm_num) (by norm_num)
    simp at this

theorem true_fails : ¬ ProtectsExAnte (contract spec) true := by
  intro h
  rcases h 0 (.inr 1) false trivial (by norm_num) with hc | hw | ⟨b', hsp, -⟩
  · exact hc
  · rw [expWelfare_inr, expWelfare_inr] at hw
    norm_num [Fin.sum_univ_two] at hw
  · rcases b' with i | y
    · rw [expSuffering_inl, expSuffering_inl] at hsp
      exact lt_irrefl _ hsp
    · rw [expSuffering_inr, expSuffering_inr] at hsp
      fin_cases y <;> norm_num [Fin.sum_univ_two] at hsp

theorem false_passes : ProtectsExAnte (contract spec) false :=
  protects_of_least fun l' _ s b => by
    rcases b with i | y
    · exact le_rfl
    · show spec.suffering false s y ≤ spec.suffering l' s y
      cases l' <;> fin_cases y <;> norm_num

theorem cautious_eq : Cautious (contract spec) (J (contract spec)) = Set.univ := by
  rw [J_eq]
  refine Set.eq_univ_of_forall fun l => ⟨trivial, fun l' _ m hm => ?_⟩
  rw [floor_iff] at hm ⊢
  refine ⟨hm.1, fun s x => ?_⟩
  have h0 := hm.2 s 0
  cases l' <;> cases l <;> fin_cases x <;> norm_num at h0 ⊢ <;> linarith

theorem false_passes_veiled : VeiledProtects (contract spec) false :=
  veiledProtects_of_le fun l' _ s b => by
    rcases b with i | y
    · exact le_rfl
    · show spec.suffering false s y ≤ spec.suffering l' s y
      cases l' <;> fin_cases y <;> norm_num

theorem true_fails_veiled : ¬ VeiledProtects (contract spec) true := by
  refine not_veiledProtects_of_lt (C := contract spec) (l' := false) (Set.mem_univ _) (fun s b => ?_) (s₀ := 0)
    (x := .inr 1) ?_ (fun h => h)
  · rcases b with i | y
    · exact le_rfl
    · show spec.suffering false s y ≤ spec.suffering true s y
      fin_cases y <;> norm_num
  · show spec.suffering false 0 1 < spec.suffering true 0 1
    norm_num

theorem cautious_not_step1 :
    true ∈ Cautious (contract spec) (J (contract spec)) ∧
      stepSuffering (contract spec) (J (contract spec)) = {false} := by
  refine ⟨by rw [cautious_eq]; trivial, ?_⟩
  rw [stepSuffering, J_eq]
  refine General.filterOr_eq_singleton trivial false_passes_veiled fun l' _ hp => ?_
  cases l'
  · rfl
  · exact absurd hp true_fails_veiled

end W3

namespace W4

noncomputable abbrev spec : Spec (Fin 2) where
  kind _ := .human
  Law := Bool
  goods l _ x := if x = 0 then (if l = true then 0 else 2) else 2
  suffering l s x := if l = true then (if x = 0 then 1 else 0) else (if s = 0 ∧ x = 1 then 4 else 0)
  animalChance := 1 / 2
  cap := 4
  goods_nonneg _ _ _ := by split_ifs <;> norm_num
  suffering_nonneg _ _ _ := by split_ifs <;> norm_num
  animalChance_pos := by norm_num
  animalChance_lt := by norm_num
  budget l _ := by cases l <;> norm_num [Fin.sum_univ_two]

noncomputable abbrev soc : Contract (world spec.kind) :=
  { contract spec with free := fun l c _ => l = false ∨ c ≠ .inr 0 }

noncomputable def inst : Institutions soc where
  lift _ _ _ := false
  isLift := ⟨fun _ _ _ => Or.inl rfl, fun _ _ _ _ _ _ => Or.inl rfl⟩
  exact l b x hx _ := by
    cases l
    · exact absurd (Or.inl rfl) hx
    · obtain rfl : b = .inr 0 := by by_contra h; exact hx (Or.inr h)
      exact ⟨Or.inl rfl, fun c y h => iff_of_true (Or.inl rfl) (Or.inr fun e => h ⟨e, Subsingleton.elim _ _⟩),
        fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ => rfl, fun _ => rfl, fun _ => Iff.rfl⟩
  feasible_of_exact _ _ _ _ _ _ _ _ := Set.mem_univ _
  competent _ _ := True
  holder _ := .inl 0
  holder_actor _ := by simp [kindX]
  move l _ _ := l
  move_assigned _ t _ := t.elim
  can _ _ := True
  seat _ := .earth
  Ann := Unit
  ann _ := ()
  owner _ := .inl 0
  owner_member _ := trivial

theorem justified_all (l : Bool) : (contract spec).Justified l := by
  refine justified_of_val spec l (fun l' h => ?_)
  cases l <;> cases l'
  · exact absurd rfl h
  · exact ⟨id, chooser_id, by norm_num [Suffering.val, Fin.sum_univ_two]⟩
  · exact ⟨fun x => min x (-1), chooser_min _, by norm_num [Suffering.val, Fin.sum_univ_two]⟩
  · exact absurd rfl h

theorem J_eq : J soc = Set.univ := Set.eq_univ_of_forall justified_all

theorem conf_passes : ProtectsExAnte soc true := by
  intro s b l' _ hlt
  cases l'
  · refine Or.inr (Or.inr ⟨.inr 1, ?_, ?_⟩)
    · show expSuffering (contract spec) true (.inr 1) < expSuffering (contract spec) false (.inr 1)
      rw [expSuffering_inr, expSuffering_inr]
      norm_num [Fin.sum_univ_two]
    · show expSuffering (contract spec) true b ≤ expSuffering (contract spec) false (.inr 1)
      rcases b with i | y
      · rw [expSuffering_inl, expSuffering_inr]
        norm_num [Fin.sum_univ_two]
      · rw [expSuffering_inr, expSuffering_inr]
        fin_cases y <;> norm_num [Fin.sum_univ_two]
  · exact absurd hlt (lt_irrefl _)

theorem fines_fail : ¬ ProtectsExAnte soc false :=
  not_protectsExAnte spec (l := false) (l' := true) (s := 0) (x := 1) (by norm_num)
    (by norm_num [Fin.sum_univ_two]) (fun y => by fin_cases y <;> norm_num [Fin.sum_univ_two])

theorem conf_vSuperior : VSuperior (contract spec) true false := by
  have e : ∀ φ : ℝ → ℝ, sval spec φ true = 2 * φ (-1) + 2 * φ 0 ∧ sval spec φ false = φ (-4) + 3 * φ 0 :=
    fun φ => ⟨by simp [sval, Fin.sum_univ_two] <;> ring, by simp [sval, Fin.sum_univ_two] <;> ring⟩
  refine vSuperior_of_sval spec (fun φ hφ => ?_) chooser_id ?_
  · rw [(e φ).1, (e φ).2]
    have h := two_point_mix hφ (x := 4) (y := 1) (α := 1) (β := 2) (c := 0) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    simp only [zero_sub, one_mul] at h
    linarith
  · rw [(e id).1, (e id).2]
    norm_num

theorem conf_passes_veiled : VeiledProtects soc true :=
  General.Cascade.veiledProtects_of_vSuperior_pair (fun k _ => General.Cascade.bool_cover true k) conf_vSuperior

theorem fines_fail_veiled : ¬ VeiledProtects soc false :=
  fun h => (Contract.veiledProtects_iff_of_noConsent (fun _ _ h => h)).1 h true (Set.mem_univ _) conf_vSuperior

theorem conf_fails_weighing : ¬ WeighedFreedomStrict soc inst.competent inst.lift true := by
  refine ChoicesSettled.weighing_fails (lF := false) (b := .inr 0) (x := ()) (by simp) rfl (Set.mem_univ _) ?_
  refine Eventually.of_forall fun T => ?_
  change (contract spec).value T id true ≤ (contract spec).value T id false
  rw [Suffering.value_eq, Suffering.value_eq]
  norm_num [Suffering.val, Fin.sum_univ_two]

theorem fines_pass_weighing : WeighedFreedomStrict soc inst.competent inst.lift false :=
  weighedFreedomStrict_of_free fun _ _ => Or.inl rfl

theorem conflict : Conflict (J soc) (VeiledProtects soc) (WeighedFreedomStrict soc inst.competent inst.lift) := by
  refine ⟨⟨true, justified_all true, conf_passes_veiled⟩, ⟨false, justified_all false, fines_pass_weighing⟩, ?_⟩
  rintro ⟨l, -, hp, hw⟩
  cases l
  · exact fines_fail_veiled hp
  · exact conf_fails_weighing hw

theorem cascade_suffering_first (t : ℝ) : soc.Cascade inst t = {true} := by
  refine General.cascade_of_suffering ?_
  change filterOr soc (J soc) (VeiledProtects soc) = {true}
  rw [J_eq]
  exact General.Cascade.filterOr_eq_of_cover trivial (fun k _ => General.Cascade.bool_cover true k) conf_passes_veiled
    fines_fail_veiled

theorem freedom_first :
    filterOr soc (filterOr soc (J soc) (WeighedFreedomStrict soc inst.competent inst.lift)) (VeiledProtects soc) =
      {false} := by
  have h2 : filterOr soc (J soc) (WeighedFreedomStrict soc inst.competent inst.lift) = {false} := by
    rw [J_eq]
    exact General.Cascade.filterOr_eq_of_cover trivial (fun k _ => General.Cascade.bool_cover false k)
      fines_pass_weighing conf_fails_weighing
  rw [h2]
  exact General.filterOr_singleton _ _

theorem cautious_eq : Cautious soc (J soc) = {true} := by
  rw [J_eq]
  refine cautious_eq_of trivial (fun l' _ m hm => ?_) fun l _ hl => ⟨-1, ?_, fun h => ?_⟩
  · have hm' := (floor_iff spec l' m).1 hm
    refine (floor_iff spec true m).2 ⟨hm'.1, fun s x => ?_⟩
    have h0 := hm'.2 0 1
    have h1 := hm'.2 s 0
    have := hm'.1
    cases l' <;> fin_cases x <;> norm_num at h0 h1 ⊢ <;> linarith
  · exact (floor_iff spec true _).2 ⟨by norm_num, fun s x => by fin_cases x <;> norm_num⟩
  · cases l
    · have := ((floor_iff spec false _).1 h).2 0 1
      norm_num at this
    · exact hl rfl

theorem utilEnd_eq : UtilEnd soc (J soc) = {false} := by
  rw [J_eq]
  refine utilEnd_eq_of trivial (fun l _ T => ?_) (fun l _ hl T => ?_)
  · change (contract spec).value T id l ≤ (contract spec).value T id false
    rw [Suffering.value_eq, Suffering.value_eq]
    cases l <;> norm_num [Suffering.val, Fin.sum_univ_two]
  · change (contract spec).value T id l < (contract spec).value T id false
    rw [Suffering.value_eq, Suffering.value_eq]
    cases l <;> first | exact absurd rfl hl | norm_num [Suffering.val, Fin.sum_univ_two]

theorem ends_disagree : Cautious soc (J soc) = {true} ∧ UtilEnd soc (J soc) = {false} :=
  ⟨cautious_eq, utilEnd_eq⟩

theorem utilEnd_singleton (l : Bool) : UtilEnd soc {l} = {l} := by
  ext k
  refine ⟨fun h => h.1, fun h => ⟨h, fun l' hl' => ?_⟩⟩
  rw [Set.mem_singleton_iff] at h hl'
  subst h hl'
  exact Eventually.of_forall fun _ => le_rfl

theorem cautious_singleton (l : Bool) : Cautious soc {l} = {l} := by
  ext k
  refine ⟨fun h => h.1, fun h => ⟨h, fun l' hl' m hm => ?_⟩⟩
  rw [Set.mem_singleton_iff] at h hl'
  subst h hl'
  exact hm

theorem cautious_first : UtilEnd soc (Cautious soc (J soc)) = {true} := by
  rw [cautious_eq, utilEnd_singleton]

theorem util_first : Cautious soc (UtilEnd soc (J soc)) = {false} := by
  rw [utilEnd_eq, cautious_singleton]

end W4

end Lex.StepOrder
