import Lex.ChoiceConsistency

open Filter

namespace Lex.ChoiceConsistency.Models

open Contract Suffering

section Small

variable {B : Type} [Fintype B]

noncomputable abbrev mkSpec (n : ℕ) (g s : Fin n → B → ℝ) (hg : ∀ l x, 0 ≤ g l x) (hs : ∀ l x, 0 ≤ s l x) (cap : ℝ)
    (hcap : ∀ l, ∑ x, g l x ≤ cap) : Spec B where
  kind _ := .human
  Law := Fin n
  goods l _ x := g l x
  suffering l _ x := s l x
  animalChance := 1 / 2
  cap := cap
  goods_nonneg l _ x := hg l x
  suffering_nonneg l _ x := hs l x
  animalChance_pos := by norm_num
  animalChance_lt := by norm_num
  budget l _ := hcap l

noncomputable def instS (S : Spec B) : Institutions (contract S) where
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

def voters : Finset (Fin 2 ⊕ B) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩

variable {n : ℕ} {g s : Fin n → B → ℝ} {hg : ∀ l x, 0 ≤ g l x} {hs : ∀ l x, 0 ≤ s l x} {cap : ℝ}
  {hcap : ∀ l, ∑ x, g l x ≤ cap}

theorem val_mk (φ : ℝ → ℝ) (l : Fin n) :
    val (mkSpec n g s hg hs cap hcap) φ l = 2 * ∑ x, φ (g l x - s l x) := by
  simp only [Suffering.val, Fin.sum_univ_two]
  simp [mkSpec, two_mul]

theorem not_sup {l l' : Fin n} {φ : ℝ → ℝ} (hφ : Chooser φ)
    (h : ∑ x, φ (g l' x - s l' x) < ∑ x, φ (g l x - s l x)) :
    ¬ (contract (mkSpec n g s hg hs cap hcap)).Superior l' l :=
  not_superior_of_val _ hφ (by rw [val_mk, val_mk]; linarith)

theorem sup_of_all {l l' : Fin n} (h : ∀ φ, Chooser φ → ∑ x, φ (g l x - s l x) ≤ ∑ x, φ (g l' x - s l' x))
    {φ : ℝ → ℝ} (hφ : Chooser φ) (hlt : ∑ x, φ (g l x - s l x) < ∑ x, φ (g l' x - s l' x)) :
    (contract (mkSpec n g s hg hs cap hcap)).Superior l' l :=
  superior_of_val _ (fun ψ hψ => by rw [val_mk, val_mk]; linarith [h ψ hψ]) hφ (by rw [val_mk, val_mk]; linarith)

theorem not_sup_of_eq {l l' : Fin n} (h : ∀ φ : ℝ → ℝ, ∑ x, φ (g l' x - s l' x) = ∑ x, φ (g l x - s l x)) :
    ¬ (contract (mkSpec n g s hg hs cap hcap)).Superior l' l := by
  rintro ⟨-, φ, -, hev⟩
  obtain ⟨T, hT⟩ := hev.exists
  have e1 := value_eq (mkSpec n g s hg hs cap hcap) T φ l
  have e2 := value_eq (mkSpec n g s hg hs cap hcap) T φ l'
  have v1 := val_mk (hg := hg) (hs := hs) (hcap := hcap) φ l
  have v2 := val_mk (hg := hg) (hs := hs) (hcap := hcap) φ l'
  have := h φ
  linarith

theorem vsup_of {l l' : Fin n} (hle : ∀ x, s l' x ≤ s l x) (x0 : B) (hlt : s l' x0 < s l x0) :
    VSuperior (contract (mkSpec n g s hg hs cap hcap)) l' l :=
  vSuperior_of_lt (s₀ := (0 : Fin 2)) (x := Sum.inr x0)
    (fun st b => by
      cases b with
      | inl _ => exact le_of_eq rfl
      | inr x => simpa using hle x)
    (by simpa [mkSpec] using hlt)

theorem not_vsup_of {l l' : Fin n} (hle : ∀ x, s l x ≤ s l' x) :
    ¬ VSuperior (contract (mkSpec n g s hg hs cap hcap)) l' l :=
  not_vSuperior_of_le fun st b => by
    cases b with
    | inl _ => exact le_of_eq rfl
    | inr x => simpa using hle x

theorem not_vpOn {M : Set (Fin n)} {l l' : Fin n} (hl' : l' ∈ M)
    (hv : VSuperior (contract (mkSpec n g s hg hs cap hcap)) l' l) (x0 : B) (hlt : s l' x0 < s l x0) :
    ¬ VPOn (contract (mkSpec n g s hg hs cap hcap)) M l := fun h =>
  (consents_iff (mkSpec n g s hg hs cap hcap) l 0 (Sum.inr x0)).1 (h l' hl' hv 0 (Sum.inr x0) (by simpa [mkSpec] using hlt))

theorem vpOn_of {M : Set (Fin n)} {l : Fin n}
    (h : ∀ l' ∈ M, ¬ VSuperior (contract (mkSpec n g s hg hs cap hcap)) l' l) :
    VPOn (contract (mkSpec n g s hg hs cap hcap)) M l :=
  fun l' hl' hv => (h l' hl' hv).elim

theorem expW_mk (l : Fin n) (x : B) :
    (contract (mkSpec n g s hg hs cap hcap)).expWelfare l (Sum.inr x) = 2 * (g l x - s l x) := by
  rw [expWelfare_inr, Fin.sum_univ_two]
  simp only [mkSpec]
  ring

theorem margin_mk (a b : Fin n) :
    margin (contract (mkSpec n g s hg hs cap hcap)) voters a b =
      ∑ x : B, (if 2 * (g b x - s b x) < 2 * (g a x - s a x) then (1 : ℝ) else 0) -
        ∑ x : B, (if 2 * (g a x - s a x) < 2 * (g b x - s b x) then (1 : ℝ) else 0) := by
  have hc : ∀ x : B, (contract (mkSpec n g s hg hs cap hcap)).chance (Sum.inr x) = 1 := fun x => by
    simp [mkSpec]
  unfold Contract.margin voters
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_map, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, expW_mk, hc]
  congr 1 <;> exact Finset.sum_congr rfl fun x _ => by split_ifs <;> rfl

theorem filterOr_all' {W' : World} {C : Contract W'} {S : Set C.Law} {P : C.Law → Prop} (h : ∀ l ∈ S, P l) :
    filterOr C S P = S := by
  ext l
  exact ⟨fun hl => hl.1, fun hl => ⟨hl, Or.inl (h l hl)⟩⟩

theorem filterOr_single {W' : World} {C : Contract W'} (l : C.Law) (P : C.Law → Prop) : filterOr C {l} P = {l} := by
  ext x
  refine ⟨fun hx => hx.1, fun hx => ⟨hx, ?_⟩⟩
  rw [Set.mem_singleton_iff] at hx
  subst hx
  by_cases h : P x
  · exact Or.inl h
  · exact Or.inr fun y hy => by rw [Set.mem_singleton_iff] at hy; subst hy; exact h

theorem cascadeOn_mk {t : ℝ} (ht : ∀ l x, t ≤ g l x - s l x) (ht0 : t ≤ 0) (M : Set (Fin n)) :
    cascadeOn (contract (mkSpec n g s hg hs cap hcap)) (instS _) t M =
      s1On (contract (mkSpec n g s hg hs cap hcap)) M := by
  ext l
  constructor
  · intro h
    exact h.1.1.1.1
  · intro h
    refine ⟨⟨⟨⟨h, Or.inl ?_⟩, Or.inr ?_⟩, Or.inl ?_⟩, Or.inl ?_⟩
    · exact fun b x hx _ => absurd trivial hx
    · intro l' _ hc
      obtain ⟨o', ho, -⟩ := hc.1 ()
      exact ho (Control.same_refl _ _)
    · exact fun _ _ _ _ _ _ => Iff.rfl
    · intro st b
      cases b with
      | inl _ => simpa using ht0
      | inr x => simpa [mkSpec] using ht l x

theorem f4On_mk (M : Set (Fin n)) :
    f4On (contract (mkSpec n g s hg hs cap hcap)) (instS _) M = s1In (contract (mkSpec n g s hg hs cap hcap)) M := by
  ext l
  constructor
  · intro h
    exact h.1.1.1
  · intro h
    refine ⟨⟨⟨h, Or.inl ?_⟩, Or.inr ?_⟩, Or.inl ?_⟩
    · exact fun b x hx _ => absurd trivial hx
    · intro l' _ hc
      obtain ⟨o', ho, -⟩ := hc.1 ()
      exact ho (Control.same_refl _ _)
    · exact fun _ _ _ _ _ _ => Iff.rfl

noncomputable def minW [Nonempty B] (g s : Fin n → B → ℝ) (l : Fin n) : ℝ :=
  min 0 (Finset.univ.inf' Finset.univ_nonempty fun x => g l x - s l x)

theorem worstPos_mk [Nonempty B] : WorstPos (contract (mkSpec n g s hg hs cap hcap)) (minW g s) := by
  refine ⟨fun l st b => ?_, fun l => ?_⟩
  · cases b with
    | inl i => simpa [minW] using min_le_left (0 : ℝ) _
    | inr x =>
      have e : (contract (mkSpec n g s hg hs cap hcap)).welfare l st (Sum.inr x) = g l x - s l x := by simp
      rw [e]
      exact (min_le_right _ _).trans (Finset.inf'_le (fun x => g l x - s l x) (Finset.mem_univ x))
  · by_cases h0 : 0 ≤ Finset.univ.inf' Finset.univ_nonempty fun x => g l x - s l x
    · refine ⟨0, Sum.inl 0, ?_⟩
      rw [welfare_inl, minW, min_eq_left h0]
    · obtain ⟨x, -, hx⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := B)) fun x => g l x - s l x
      refine ⟨0, Sum.inr x, ?_⟩
      have e : (contract (mkSpec n g s hg hs cap hcap)).welfare l 0 (Sum.inr x) = g l x - s l x := by simp
      rw [e, minW, min_eq_right (le_of_lt (not_le.1 h0)), hx]

theorem floorFix_idle [Nonempty B] {t : ℝ} (ht : ∀ l x, t ≤ g l x - s l x) (ht0 : t ≤ 0) (S' : Set (Fin n)) :
    floorFix (contract (mkSpec n g s hg hs cap hcap)) t (minW g s) S' = S' := by
  have hm : ∀ l, min (minW g s l) t = t := fun l =>
    min_eq_right (le_min ht0 (Finset.le_inf' _ _ fun x _ => ht l x))
  ext l
  exact ⟨fun h => h.1, fun h => ⟨h, fun y _ => by simp only [hm]; exact le_rfl⟩⟩

theorem s1On_zero (hs0 : ∀ l x, s l x = 0) (M : Set (Fin n)) :
    s1On (contract (mkSpec n g s hg hs cap hcap)) M = JustOn (contract (mkSpec n g s hg hs cap hcap)) M :=
  filterOr_all' fun _ _ => vpOn_of fun _ _ => not_vsup_of fun x => by rw [hs0, hs0]

theorem s1In_zero (hs0 : ∀ l x, s l x = 0) (M : Set (Fin n)) :
    s1In (contract (mkSpec n g s hg hs cap hcap)) M = JustOn (contract (mkSpec n g s hg hs cap hcap)) M :=
  filterOr_all' fun _ _ => vpOn_of fun _ _ => not_vsup_of fun x => by rw [hs0, hs0]

theorem choiceOn_mk {t : ℝ} (ht : ∀ l x, t ≤ g l x - s l x) (ht0 : t ≤ 0) (M : Set (Fin n)) :
    choiceOn (contract (mkSpec n g s hg hs cap hcap)) (instS _) t voters M =
      filterOr _ (s1On (contract (mkSpec n g s hg hs cap hcap)) M)
        (Unbeaten _ voters (s1On (contract (mkSpec n g s hg hs cap hcap)) M)) := by
  unfold choiceOn
  rw [cascadeOn_mk ht ht0]

theorem fixedOn_mk [Nonempty B] {t : ℝ} (ht : ∀ l x, t ≤ g l x - s l x) (ht0 : t ≤ 0) (M : Set (Fin n)) :
    fixedOn (contract (mkSpec n g s hg hs cap hcap)) (instS _) t (minW g s) voters M =
      step6Smith (Beats (contract (mkSpec n g s hg hs cap hcap)) voters)
        (s1In (contract (mkSpec n g s hg hs cap hcap)) M) := by
  unfold fixedOn
  rw [f4On_mk, floorFix_idle ht ht0]

theorem choiceOn_mk_subset {t : ℝ} (ht : ∀ l x, t ≤ g l x - s l x) (ht0 : t ≤ 0) (M : Set (Fin n)) :
    choiceOn (contract (mkSpec n g s hg hs cap hcap)) (instS _) t voters M ⊆ M := by
  rw [choiceOn_mk ht ht0]
  exact (filterOr_subset _ _).trans ((filterOr_subset _ _).trans (maxOn_subset _ _))

theorem choiceOn_mk_nonempty {t : ℝ} (ht : ∀ l x, t ≤ g l x - s l x) (ht0 : t ≤ 0) {M : Set (Fin n)}
    (hne : M.Nonempty) : (choiceOn (contract (mkSpec n g s hg hs cap hcap)) (instS _) t voters M).Nonempty := by
  rw [choiceOn_mk ht ht0]
  exact filterOr_nonempty _ (filterOr_nonempty _ (justOn_nonempty (Set.toFinite M) hne))

theorem fixedOn_mk_subset [Nonempty B] {t : ℝ} (ht : ∀ l x, t ≤ g l x - s l x) (ht0 : t ≤ 0) (M : Set (Fin n)) :
    fixedOn (contract (mkSpec n g s hg hs cap hcap)) (instS _) t (minW g s) voters M ⊆ M := by
  rw [fixedOn_mk ht ht0]
  exact (step6Smith_subset _ _).trans ((filterOr_subset _ _).trans (maxOn_subset _ _))

theorem step6Smith_single {W' : World} {C : Contract W'} (V : Finset W'.Being) (l : C.Law) :
    step6Smith (Beats C V) {l} = {l} := by
  have hm : maxOn (Beats C V) {l} = {l} := by
    ext x
    refine ⟨fun h => h.1, fun h => ⟨h, fun y hy => ?_⟩⟩
    rw [Set.mem_singleton_iff] at h hy
    rw [h, hy]
    exact beats_irrefl l
  rw [step6Smith_eq_of_unbeaten (by rw [hm]; exact Set.singleton_nonempty l), hm]

end Small

namespace M1

noncomputable def g : Fin 3 → Fin 2 → ℝ := ![![0, 5], ![1, 1], ![2, 1]]
noncomputable def s : Fin 3 → Fin 2 → ℝ := fun _ _ => 0

noncomputable abbrev S : Spec (Fin 2) :=
  mkSpec 3 g s (by intro l x; fin_cases l <;> fin_cases x <;> norm_num [g]) (fun _ _ => le_rfl) 10
    (by intro l; fin_cases l <;> norm_num [g, Fin.sum_univ_two])

theorem ht : ∀ l x, (-10 : ℝ) ≤ g l x - s l x := by
  intro l x; fin_cases l <;> fin_cases x <;> norm_num [g, s]

theorem sup21 : (contract S).Superior (2 : Fin 3) (1 : Fin 3) :=
  sup_of_all (fun φ hφ => by
      norm_num [Fin.sum_univ_two, g, s]
      linarith [hφ.1 (show (1 : ℝ) ≤ 2 by norm_num)])
    chooser_id (by norm_num [Fin.sum_univ_two, g, s])

theorem sup_iff (a b : Fin 3) : (contract S).Superior a b ↔ (a = 2 ∧ b = 1) := by
  constructor
  · intro h
    fin_cases a <;> fin_cases b
    · exact absurd h (superior_irrefl _)
    · exact absurd h (not_sup (l := 1) (l' := 0) (chooser_min (1)) (by norm_num [Fin.sum_univ_two, g, s, min_def]))
    · exact absurd h (not_sup (l := 2) (l' := 0) (chooser_min (1)) (by norm_num [Fin.sum_univ_two, g, s, min_def]))
    · exact absurd h (not_sup (l := 0) (l' := 1) chooser_id (by norm_num [Fin.sum_univ_two, g, s]))
    · exact absurd h (superior_irrefl _)
    · exact absurd h (superior_asymm sup21)
    · exact absurd h (not_sup (l := 0) (l' := 2) chooser_id (by norm_num [Fin.sum_univ_two, g, s]))
    · exact ⟨rfl, rfl⟩
    · exact absurd h (superior_irrefl _)
  · rintro ⟨rfl, rfl⟩
    exact sup21
theorem margin_S (a b : Fin 3) : margin (contract S) voters a b =
    ∑ x : Fin 2, (if 2 * (g b x - s b x) < 2 * (g a x - s a x) then (1 : ℝ) else 0) -
      ∑ x : Fin 2, (if 2 * (g a x - s a x) < 2 * (g b x - s b x) then (1 : ℝ) else 0) :=
  margin_mk a b

theorem choice_S (M : Set (Fin 3)) : choiceOn (contract S) (instS S) (-10) voters M =
    filterOr (contract S) (s1On (contract S) M) (Unbeaten (contract S) voters (s1On (contract S) M)) :=
  choiceOn_mk ht (by norm_num) M

theorem fixed_S (M : Set (Fin 3)) : fixedOn (contract S) (instS S) (-10) (minW g s) voters M =
    step6Smith (Beats (contract S) voters) (s1In (contract S) M) :=
  fixedOn_mk ht (by norm_num) M

theorem choice_sub (M : Set (Fin 3)) : choiceOn (contract S) (instS S) (-10) voters M ⊆ M :=
  choiceOn_mk_subset ht (by norm_num) M

theorem fixed_sub (M : Set (Fin 3)) : fixedOn (contract S) (instS S) (-10) (minW g s) voters M ⊆ M :=
  fixedOn_mk_subset ht (by norm_num) M

theorem hs0 : ∀ l x, s l x = 0 := fun _ _ => rfl

theorem s1On_S (M : Set (Fin 3)) : s1On (contract S) M = JustOn (contract S) M := s1On_zero hs0 M
theorem s1In_S (M : Set (Fin 3)) : s1In (contract S) M = JustOn (contract S) M := s1In_zero hs0 M

theorem margin_pos (a b : Fin 3) : 0 < margin (contract S) voters a b ↔ (a = 2 ∧ b = 1) := by
  fin_cases a <;> fin_cases b <;> rw [margin_S] <;> simp only [Fin.sum_univ_two] <;> norm_num [g, s]

theorem choice_01 : choiceOn (contract S) (instS S) (-10) voters ({0, 1} : Set (Fin 3)) = {0, 1} := by
  rw [choice_S, s1On_S]
  ext l
  fin_cases l <;> simp [Contract.filterOr, JustOn, maxOn, Unbeaten, sup_iff, margin_pos]

theorem choice_univ : choiceOn (contract S) (instS S) (-10) voters (Set.univ : Set (Fin 3)) = {0, 2} := by
  rw [choice_S, s1On_S]
  ext l
  fin_cases l <;> simp [Contract.filterOr, JustOn, maxOn, Unbeaten, sup_iff, margin_pos]

theorem not_beta : ¬ SenBeta (choiceOn (contract S) (instS S) (-10) voters) := by
  intro h
  have := h ({0, 1} : Set (Fin 3)) Set.univ (Set.toFinite _) (Set.subset_univ _) 0 (by rw [choice_01]; simp) 1
    (by rw [choice_01]; simp) (by rw [choice_univ]; simp)
  rw [choice_univ] at this
  simp at this

theorem not_warp : ¬ WARP (choiceOn (contract S) (instS S) (-10) voters) := fun h =>
  not_beta (beta_of_warp h fun M => choice_sub M)

end M1

namespace CE1

noncomputable def g : Fin 3 → Fin 3 → ℝ := ![![6, 0, 6], ![0, 4, 0], ![0, 0, 0]]
noncomputable def s : Fin 3 → Fin 3 → ℝ := ![![1, 1, 1], ![0, 1, 0], ![0, 0, 0]]

noncomputable abbrev S : Spec (Fin 3) :=
  mkSpec 3 g s (by intro l x; fin_cases l <;> fin_cases x <;> norm_num [g])
    (by intro l x; fin_cases l <;> fin_cases x <;> norm_num [s]) 20
    (by intro l; fin_cases l <;> norm_num [g, Fin.sum_univ_three])

theorem ht : ∀ l x, (-10 : ℝ) ≤ g l x - s l x := by
  intro l x; fin_cases l <;> fin_cases x <;> norm_num [g, s]

theorem sup12 : (contract S).Superior (1 : Fin 3) (2 : Fin 3) :=
  sup_of_all (fun φ hφ => by
      norm_num [Fin.sum_univ_three, g, s]
      linarith [hφ.1 (show (0 : ℝ) ≤ 3 by norm_num)])
    chooser_id (by norm_num [Fin.sum_univ_three, g, s])

theorem sup_iff (a b : Fin 3) : (contract S).Superior a b ↔ (a = 1 ∧ b = 2) := by
  constructor
  · intro h
    fin_cases a <;> fin_cases b
    · exact absurd h (superior_irrefl _)
    · exact absurd h (not_sup (l := 1) (l' := 0) (chooser_min (0)) (by norm_num [Fin.sum_univ_three, g, s, min_def]))
    · exact absurd h (not_sup (l := 2) (l' := 0) (chooser_min (0)) (by norm_num [Fin.sum_univ_three, g, s, min_def]))
    · exact absurd h (not_sup (l := 0) (l' := 1) chooser_id (by norm_num [Fin.sum_univ_three, g, s]))
    · exact absurd h (superior_irrefl _)
    · exact ⟨rfl, rfl⟩
    · exact absurd h (not_sup (l := 0) (l' := 2) chooser_id (by norm_num [Fin.sum_univ_three, g, s]))
    · exact absurd h (superior_asymm sup12)
    · exact absurd h (superior_irrefl _)
  · rintro ⟨rfl, rfl⟩
    exact sup12
theorem margin_S (a b : Fin 3) : margin (contract S) voters a b =
    ∑ x : Fin 3, (if 2 * (g b x - s b x) < 2 * (g a x - s a x) then (1 : ℝ) else 0) -
      ∑ x : Fin 3, (if 2 * (g a x - s a x) < 2 * (g b x - s b x) then (1 : ℝ) else 0) :=
  margin_mk a b

theorem choice_S (M : Set (Fin 3)) : choiceOn (contract S) (instS S) (-10) voters M =
    filterOr (contract S) (s1On (contract S) M) (Unbeaten (contract S) voters (s1On (contract S) M)) :=
  choiceOn_mk ht (by norm_num) M

theorem fixed_S (M : Set (Fin 3)) : fixedOn (contract S) (instS S) (-10) (minW g s) voters M =
    step6Smith (Beats (contract S) voters) (s1In (contract S) M) :=
  fixedOn_mk ht (by norm_num) M

theorem choice_sub (M : Set (Fin 3)) : choiceOn (contract S) (instS S) (-10) voters M ⊆ M :=
  choiceOn_mk_subset ht (by norm_num) M

theorem fixed_sub (M : Set (Fin 3)) : fixedOn (contract S) (instS S) (-10) (minW g s) voters M ⊆ M :=
  fixedOn_mk_subset ht (by norm_num) M

theorem margin_pos (a b : Fin 3) :
    0 < margin (contract S) voters a b ↔ ((a = 0 ∧ b ≠ 0) ∨ (a = 1 ∧ b = 2)) := by
  fin_cases a <;> fin_cases b <;> rw [margin_S] <;> simp only [Fin.sum_univ_three] <;> norm_num [g, s]

theorem vsup10 : VSuperior (contract S) (1 : Fin 3) (0 : Fin 3) :=
  vsup_of (by intro x; fin_cases x <;> norm_num [s]) 0 (by norm_num [s])
theorem vsup21 : VSuperior (contract S) (2 : Fin 3) (1 : Fin 3) :=
  vsup_of (by intro x; fin_cases x <;> norm_num [s]) 1 (by norm_num [s])
theorem nvsup01 : ¬ VSuperior (contract S) (0 : Fin 3) (1 : Fin 3) :=
  not_vsup_of (by intro x; fin_cases x <;> norm_num [s])

theorem J_ab : JustOn (contract S) ({0, 1} : Set (Fin 3)) = {0, 1} := by
  ext l; fin_cases l <;> simp [JustOn, maxOn, sup_iff]
theorem J_univ : JustOn (contract S) (Set.univ : Set (Fin 3)) = {0, 1} := by
  ext l; fin_cases l <;> simp [JustOn, maxOn, sup_iff]
theorem J_bd : JustOn (contract S) ({1, 2} : Set (Fin 3)) = {1} := by
  ext l; fin_cases l <;> simp [JustOn, maxOn, sup_iff]
theorem J_d : JustOn (contract S) ({2} : Set (Fin 3)) = {2} := by
  ext l; fin_cases l <;> simp [JustOn, maxOn, sup_iff]

theorem step1_ab : filterOr (contract S) ({0, 1} : Set (Fin 3)) (VPOn (contract S) {0, 1}) = {1} := by
  have hb : VPOn (contract S) ({0, 1} : Set (Fin 3)) 1 := vpOn_of fun l' hl' => by
    rcases hl' with rfl | rfl
    · exact nvsup01
    · exact vSuperior_irrefl _
  have ha : ¬ VPOn (contract S) ({0, 1} : Set (Fin 3)) 0 := not_vpOn (by simp) vsup10 0 (by norm_num [s])
  rw [filterOr_eq_fallback, fallback_eq_of_exists ⟨1, by simp, hb⟩]
  ext l
  fin_cases l
  · simp [ha]
  · simp [hb]
  · simp

theorem s1_ab : s1On (contract S) ({0, 1} : Set (Fin 3)) = {1} := by
  unfold s1On; rw [J_ab]; exact step1_ab

theorem s1_univ : s1On (contract S) (Set.univ : Set (Fin 3)) = {0, 1} := by
  unfold s1On
  rw [J_univ, filterOr_eq_fallback, fallback_eq_of_not]
  rintro ⟨l, hl, hv⟩
  rcases hl with rfl | rfl
  · exact not_vpOn (Set.mem_univ _) vsup10 0 (by norm_num [s]) hv
  · exact not_vpOn (Set.mem_univ _) vsup21 1 (by norm_num [s]) hv

theorem s1_bd : s1On (contract S) ({1, 2} : Set (Fin 3)) = {1} := by
  unfold s1On; rw [J_bd]; exact filterOr_single _ _
theorem s1_d : s1On (contract S) ({2} : Set (Fin 3)) = {2} := by
  unfold s1On; rw [J_d]; exact filterOr_single _ _

theorem choice_univ : choiceOn (contract S) (instS S) (-10) voters (Set.univ : Set (Fin 3)) = {0} := by
  rw [choice_S, s1_univ]
  ext l
  fin_cases l <;> simp [Contract.filterOr, Unbeaten, margin_pos]

theorem choice_ab : choiceOn (contract S) (instS S) (-10) voters ({0, 1} : Set (Fin 3)) = {1} := by
  rw [choice_S, s1_ab]; exact filterOr_single _ _
theorem choice_bd : choiceOn (contract S) (instS S) (-10) voters ({1, 2} : Set (Fin 3)) = {1} := by
  rw [choice_S, s1_bd]; exact filterOr_single _ _
theorem choice_d : choiceOn (contract S) (instS S) (-10) voters ({2} : Set (Fin 3)) = {2} := by
  rw [choice_S, s1_d]; exact filterOr_single _ _

theorem d_rejected : (2 : Fin 3) ∉ JustOn (contract S) Set.univ := by rw [J_univ]; simp

theorem not_alpha : ¬ SenAlpha (choiceOn (contract S) (instS S) (-10) voters) := by
  intro h
  have := h ({0, 1} : Set (Fin 3)) Set.univ (Set.toFinite _) (Set.subset_univ _) 0 (by simp)
    (by rw [choice_univ]; simp)
  rw [choice_ab] at this
  simp at this

theorem not_outcast : ¬ Outcast (choiceOn (contract S) (instS S) (-10) voters) := by
  intro h
  have := h ({0, 1} : Set (Fin 3)) Set.univ (Set.toFinite _) (Set.subset_univ _) (by rw [choice_univ]; simp)
  rw [choice_ab, choice_univ] at this
  have h1 : (1 : Fin 3) ∈ ({0} : Set (Fin 3)) := this ▸ rfl
  simp at h1

theorem not_pathIndep : ¬ PathIndep (choiceOn (contract S) (instS S) (-10) voters) := by
  intro h
  have := h ({0, 1} : Set (Fin 3)) {2} (Set.toFinite _) (Set.toFinite _)
  have hu : ({0, 1} ∪ {2} : Set (Fin 3)) = Set.univ := by
    ext l; fin_cases l <;> simp
  have hv : ({1} ∪ {2} : Set (Fin 3)) = {1, 2} := by
    ext l; fin_cases l <;> simp
  rw [hu, choice_univ, choice_ab, choice_d, hv, choice_bd] at this
  have h1 : (0 : Fin 3) ∈ ({1} : Set (Fin 3)) := this ▸ rfl
  simp at h1

theorem fixed_univ :
    fixedOn (contract S) (instS S) (-10) (minW g s) voters (Set.univ : Set (Fin 3)) = {1} := by
  rw [fixed_S]
  unfold s1In
  rw [J_univ, step1_ab]
  exact step6Smith_single _ _

theorem fixed_ab :
    fixedOn (contract S) (instS S) (-10) (minW g s) voters ({0, 1} : Set (Fin 3)) = {1} := by
  rw [fixed_S]
  unfold s1In
  rw [J_ab, step1_ab]
  exact step6Smith_single _ _

end CE1

namespace CE2

noncomputable def g : Fin 3 → Fin 2 → ℝ := ![![0, 4], ![3, 1], ![1, 0]]
noncomputable def s : Fin 3 → Fin 2 → ℝ := ![![2, 1], ![3, 1], ![0, 1]]

noncomputable abbrev S : Spec (Fin 2) :=
  mkSpec 3 g s (by intro l x; fin_cases l <;> fin_cases x <;> norm_num [g])
    (by intro l x; fin_cases l <;> fin_cases x <;> norm_num [s]) 10
    (by intro l; fin_cases l <;> norm_num [g, Fin.sum_univ_two])

theorem ht : ∀ l x, (-10 : ℝ) ≤ g l x - s l x := by
  intro l x; fin_cases l <;> fin_cases x <;> norm_num [g, s]

theorem sup12 : (contract S).Superior (1 : Fin 3) (2 : Fin 3) := by
  refine sup_of_all (fun φ hφ => ?_) (chooser_min 0) (by norm_num [Fin.sum_univ_two, g, s, min_def])
  have hc := hφ.2.2 (Set.mem_univ (1 : ℝ)) (Set.mem_univ (-1 : ℝ)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hc
  norm_num at hc
  norm_num [Fin.sum_univ_two, g, s]
  linarith

theorem sup_iff (a b : Fin 3) : (contract S).Superior a b ↔ (a = 1 ∧ b = 2) := by
  constructor
  · intro h
    fin_cases a <;> fin_cases b
    · exact absurd h (superior_irrefl _)
    · exact absurd h (not_sup (l := 1) (l' := 0) (chooser_min (0)) (by norm_num [Fin.sum_univ_two, g, s, min_def]))
    · exact absurd h (not_sup (l := 2) (l' := 0) (chooser_min (-1)) (by norm_num [Fin.sum_univ_two, g, s, min_def]))
    · exact absurd h (not_sup (l := 0) (l' := 1) chooser_id (by norm_num [Fin.sum_univ_two, g, s]))
    · exact absurd h (superior_irrefl _)
    · exact ⟨rfl, rfl⟩
    · exact absurd h (not_sup (l := 0) (l' := 2) chooser_id (by norm_num [Fin.sum_univ_two, g, s]))
    · exact absurd h (superior_asymm sup12)
    · exact absurd h (superior_irrefl _)
  · rintro ⟨rfl, rfl⟩
    exact sup12
theorem margin_S (a b : Fin 3) : margin (contract S) voters a b =
    ∑ x : Fin 2, (if 2 * (g b x - s b x) < 2 * (g a x - s a x) then (1 : ℝ) else 0) -
      ∑ x : Fin 2, (if 2 * (g a x - s a x) < 2 * (g b x - s b x) then (1 : ℝ) else 0) :=
  margin_mk a b

theorem choice_S (M : Set (Fin 3)) : choiceOn (contract S) (instS S) (-10) voters M =
    filterOr (contract S) (s1On (contract S) M) (Unbeaten (contract S) voters (s1On (contract S) M)) :=
  choiceOn_mk ht (by norm_num) M

theorem fixed_S (M : Set (Fin 3)) : fixedOn (contract S) (instS S) (-10) (minW g s) voters M =
    step6Smith (Beats (contract S) voters) (s1In (contract S) M) :=
  fixedOn_mk ht (by norm_num) M

theorem choice_sub (M : Set (Fin 3)) : choiceOn (contract S) (instS S) (-10) voters M ⊆ M :=
  choiceOn_mk_subset ht (by norm_num) M

theorem fixed_sub (M : Set (Fin 3)) : fixedOn (contract S) (instS S) (-10) (minW g s) voters M ⊆ M :=
  fixedOn_mk_subset ht (by norm_num) M

theorem vsup20 : VSuperior (contract S) (2 : Fin 3) (0 : Fin 3) :=
  vsup_of (by intro x; fin_cases x <;> norm_num [s]) 0 (by norm_num [s])
theorem vsup01 : VSuperior (contract S) (0 : Fin 3) (1 : Fin 3) :=
  vsup_of (by intro x; fin_cases x <;> norm_num [s]) 0 (by norm_num [s])
theorem nvsup02 : ¬ VSuperior (contract S) (0 : Fin 3) (2 : Fin 3) :=
  not_vsup_of (by intro x; fin_cases x <;> norm_num [s])
theorem nvsup10 : ¬ VSuperior (contract S) (1 : Fin 3) (0 : Fin 3) :=
  not_vsup_of (by intro x; fin_cases x <;> norm_num [s])

theorem J01 : JustOn (contract S) ({0, 1} : Set (Fin 3)) = {0, 1} := by
  ext l; fin_cases l <;> simp [JustOn, maxOn, sup_iff]
theorem J12 : JustOn (contract S) ({1, 2} : Set (Fin 3)) = {1} := by
  ext l; fin_cases l <;> simp [JustOn, maxOn, sup_iff]
theorem J20 : JustOn (contract S) ({2, 0} : Set (Fin 3)) = {2, 0} := by
  ext l; fin_cases l <;> simp [JustOn, maxOn, sup_iff]

theorem step1_01 : filterOr (contract S) ({0, 1} : Set (Fin 3)) (VPOn (contract S) {0, 1}) = {0} := by
  have h0 : VPOn (contract S) ({0, 1} : Set (Fin 3)) 0 := vpOn_of fun l' hl' => by
    rcases hl' with rfl | rfl
    · exact vSuperior_irrefl _
    · exact nvsup10
  have h1 : ¬ VPOn (contract S) ({0, 1} : Set (Fin 3)) 1 := not_vpOn (by simp) vsup01 0 (by norm_num [s])
  rw [filterOr_eq_fallback, fallback_eq_of_exists ⟨0, by simp, h0⟩]
  ext l
  fin_cases l
  · simp [h0]
  · simp [h1]
  · simp

theorem step1_20 : filterOr (contract S) ({2, 0} : Set (Fin 3)) (VPOn (contract S) {2, 0}) = {2} := by
  have h2 : VPOn (contract S) ({2, 0} : Set (Fin 3)) 2 := vpOn_of fun l' hl' => by
    rcases hl' with rfl | rfl
    · exact vSuperior_irrefl _
    · exact nvsup02
  have h0 : ¬ VPOn (contract S) ({2, 0} : Set (Fin 3)) 0 := not_vpOn (by simp) vsup20 0 (by norm_num [s])
  rw [filterOr_eq_fallback, fallback_eq_of_exists ⟨2, by simp, h2⟩]
  ext l
  fin_cases l
  · simp [h0]
  · simp
  · simp [h2]

theorem choice_01 : choiceOn (contract S) (instS S) (-10) voters ({0, 1} : Set (Fin 3)) = {0} := by
  rw [choice_S]; unfold s1On; rw [J01, step1_01]; exact filterOr_single _ _
theorem choice_12 : choiceOn (contract S) (instS S) (-10) voters ({1, 2} : Set (Fin 3)) = {1} := by
  rw [choice_S]; unfold s1On; rw [J12, filterOr_single]; exact filterOr_single _ _
theorem choice_20 : choiceOn (contract S) (instS S) (-10) voters ({2, 0} : Set (Fin 3)) = {2} := by
  rw [choice_S]; unfold s1On; rw [J20, step1_20]; exact filterOr_single _ _

theorem not_alpha : ¬ SenAlpha (choiceOn (contract S) (instS S) (-10) voters) :=
  not_alpha_of_binary_cycle choice_01 choice_12 choice_20 (choice_sub _)
    (choiceOn_mk_nonempty ht (by norm_num) (Set.insert_nonempty _ _) : (choiceOn (contract S) (instS S) (-10) voters ({0, 1, 2} : Set (Fin 3))).Nonempty) (by decide) (by decide) (by decide)

theorem not_rationalizable : ¬ Rationalizable (choiceOn (contract S) (instS S) (-10) voters) :=
  fun h => not_alpha (alpha_of_warp (warp_of_rationalizable h))

theorem fixed_01 :
    fixedOn (contract S) (instS S) (-10) (minW g s) voters ({0, 1} : Set (Fin 3)) = {0} := by
  rw [fixed_S]; unfold s1In; rw [J01, step1_01]; exact step6Smith_single _ _
theorem fixed_12 :
    fixedOn (contract S) (instS S) (-10) (minW g s) voters ({1, 2} : Set (Fin 3)) = {1} := by
  rw [fixed_S]; unfold s1In; rw [J12, filterOr_single]; exact step6Smith_single _ _
theorem fixed_20 :
    fixedOn (contract S) (instS S) (-10) (minW g s) voters ({2, 0} : Set (Fin 3)) = {2} := by
  rw [fixed_S]; unfold s1In; rw [J20, step1_20]; exact step6Smith_single _ _

theorem not_alpha_fixed : ¬ SenAlpha (fixedOn (contract S) (instS S) (-10) (minW g s) voters) :=
  not_alpha_of_binary_cycle fixed_01 fixed_12 fixed_20 (fixed_sub _)
    (fixedOn_nonempty _ _ _ _ (Set.toFinite _) (Set.insert_nonempty _ _)) (by decide) (by decide) (by decide)

end CE2

namespace CE3

noncomputable def g : Fin 4 → Fin 3 → ℝ := ![![3, 2, 1], ![1, 3, 2], ![2, 1, 3], ![0, 0, 7]]
noncomputable def s : Fin 4 → Fin 3 → ℝ := fun _ _ => 0

noncomputable abbrev S : Spec (Fin 3) :=
  mkSpec 4 g s (by intro l x; fin_cases l <;> fin_cases x <;> norm_num [g]) (fun _ _ => le_rfl) 10
    (by intro l; fin_cases l <;> norm_num [g, Fin.sum_univ_three])

theorem ht : ∀ l x, (-10 : ℝ) ≤ g l x - s l x := by
  intro l x; fin_cases l <;> fin_cases x <;> norm_num [g, s]

theorem margin_S (a b : Fin 4) : margin (contract S) voters a b =
    ∑ x : Fin 3, (if 2 * (g b x - s b x) < 2 * (g a x - s a x) then (1 : ℝ) else 0) -
      ∑ x : Fin 3, (if 2 * (g a x - s a x) < 2 * (g b x - s b x) then (1 : ℝ) else 0) :=
  margin_mk a b

theorem choice_S (M : Set (Fin 4)) : choiceOn (contract S) (instS S) (-10) voters M =
    filterOr (contract S) (s1On (contract S) M) (Unbeaten (contract S) voters (s1On (contract S) M)) :=
  choiceOn_mk ht (by norm_num) M

theorem fixed_S (M : Set (Fin 4)) : fixedOn (contract S) (instS S) (-10) (minW g s) voters M =
    step6Smith (Beats (contract S) voters) (s1In (contract S) M) :=
  fixedOn_mk ht (by norm_num) M

theorem choice_sub (M : Set (Fin 4)) : choiceOn (contract S) (instS S) (-10) voters M ⊆ M :=
  choiceOn_mk_subset ht (by norm_num) M

theorem fixed_sub (M : Set (Fin 4)) : fixedOn (contract S) (instS S) (-10) (minW g s) voters M ⊆ M :=
  fixedOn_mk_subset ht (by norm_num) M

theorem hs0 : ∀ l x, s l x = 0 := fun _ _ => rfl

theorem s1On_S (M : Set (Fin 4)) : s1On (contract S) M = JustOn (contract S) M := s1On_zero hs0 M
theorem s1In_S (M : Set (Fin 4)) : s1In (contract S) M = JustOn (contract S) M := s1In_zero hs0 M

theorem no_sup (a b : Fin 4) : ¬ (contract S).Superior a b := by
  fin_cases a <;> fin_cases b
  · exact superior_irrefl _
  · exact not_sup_of_eq (l := 1) (l' := 0) fun φ => by norm_num [Fin.sum_univ_three, g, s] <;> ring
  · exact not_sup_of_eq (l := 2) (l' := 0) fun φ => by norm_num [Fin.sum_univ_three, g, s] <;> ring
  · exact not_sup (l := 3) (l' := 0) chooser_id (by norm_num [Fin.sum_univ_three, g, s])
  · exact not_sup_of_eq (l := 0) (l' := 1) fun φ => by norm_num [Fin.sum_univ_three, g, s] <;> ring
  · exact superior_irrefl _
  · exact not_sup_of_eq (l := 2) (l' := 1) fun φ => by norm_num [Fin.sum_univ_three, g, s] <;> ring
  · exact not_sup (l := 3) (l' := 1) chooser_id (by norm_num [Fin.sum_univ_three, g, s])
  · exact not_sup_of_eq (l := 0) (l' := 2) fun φ => by norm_num [Fin.sum_univ_three, g, s] <;> ring
  · exact not_sup_of_eq (l := 1) (l' := 2) fun φ => by norm_num [Fin.sum_univ_three, g, s] <;> ring
  · exact superior_irrefl _
  · exact not_sup (l := 3) (l' := 2) chooser_id (by norm_num [Fin.sum_univ_three, g, s])
  · exact not_sup (l := 0) (l' := 3) (chooser_min 1) (by norm_num [Fin.sum_univ_three, g, s, min_def])
  · exact not_sup (l := 1) (l' := 3) (chooser_min 1) (by norm_num [Fin.sum_univ_three, g, s, min_def])
  · exact not_sup (l := 2) (l' := 3) (chooser_min 1) (by norm_num [Fin.sum_univ_three, g, s, min_def])
  · exact superior_irrefl _

theorem J_eq (M : Set (Fin 4)) : JustOn (contract S) M = M := by
  ext l
  exact ⟨fun h => h.1, fun h => ⟨h, fun y _ => no_sup y l⟩⟩

theorem margin_pos (a b : Fin 4) : 0 < margin (contract S) voters a b ↔
    ((a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨ (a ≠ 3 ∧ b = 3)) := by
  fin_cases a <;> fin_cases b <;> rw [margin_S] <;> simp only [Fin.sum_univ_three] <;> norm_num [g, s]

theorem loser : ∀ l : Fin 4, l ≠ 3 → Beats (contract S) voters l 3 := by
  intro l hl
  unfold Beats
  rw [margin_pos]
  exact Or.inr (Or.inr (Or.inr ⟨hl, rfl⟩))

theorem choice_univ : choiceOn (contract S) (instS S) (-10) voters (Set.univ : Set (Fin 4)) = Set.univ := by
  rw [choice_S, s1On_S, J_eq, filterOr_eq_fallback, fallback_eq_of_not]
  rintro ⟨l, -, hu⟩
  fin_cases l
  · exact hu 1 (Set.mem_univ _) ((margin_pos _ _).2 (by simp))
  · exact hu 2 (Set.mem_univ _) ((margin_pos _ _).2 (by simp))
  · exact hu 0 (Set.mem_univ _) ((margin_pos _ _).2 (by simp))
  · exact hu 0 (Set.mem_univ _) ((margin_pos _ _).2 (by simp))

theorem choice_AD : choiceOn (contract S) (instS S) (-10) voters ({0, 3} : Set (Fin 4)) = {0} := by
  rw [choice_S, s1On_S, J_eq]
  ext l
  fin_cases l <;> simp [Contract.filterOr, Unbeaten, margin_pos]

theorem loser_kept : (3 : Fin 4) ∈ choiceOn (contract S) (instS S) (-10) voters Set.univ := by
  rw [choice_univ]; exact Set.mem_univ _

theorem not_alpha : ¬ SenAlpha (choiceOn (contract S) (instS S) (-10) voters) := by
  intro h
  have := h ({0, 3} : Set (Fin 4)) Set.univ (Set.toFinite _) (Set.subset_univ _) 3 (by simp) loser_kept
  rw [choice_AD] at this
  simp at this

theorem wk02 : wk (Beats (contract S) voters) (Set.univ : Set (Fin 4)) 0 2 :=
  ⟨trivial, trivial, fun h => by unfold Beats at h; rw [margin_pos] at h; simp at h⟩
theorem wk21 : wk (Beats (contract S) voters) (Set.univ : Set (Fin 4)) 2 1 :=
  ⟨trivial, trivial, fun h => by unfold Beats at h; rw [margin_pos] at h; simp at h⟩
theorem wk10 : wk (Beats (contract S) voters) (Set.univ : Set (Fin 4)) 1 0 :=
  ⟨trivial, trivial, fun h => by unfold Beats at h; rw [margin_pos] at h; simp at h⟩
theorem wk3 (l : Fin 4) : wk (Beats (contract S) voters) (Set.univ : Set (Fin 4)) l 3 :=
  ⟨trivial, trivial, fun h => by unfold Beats at h; rw [margin_pos] at h; simp at h⟩

theorem maxOn_univ : maxOn (Beats (contract S) voters) (Set.univ : Set (Fin 4)) = ∅ := by
  ext l
  simp only [Set.mem_empty_iff_false, iff_false]
  intro h
  fin_cases l
  · exact h.2 1 (Set.mem_univ _) ((margin_pos _ _).2 (by simp))
  · exact h.2 2 (Set.mem_univ _) ((margin_pos _ _).2 (by simp))
  · exact h.2 0 (Set.mem_univ _) ((margin_pos _ _).2 (by simp))
  · exact h.2 0 (Set.mem_univ _) ((margin_pos _ _).2 (by simp))

open Relation in

theorem fixed_univ :
    fixedOn (contract S) (instS S) (-10) (minW g s) voters (Set.univ : Set (Fin 4)) = {0, 1, 2} := by
  rw [fixed_S, s1In_S, J_eq]
  have r0 : ∀ y, ReflTransGen (wk (Beats (contract S) voters) Set.univ) (0 : Fin 4) y := by
    intro y; fin_cases y
    · exact ReflTransGen.refl
    · exact (ReflTransGen.single wk02).tail wk21
    · exact ReflTransGen.single wk02
    · exact ReflTransGen.single (wk3 0)
  have r1 : ∀ y, ReflTransGen (wk (Beats (contract S) voters) Set.univ) (1 : Fin 4) y := by
    intro y; fin_cases y
    · exact ReflTransGen.single wk10
    · exact ReflTransGen.refl
    · exact (ReflTransGen.single wk10).tail wk02
    · exact ReflTransGen.single (wk3 1)
  have r2 : ∀ y, ReflTransGen (wk (Beats (contract S) voters) Set.univ) (2 : Fin 4) y := by
    intro y; fin_cases y
    · exact (ReflTransGen.single wk21).tail wk10
    · exact ReflTransGen.single wk21
    · exact ReflTransGen.refl
    · exact ReflTransGen.single (wk3 2)
  ext l
  constructor
  · intro hl
    fin_cases l
    · simp
    · simp
    · simp
    · exact absurd hl (step6Smith_not_loser (fun y _ hy => loser y hy) (Set.mem_univ (0 : Fin 4)) (by decide))
  · intro hl
    refine Or.inr ⟨⟨Set.mem_univ _, fun y _ => ?_⟩, maxOn_univ⟩
    rcases hl with rfl | rfl | rfl
    · exact r0 y
    · exact r1 y
    · exact r2 y

theorem fixed_AB :
    fixedOn (contract S) (instS S) (-10) (minW g s) voters ({0, 1} : Set (Fin 4)) = {1} := by
  rw [fixed_S, s1In_S, J_eq]
  have hm : maxOn (Beats (contract S) voters) ({0, 1} : Set (Fin 4)) = {1} := by
    ext l; fin_cases l <;> simp [maxOn, Beats, margin_pos]
  rw [step6Smith_eq_of_unbeaten (by rw [hm]; exact Set.singleton_nonempty _), hm]

theorem not_alpha_fixed : ¬ SenAlpha (fixedOn (contract S) (instS S) (-10) (minW g s) voters) := by
  intro h
  have := h ({0, 1} : Set (Fin 4)) Set.univ (Set.toFinite _) (Set.subset_univ _) 0 (by simp)
    (by rw [fixed_univ]; simp)
  rw [fixed_AB] at this
  simp at this

end CE3

namespace X3

noncomputable def g : Fin 3 → Fin 3 → ℝ := ![![3, 0, 9], ![4, 4, 0], ![2, 4, 2]]
noncomputable def s : Fin 3 → Fin 3 → ℝ := fun _ _ => 0

noncomputable abbrev S : Spec (Fin 3) :=
  mkSpec 3 g s (by intro l x; fin_cases l <;> fin_cases x <;> norm_num [g]) (fun _ _ => le_rfl) 12
    (by intro l; fin_cases l <;> norm_num [g, Fin.sum_univ_three])

theorem ht : ∀ l x, (-10 : ℝ) ≤ g l x - s l x := by
  intro l x; fin_cases l <;> fin_cases x <;> norm_num [g, s]

theorem sup21 : (contract S).Superior (2 : Fin 3) (1 : Fin 3) := by
  refine sup_of_all (fun φ hφ => ?_) (chooser_min 2) (by norm_num [Fin.sum_univ_three, g, s, min_def])
  have hc := hφ.2.2 (Set.mem_univ (4 : ℝ)) (Set.mem_univ (0 : ℝ)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hc
  norm_num at hc
  norm_num [Fin.sum_univ_three, g, s]
  linarith

theorem sup_iff (a b : Fin 3) : (contract S).Superior a b ↔ (a = 2 ∧ b = 1) := by
  constructor
  · intro h
    fin_cases a <;> fin_cases b
    · exact absurd h (superior_irrefl _)
    · exact absurd h (not_sup (l := 1) (l' := 0) (chooser_min (4)) (by norm_num [Fin.sum_univ_three, g, s, min_def]))
    · exact absurd h (not_sup (l := 2) (l' := 0) (chooser_min (2)) (by norm_num [Fin.sum_univ_three, g, s, min_def]))
    · exact absurd h (not_sup (l := 0) (l' := 1) chooser_id (by norm_num [Fin.sum_univ_three, g, s]))
    · exact absurd h (superior_irrefl _)
    · exact absurd h (superior_asymm sup21)
    · exact absurd h (not_sup (l := 0) (l' := 2) chooser_id (by norm_num [Fin.sum_univ_three, g, s]))
    · exact ⟨rfl, rfl⟩
    · exact absurd h (superior_irrefl _)
  · rintro ⟨rfl, rfl⟩
    exact sup21
theorem margin_S (a b : Fin 3) : margin (contract S) voters a b =
    ∑ x : Fin 3, (if 2 * (g b x - s b x) < 2 * (g a x - s a x) then (1 : ℝ) else 0) -
      ∑ x : Fin 3, (if 2 * (g a x - s a x) < 2 * (g b x - s b x) then (1 : ℝ) else 0) :=
  margin_mk a b

theorem choice_S (M : Set (Fin 3)) : choiceOn (contract S) (instS S) (-10) voters M =
    filterOr (contract S) (s1On (contract S) M) (Unbeaten (contract S) voters (s1On (contract S) M)) :=
  choiceOn_mk ht (by norm_num) M

theorem fixed_S (M : Set (Fin 3)) : fixedOn (contract S) (instS S) (-10) (minW g s) voters M =
    step6Smith (Beats (contract S) voters) (s1In (contract S) M) :=
  fixedOn_mk ht (by norm_num) M

theorem choice_sub (M : Set (Fin 3)) : choiceOn (contract S) (instS S) (-10) voters M ⊆ M :=
  choiceOn_mk_subset ht (by norm_num) M

theorem fixed_sub (M : Set (Fin 3)) : fixedOn (contract S) (instS S) (-10) (minW g s) voters M ⊆ M :=
  fixedOn_mk_subset ht (by norm_num) M

theorem hs0 : ∀ l x, s l x = 0 := fun _ _ => rfl

theorem s1On_S (M : Set (Fin 3)) : s1On (contract S) M = JustOn (contract S) M := s1On_zero hs0 M
theorem s1In_S (M : Set (Fin 3)) : s1In (contract S) M = JustOn (contract S) M := s1In_zero hs0 M

theorem margin_pos (a b : Fin 3) : 0 < margin (contract S) voters a b ↔ ((a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 2)) := by
  fin_cases a <;> fin_cases b <;> rw [margin_S] <;> simp only [Fin.sum_univ_three] <;> norm_num [g, s]

theorem J_univ : JustOn (contract S) (Set.univ : Set (Fin 3)) = {0, 2} := by
  ext l; fin_cases l <;> simp [JustOn, maxOn, sup_iff]
theorem J_xw : JustOn (contract S) ({0, 1} : Set (Fin 3)) = {0, 1} := by
  ext l; fin_cases l <;> simp [JustOn, maxOn, sup_iff]
theorem J_wz : JustOn (contract S) ({1, 2} : Set (Fin 3)) = {2} := by
  ext l; fin_cases l <;> simp [JustOn, maxOn, sup_iff]
theorem J_z : JustOn (contract S) ({2} : Set (Fin 3)) = {2} := by
  ext l; fin_cases l <;> simp [JustOn, maxOn, sup_iff]

theorem choice_univ : choiceOn (contract S) (instS S) (-10) voters (Set.univ : Set (Fin 3)) = {0} := by
  rw [choice_S, s1On_S, J_univ]
  ext l; fin_cases l <;> simp [Contract.filterOr, Unbeaten, margin_pos]
theorem choice_xw : choiceOn (contract S) (instS S) (-10) voters ({0, 1} : Set (Fin 3)) = {1} := by
  rw [choice_S, s1On_S, J_xw]
  ext l; fin_cases l <;> simp [Contract.filterOr, Unbeaten, margin_pos]
theorem choice_wz : choiceOn (contract S) (instS S) (-10) voters ({1, 2} : Set (Fin 3)) = {2} := by
  rw [choice_S, s1On_S, J_wz]; exact filterOr_single _ _
theorem choice_z : choiceOn (contract S) (instS S) (-10) voters ({2} : Set (Fin 3)) = {2} := by
  rw [choice_S, s1On_S, J_z]; exact filterOr_single _ _

theorem not_alpha : ¬ SenAlpha (choiceOn (contract S) (instS S) (-10) voters) := by
  intro h
  have := h ({0, 1} : Set (Fin 3)) Set.univ (Set.toFinite _) (Set.subset_univ _) 0 (by simp)
    (by rw [choice_univ]; simp)
  rw [choice_xw] at this
  simp at this

theorem not_pathIndep : ¬ PathIndep (choiceOn (contract S) (instS S) (-10) voters) := by
  intro h
  have := h ({0, 1} : Set (Fin 3)) {2} (Set.toFinite _) (Set.toFinite _)
  have hu : ({0, 1} ∪ {2} : Set (Fin 3)) = Set.univ := by
    ext l; fin_cases l <;> simp
  have hv : ({1} ∪ {2} : Set (Fin 3)) = {1, 2} := by
    ext l; fin_cases l <;> simp
  rw [hu, choice_univ, choice_xw, choice_z, hv, choice_wz] at this
  have h1 : (0 : Fin 3) ∈ ({2} : Set (Fin 3)) := this ▸ rfl
  simp at h1

theorem fixed_univ :
    fixedOn (contract S) (instS S) (-10) (minW g s) voters (Set.univ : Set (Fin 3)) = {0} := by
  rw [fixed_S, s1In_S, J_univ]
  have hm : maxOn (Beats (contract S) voters) ({0, 2} : Set (Fin 3)) = {0} := by
    ext l; fin_cases l <;> simp [maxOn, Beats, margin_pos]
  rw [step6Smith_eq_of_unbeaten (by rw [hm]; exact Set.singleton_nonempty _), hm]

theorem fixed_xw :
    fixedOn (contract S) (instS S) (-10) (minW g s) voters ({0, 1} : Set (Fin 3)) = {1} := by
  rw [fixed_S, s1In_S, J_xw]
  have hm : maxOn (Beats (contract S) voters) ({0, 1} : Set (Fin 3)) = {1} := by
    ext l; fin_cases l <;> simp [maxOn, Beats, margin_pos]
  rw [step6Smith_eq_of_unbeaten (by rw [hm]; exact Set.singleton_nonempty _), hm]

theorem not_alpha_fixed : ¬ SenAlpha (fixedOn (contract S) (instS S) (-10) (minW g s) voters) := by
  intro h
  have := h ({0, 1} : Set (Fin 3)) Set.univ (Set.toFinite _) (Set.subset_univ _) 0 (by simp)
    (by rw [fixed_univ]; simp)
  rw [fixed_xw] at this
  simp at this

end X3

end Lex.ChoiceConsistency.Models
