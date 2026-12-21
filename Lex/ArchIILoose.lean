import Lex.MinCascadeModels
import Lex.Step1DefaultsA

open Filter

namespace Lex.ArchIILoose

open Contract Suffering StepOrder MinCascade

theorem two_gain_one_loss {φ : ℝ → ℝ} (hφ : Chooser φ) {g h : ℝ} (hg : 0 ≤ g) (hh : 0 < h) (hgh : 2 * g ≤ h) :
    2 * φ g + φ (-h) + φ 0 ≤ 4 * φ 0 := by
  have hr := Chooser.drop_ratio hφ g (a := g) (b := g + h) hg (by linarith)
  rw [sub_self, show g - (g + h) = -h by ring] at hr
  have hm : φ (-h) ≤ φ 0 := hφ.1 (by linarith)

  have k : h * (2 * (φ g - φ 0)) ≤ h * (φ 0 - φ (-h)) := by
    nlinarith [mul_le_mul_of_nonneg_right hgh (sub_nonneg.2 hm)]
  have := le_of_mul_le_mul_left k hh
  linarith

namespace V156

noncomputable abbrev spec (g h : ℝ) (hg : 0 ≤ g) (hh : 0 ≤ h) : Spec (Fin 2) where
  kind _ := .human
  Law := Bool
  goods l _ x := if l = false ∧ x = 0 then g else 0
  suffering l s x := if l = false ∧ s = 0 ∧ x = 1 then h else 0
  animalChance := 1 / 2
  cap := g
  goods_nonneg _ _ _ := by split_ifs <;> linarith
  suffering_nonneg _ _ _ := by split_ifs <;> linarith
  animalChance_pos := by norm_num
  animalChance_lt := by norm_num
  budget l _ := by cases l <;> simp <;> linarith

variable {g h : ℝ} (hg : 0 ≤ g) (hh : 0 ≤ h)

noncomputable abbrev soc : Contract (world (spec g h hg hh).kind) :=
  { contract (spec g h hg hh) with free := fun l c _ => l = false ∨ c ≠ .inr 0 }

noncomputable def inst : Institutions (soc hg hh) where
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

theorem val_true (φ : ℝ → ℝ) : val (spec g h hg hh) φ true = 4 * φ 0 := by
  simp [val]; ring

theorem val_false (φ : ℝ → ℝ) : val (spec g h hg hh) φ false = 2 * φ g + φ (-h) + φ 0 := by
  simp [val]; ring

theorem bar_justified (hh' : 0 < h) : (contract (spec g h hg hh)).Justified true := by
  refine justified_of_val (spec g h hg hh) true fun l' hl' => ⟨fun x => min x 0, chooser_min 0, ?_⟩
  cases l'
  · rw [val_true, val_false, min_eq_right hg, min_eq_left (by linarith : -h ≤ 0), min_self]
    linarith
  · exact absurd rfl hl'

theorem bar_superior (hh' : 0 < h) (hgh : 2 * g ≤ h) : (contract (spec g h hg hh)).Superior true false := by
  refine superior_of_val (spec g h hg hh) (fun φ hφ => ?_) (chooser_min 0) ?_
  · rw [val_true, val_false]
    exact two_gain_one_loss hφ hg hh' hgh
  · rw [val_true, val_false, min_eq_right hg, min_eq_left (by linarith : -h ≤ 0), min_self]
    linarith

theorem util_union (hlt : h < 2 * g) : val (spec g h hg hh) id true < val (spec g h hg hh) id false := by
  rw [val_true, val_false]; simp only [id]; linarith

theorem union_justified_iff (hh' : 0 < h) : (contract (spec g h hg hh)).Justified false ↔ h < 2 * g := by
  constructor
  · intro hJ
    by_contra hn
    exact hJ.2 true (Set.mem_univ _) (bar_superior hg hh hh' (not_lt.1 hn))
  · intro hlt
    refine justified_of_val (spec g h hg hh) false fun l' hl' => ⟨id, chooser_id, ?_⟩
    cases l'
    · exact absurd rfl hl'
    · exact util_union hg hh hlt

theorem bar_veiled : VeiledProtects (soc hg hh) true :=
  SettledFamilies.protective_end_passes_veiled (C := contract (spec g h hg hh)) fun l _ s b => by
    rcases b with i | x
    · simp
    · simp only [extX]; split_ifs <;> first | linarith | simp_all

theorem union_not_veiled (hh' : 0 < h) : ¬ VeiledProtects (soc hg hh) false :=
  SettledFamilies.protective_end_fails_veiled (C := contract (spec g h hg hh)) (lK := true) (Set.mem_univ _)
    (fun s b => by
      rcases b with i | x
      · simp
      · simp only [extX]; split_ifs <;> first | linarith | simp_all)
    (s := 0) (x := .inr 1) (by simp; exact hh') (fun h => h)

theorem union_passes2 : WeighedFreedomStrict (soc hg hh) (inst hg hh).competent (inst hg hh).lift false :=
  weighedFreedomStrict_of_free fun _ _ => Or.inl rfl

theorem bar_fails2 (hle : h ≤ 2 * g) :
    ¬ WeighedFreedomStrict (soc hg hh) (inst hg hh).competent (inst hg hh).lift true := by
  refine not_wfs_of_util (b := .inr 0) (x := ()) (by simp) (Set.mem_univ _) ?_
  refine (Eventually.of_forall fun T => ?_).frequently
  change (contract (spec g h hg hh)).value T id true ≤ (contract (spec g h hg hh)).value T id false
  rw [Suffering.value_eq, Suffering.value_eq, val_true, val_false]
  simp only [id]; linarith

theorem bar_floor : Floor (soc hg hh) 0 true := by
  intro s b
  change (0 : ℝ) ≤ (contract (spec g h hg hh)).welfare true s b
  rcases b with i | x
  · simp
  · rw [welfare_inr]; simp

theorem union_not_floor (hh' : 0 < h) : ¬ Floor (soc hg hh) 0 false := by
  intro hf
  have := hf 0 (.inr 1)
  change (0 : ℝ) ≤ (contract (spec g h hg hh)).welfare false 0 (.inr 1) at this
  rw [welfare_inr] at this
  simp at this
  linarith

theorem v156_stands (hh' : 0 < h) (hgh : 2 * g ≤ h) :
    J (soc hg hh) = {true} ∧
      undom [VeiledProtects (soc hg hh), WeighedFreedomStrict (soc hg hh) (inst hg hh).competent (inst hg hh).lift,
        Floor (soc hg hh) 0] (J (soc hg hh)) = {true} := by
  have hJ : J (soc hg hh) = {true} := by
    ext l
    cases l
    · simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Bool.false_eq_true, iff_false]
      exact fun hJ => absurd ((union_justified_iff hg hh hh').1 hJ) (not_lt.2 hgh)
    · simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, iff_true]
      exact bar_justified hg hh hh'
  refine ⟨hJ, ?_⟩
  rw [hJ]
  exact Set.Subset.antisymm (fun _ hx => hx.1) fun x hx =>
    ⟨hx, fun y hy ⟨_, _, _, h1, h2⟩ => by
      rw [Set.mem_singleton_iff.1 hx, Set.mem_singleton_iff.1 hy] at *; exact h2 h1⟩

theorem v156_band (hh' : 0 < h) (hlt : h < 2 * g) :
    J (soc hg hh) = {true, false} ∧
      undom [VeiledProtects (soc hg hh), WeighedFreedomStrict (soc hg hh) (inst hg hh).competent (inst hg hh).lift,
        Floor (soc hg hh) 0] {true, false} = {true, false} := by
  refine ⟨?_, undom_conflict _ (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    (bar_veiled hg hh) (union_not_veiled hg hh hh') (union_passes2 hg hh) (bar_fails2 hg hh hlt.le)⟩
  ext l
  cases l
  · simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Bool.false_eq_true, or_true, iff_true]
    exact (union_justified_iff hg hh hh').2 hlt
  · simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, true_or, iff_true]
    exact bar_justified hg hh hh'

theorem band_nonempty : (0 : ℝ) < 1 ∧ (1 : ℝ) < 2 * 1 := ⟨one_pos, by norm_num⟩

end V156

namespace K56

open Step1DefaultsA.Prot

variable {d c : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c)

noncomputable abbrev soc : Contract (world (spec .human d c hd hc).kind) :=
  { contract (spec .human d c hd hc) with free := fun l c _ => l = false ∨ c ≠ .inr 1 }

noncomputable def inst : Institutions (soc hd hc) where
  lift _ _ _ := false
  isLift := ⟨fun _ _ _ => Or.inl rfl, fun _ _ _ _ _ _ => Or.inl rfl⟩
  exact l b x hx _ := by
    cases l
    · exact absurd (Or.inl rfl) hx
    · obtain rfl : b = .inr 1 := by by_contra h; exact hx (Or.inr h)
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

noncomputable abbrev soc0 : Contract (world (spec .human d c hd hc).kind) := contract (spec .human d c hd hc)

noncomputable def inst0 : Institutions (soc0 hd hc) where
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

theorem wt_human : Step1DefaultsA.Prot.wt .human = 1 := by simp [Step1DefaultsA.Prot.wt]

theorem negl_not_justified (hd' : 0 < d) (hcd : 2 * c ≤ d) : ¬ (contract (spec .human d c hd hc)).Justified false := by
  intro hJ
  refine hJ.2 true (Set.mem_univ _) (superior_of_val (spec .human d c hd hc) (fun φ hφ => ?_) (chooser_min 0) ?_)
  · rw [val_true, val_false, wt_human]
    have hmid := hφ.2.2 (Set.mem_univ (c - d)) (Set.mem_univ c) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hmid
    have hm : φ (1 / 2 * (c - d) + 1 / 2 * c) ≤ φ 0 := hφ.1 (by linarith)
    linarith
  · rw [val_true, val_false, wt_human, min_eq_left (by linarith : c - d ≤ 0), min_eq_right hc, min_self]
    linarith

theorem prot_floor : Floor (soc hd hc) 0 true := by
  intro s b
  change (0 : ℝ) ≤ (contract (spec .human d c hd hc)).welfare true s b
  rcases b with i | x
  · simp
  · rw [welfare_inr]; fin_cases x <;> simp [hc]

theorem free_not_floor (hcd : c < d) : ¬ Floor (soc hd hc) 0 false := by
  intro hf
  have := hf 0 (.inr 0)
  change (0 : ℝ) ≤ (contract (spec .human d c hd hc)).welfare false 0 (.inr 0) at this
  rw [welfare_inr] at this
  simp at this
  linarith

theorem free_passes2 : WeighedFreedomStrict (soc hd hc) (inst hd hc).competent (inst hd hc).lift false :=
  weighedFreedomStrict_of_free fun _ _ => Or.inl rfl

theorem prot_fails2 (hle : d ≤ 2 * c) :
    ¬ WeighedFreedomStrict (soc hd hc) (inst hd hc).competent (inst hd hc).lift true := by
  refine not_wfs_of_util (b := .inr 1) (x := ()) (by simp) (Set.mem_univ _) ?_
  refine (Eventually.of_forall fun T => ?_).frequently
  change (contract (spec .human d c hd hc)).value T id true ≤ (contract (spec .human d c hd hc)).value T id false
  rw [Suffering.value_eq, Suffering.value_eq, val_true, val_false, wt_human]
  simp only [id]; linarith

theorem k56_stands (hd' : 0 < d) (hcd : 2 * c ≤ d) : J (soc hd hc) = {true} := by
  ext l
  cases l
  · simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Bool.false_eq_true, iff_false]
    exact negl_not_justified hd hc hd' hcd
  · simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, iff_true]
    exact justified_true .human hd hc (by linarith)

theorem k56_lift (hd' : 0 < d) (hdc : d ≤ c) : J (soc hd hc) = {false} := by
  ext l
  cases l
  · simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, iff_true]
    exact justified_false .human hd hc (by rw [wt_human]; linarith)
  · simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Bool.true_eq_false, iff_false]
    exact not_justified_true .human hd hc hd' hdc

theorem k56_band (hd' : 0 < d) (hcd : c < d) (hu : d < 2 * c) :
    J (soc hd hc) = {true, false} ∧
      undom [VeiledProtects (soc hd hc), WeighedFreedomStrict (soc hd hc) (inst hd hc).competent (inst hd hc).lift,
        Floor (soc hd hc) 0] {true, false} = {true, false} := by
  refine ⟨?_, undom_conflict _ (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    (veiled_true .human hd hc) (not_veiled_false .human hd hc hd') (free_passes2 hd hc) (prot_fails2 hd hc hu.le)⟩
  ext l
  cases l
  · simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Bool.false_eq_true, or_true, iff_true]
    exact justified_false .human hd hc (by rw [wt_human]; linarith)
  · simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, true_or, iff_true]
    exact justified_true .human hd hc hcd

theorem k56_band_no_liberty (hd' : 0 < d) :
    undom [VeiledProtects (soc0 hd hc), WeighedFreedomStrict (soc0 hd hc) (inst0 hd hc).competent (inst0 hd hc).lift,
      Floor (soc0 hd hc) 0] {true, false} = {true} := by
  have hP : VeiledProtects (soc0 hd hc) true := veiled_true .human hd hc
  have hN : ¬ VeiledProtects (soc0 hd hc) false := not_veiled_false .human hd hc hd'
  have hW : ∀ l, WeighedFreedomStrict (soc0 hd hc) (inst0 hd hc).competent (inst0 hd hc).lift l :=
    fun _ => weighedFreedomStrict_of_free fun _ _ => trivial
  have hF : Floor (soc0 hd hc) 0 true := prot_floor hd hc

  have hdom : Dom [VeiledProtects (soc0 hd hc), WeighedFreedomStrict (soc0 hd hc) (inst0 hd hc).competent
      (inst0 hd hc).lift, Floor (soc0 hd hc) 0] false true := by
    refine ⟨fun P hP' _ => ?_, VeiledProtects (soc0 hd hc), List.mem_cons_self .., hP, hN⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP'
    rcases hP' with rfl | rfl | rfl
    · exact hP
    · exact hW true
    · exact hF
  ext l
  constructor
  · rintro ⟨hl, hnd⟩
    rcases Set.mem_insert_iff.1 hl with rfl | hl
    · rfl
    · rw [Set.mem_singleton_iff.1 hl] at hnd
      exact absurd hdom (hnd true (Set.mem_insert _ _))
  · intro hl
    rw [Set.mem_singleton_iff.1 hl]
    refine ⟨Set.mem_insert _ _, fun y _ ⟨_, Q, hQ, _, hna⟩ => hna ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
    rcases hQ with rfl | rfl | rfl
    · exact hP
    · exact hW true
    · exact hF

end K56

end Lex.ArchIILoose
