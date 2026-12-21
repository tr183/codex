import Lex.ArchIILoose

open Filter

namespace Lex.V156Gain

open Contract Suffering StepOrder MinCascade

namespace Taking

structure P where
  a : ℝ
  w : ℝ
  t : ℝ
  r : ℝ
  h0 : ℝ
  h1 : ℝ
  ha : 0 ≤ a
  hr : 0 ≤ r
  ht : 0 ≤ t
  htw : t ≤ w
  hh0 : 0 ≤ h0
  hh1 : 0 ≤ h1

noncomputable abbrev spec (p : P) : Spec (Fin 2) where
  kind _ := .human
  Law := Bool
  goods l _ x := if x = 0 then (if l = false then p.a + p.r else p.a) else (if l = false then p.w - p.t else p.w)
  suffering l s x := if l = false ∧ x = 1 then (if s = 0 then p.h0 else p.h1) else 0
  animalChance := 1 / 2
  cap := p.a + p.r + p.w
  goods_nonneg _ _ _ := by have := p.ha; have := p.hr; have := p.ht; have := p.htw; split_ifs <;> linarith
  suffering_nonneg _ _ _ := by have := p.hh0; have := p.hh1; split_ifs <;> linarith
  animalChance_pos := by norm_num
  animalChance_lt := by norm_num
  budget l _ := by
    have := p.hr; have := p.ht
    cases l <;> simp [Fin.sum_univ_two] <;> linarith

variable (p : P)

theorem val_true (φ : ℝ → ℝ) : val (spec p) φ true = 2 * φ p.a + 2 * φ p.w := by
  simp [val, Fin.sum_univ_two] <;> ring

theorem val_false (φ : ℝ → ℝ) :
    val (spec p) φ false = 2 * φ (p.a + p.r) + φ (p.w - p.t - p.h0) + φ (p.w - p.t - p.h1) := by
  simp [val, Fin.sum_univ_two] <;> ring

theorem pair_le {φ : ℝ → ℝ} (hφ : Chooser φ) {h : ℝ} (hh : 0 ≤ h) (hrt : p.r ≤ p.t + h)
    (hl : p.w - p.t - h ≤ p.a) : φ (p.w - p.t - h) + φ (p.a + p.r) ≤ φ p.a + φ p.w :=
  Chooser.two_point_spread hφ hl (by linarith [p.ht]) (by linarith)

theorem taking_superior (hrt : p.r ≤ p.t) (hpos : 0 < p.h0) (hl0 : p.w - p.t - p.h0 ≤ p.a)
    (hl1 : p.w - p.t - p.h1 ≤ p.a) : (contract (spec p)).Superior true false := by
  refine superior_of_val (spec p) (fun φ hφ => ?_) chooser_id ?_
  · rw [val_true, val_false]
    have e0 := pair_le p hφ p.hh0 (by linarith [p.hh0]) hl0
    have e1 := pair_le p hφ p.hh1 (by linarith [p.hh1]) hl1
    linarith
  · rw [val_true, val_false]; simp only [id]; linarith [p.hh1]

theorem taking_stands (hrt : p.r ≤ p.t) (hpos : 0 < p.h0) (hl0 : p.w - p.t - p.h0 ≤ p.a)
    (hl1 : p.w - p.t - p.h1 ≤ p.a) : J (contract (spec p)) = {true} := by
  have hS := taking_superior p hrt hpos hl0 hl1
  ext l
  cases l
  · simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Bool.false_eq_true, iff_false]
    exact fun hJ => hJ.2 true (Set.mem_univ _) hS
  · simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, iff_true]
    refine justified_of_val (spec p) true fun l' hl' => ⟨id, chooser_id, ?_⟩
    cases l'
    · rw [val_true, val_false]; simp only [id]; linarith [p.hh1]
    · exact absurd rfl hl'

noncomputable def p0 : P := ⟨0, 10, 2, 2, 1, 0, le_rfl, by norm_num, by norm_num, by norm_num, by norm_num, le_rfl⟩

theorem level_needed : p0.r ≤ p0.t ∧ p0.a < p0.w - p0.t - p0.h0 ∧ J (contract (spec p0)) = {true, false} := by
  refine ⟨by norm_num [p0], by norm_num [p0], ?_⟩
  ext l
  cases l
  · simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Bool.false_eq_true, or_true, iff_true]
    refine justified_of_val (spec p0) false fun l' hl' => ⟨fun x => min x 2, chooser_min 2, ?_⟩
    cases l'
    · exact absurd rfl hl'
    · rw [val_true, val_false]; norm_num [p0, min_def]
  · simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, true_or, iff_true]
    refine justified_of_val (spec p0) true fun l' hl' => ⟨id, chooser_id, ?_⟩
    cases l'
    · rw [val_true, val_false]; norm_num [p0]
    · exact absurd rfl hl'

end Taking

namespace Harm

open Taking

noncomputable abbrev pd (r h0 h1 : ℝ) (hr : 0 ≤ r) (hh0 : 0 ≤ h0) (hh1 : 0 ≤ h1) : P :=
  ⟨0, 0, 0, r, h0, h1, le_rfl, hr, le_rfl, le_rfl, hh0, hh1⟩

variable {r h0 h1 : ℝ} (hr : 0 ≤ r) (hh0 : 0 ≤ h0) (hh1 : 0 ≤ h1)

theorem val_true' (φ : ℝ → ℝ) : val (spec (pd r h0 h1 hr hh0 hh1)) φ true = 4 * φ 0 := by
  rw [val_true]; simp only [pd]; ring

theorem val_false' (φ : ℝ → ℝ) : val (spec (pd r h0 h1 hr hh0 hh1)) φ false = 2 * φ r + φ (-h0) + φ (-h1) := by
  rw [val_false]; simp only [pd, zero_add, zero_sub, sub_zero]

theorem bar_superior (hpos : 0 < h0) (hle : 2 * r ≤ h0 + h1) :
    (contract (spec (pd r h0 h1 hr hh0 hh1))).Superior true false := by
  refine superior_of_val (spec (pd r h0 h1 hr hh0 hh1)) (fun φ hφ => ?_) (chooser_min 0) ?_
  · rw [val_true', val_false']
    have hmid := hφ.2.2 (Set.mem_univ (-h0)) (Set.mem_univ (-h1)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hmid
    have hsp := Chooser.two_point_spread hφ (a := 1 / 2 * -h0 + 1 / 2 * -h1) (b := 0) (c := 0) (d := r)
      (by linarith) (by linarith) (by linarith)
    linarith
  · rw [val_true', val_false', min_eq_right hr, min_eq_left (by linarith : -h0 ≤ 0),
      min_eq_left (by linarith : -h1 ≤ 0), min_self]
    linarith

theorem bar_justified (hpos : 0 < h0) : (contract (spec (pd r h0 h1 hr hh0 hh1))).Justified true := by
  refine justified_of_val (spec (pd r h0 h1 hr hh0 hh1)) true fun l' hl' => ⟨fun x => min x 0, chooser_min 0, ?_⟩
  cases l'
  · rw [val_true', val_false', min_eq_right hr, min_eq_left (by linarith : -h0 ≤ 0),
      min_eq_left (by linarith : -h1 ≤ 0), min_self]
    linarith
  · exact absurd rfl hl'

theorem union_justified_iff (hpos : 0 < h0) :
    (contract (spec (pd r h0 h1 hr hh0 hh1))).Justified false ↔ h0 + h1 < 2 * r := by
  constructor
  · intro hJ
    by_contra hn
    exact hJ.2 true (Set.mem_univ _) (bar_superior hr hh0 hh1 hpos (not_lt.1 hn))
  · intro hlt
    refine justified_of_val (spec (pd r h0 h1 hr hh0 hh1)) false fun l' hl' => ⟨id, chooser_id, ?_⟩
    cases l'
    · exact absurd rfl hl'
    · rw [val_true', val_false']; simp only [id]; linarith

theorem band (hpos : 0 < h0) (hlt : h0 + h1 < 2 * r) : J (contract (spec (pd r h0 h1 hr hh0 hh1))) = {true, false} := by
  ext l
  cases l
  · simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Bool.false_eq_true, or_true, iff_true]
    exact (union_justified_iff hr hh0 hh1 hpos).2 hlt
  · simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, true_or, iff_true]
    exact bar_justified hr hh0 hh1 hpos

theorem band_nonempty : (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) + 1 < 2 * 2 := ⟨one_pos, one_pos, by norm_num⟩

noncomputable abbrev soc0 : Contract (world (spec (pd r h0 h1 hr hh0 hh1)).kind) := contract (spec (pd r h0 h1 hr hh0 hh1))

noncomputable def inst0 : Institutions (soc0 hr hh0 hh1) where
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

theorem bar_veiled : VeiledProtects (soc0 hr hh0 hh1) true :=
  SettledFamilies.protective_end_passes_veiled (C := contract (spec (pd r h0 h1 hr hh0 hh1))) fun l _ s b => by
    rcases b with i | x
    · simp
    · simp only [extX, pd]; split_ifs <;> first | linarith | simp_all

theorem union_not_veiled (hpos : 0 < h0) : ¬ VeiledProtects (soc0 hr hh0 hh1) false :=
  SettledFamilies.protective_end_fails_veiled (C := contract (spec (pd r h0 h1 hr hh0 hh1))) (lK := true)
    (Set.mem_univ _)
    (fun s b => by
      rcases b with i | x
      · simp
      · simp only [extX, pd]; split_ifs <;> first | linarith | simp_all)
    (s := 0) (x := .inr 1) (by simpa [pd] using hpos) (fun h => h)

theorem bar_floor : Floor (soc0 hr hh0 hh1) 0 true := by
  intro s b
  change (0 : ℝ) ≤ (contract (spec (pd r h0 h1 hr hh0 hh1))).welfare true s b
  rcases b with i | x
  · simp
  · rw [welfare_inr]; simp [pd]

theorem wfs (l : Bool) : WeighedFreedomStrict (soc0 hr hh0 hh1) (inst0 hr hh0 hh1).competent (inst0 hr hh0 hh1).lift l :=
  weighedFreedomStrict_of_free fun _ _ => trivial

theorem bar_dom (hpos : 0 < h0) :
    Dom [VeiledProtects (soc0 hr hh0 hh1), WeighedFreedomStrict (soc0 hr hh0 hh1) (inst0 hr hh0 hh1).competent
      (inst0 hr hh0 hh1).lift, Floor (soc0 hr hh0 hh1) 0] false true := by
  refine ⟨fun P hP' _ => ?_, VeiledProtects (soc0 hr hh0 hh1), List.mem_cons_self .., bar_veiled hr hh0 hh1,
    union_not_veiled hr hh0 hh1 hpos⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP'
  rcases hP' with rfl | rfl | rfl
  · exact bar_veiled hr hh0 hh1
  · exact wfs hr hh0 hh1 true
  · exact bar_floor hr hh0 hh1

theorem no_liberty_verdict (hpos : 0 < h0) :
    undom [VeiledProtects (soc0 hr hh0 hh1), WeighedFreedomStrict (soc0 hr hh0 hh1) (inst0 hr hh0 hh1).competent
      (inst0 hr hh0 hh1).lift, Floor (soc0 hr hh0 hh1) 0] (J (soc0 hr hh0 hh1)) = {true} := by
  have hT : true ∈ J (soc0 hr hh0 hh1) := bar_justified hr hh0 hh1 hpos
  ext l
  constructor
  · rintro ⟨_, hnd⟩
    cases l
    · exact absurd (bar_dom hr hh0 hh1 hpos) (hnd true hT)
    · rfl
  · intro hl
    rw [Set.mem_singleton_iff.1 hl]
    refine ⟨hT, fun y _ ⟨_, Q, hQ, _, hna⟩ => hna ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
    rcases hQ with rfl | rfl | rfl
    · exact bar_veiled hr hh0 hh1
    · exact wfs hr hh0 hh1 true
    · exact bar_floor hr hh0 hh1

end Harm

end Lex.V156Gain
