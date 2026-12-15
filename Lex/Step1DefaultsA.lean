import Lex.SettledFamilies

namespace Lex
namespace Step1DefaultsA

open Contract Filter ChoicesSettled SettledFamilies Suffering

section Idle

variable {W : World} {C : Contract W}

theorem protects_of_least {l : C.Law} (h : ∀ l' ∈ C.feasible, ∀ s b, C.suffering l s b ≤ C.suffering l' s b) :
    ProtectsExAnte C l :=
  fun s b l' hl' hlt => absurd (h l' hl' s b) (not_le.2 hlt)

theorem step1_idle {S : Set C.Law}
    (h : ∀ l ∈ S, ∀ l' ∈ C.feasible, ∀ s b, C.suffering l s b ≤ C.suffering l' s b) : stepSuffering C S = S := by
  ext l
  exact ⟨fun hl => hl.1, fun hl => ⟨hl, Or.inl (veiledProtects_of_le (h l hl))⟩⟩

theorem step1_idle_of_same {S : Set C.Law} (h : ∀ l l' : C.Law, ∀ s b, C.suffering l s b = C.suffering l' s b) :
    stepSuffering C S = S :=
  step1_idle fun l _ l' _ s b => (h l l' s b).le

theorem cascade_step1_idle {I : Institutions C} {t : ℝ}
    (h : ∀ l l' : C.Law, ∀ s b, C.suffering l s b = C.suffering l' s b) :
    C.Cascade I t = filterOr C (filterOr C (filterOr C (filterOr C {l | C.Justified l}
      (WeighedFreedomStrict C I.competent I.lift)) (CheckedC C I.holder I.toControl))
      (fun l => EqualRightsAmong C (Alike C l) l)) (Floor C t) := by
  simp only [Contract.Cascade, Contract.cascadeFloor, Contract.stepFloor, Contract.stepRights, Contract.stepChecks,
    Contract.stepFreedom]
  rw [step1_idle_of_same h]

end Idle

namespace Prot

noncomputable def wt (κ : Kind) : ℝ := if κ = .animal then 1 / 2 else 1

theorem wt_pos (κ : Kind) : 0 < wt κ := by unfold wt; split_ifs <;> norm_num

theorem wt_le_one (κ : Kind) : wt κ ≤ 1 := by unfold wt; split_ifs <;> norm_num

noncomputable abbrev spec (κ : Kind) (d c : ℝ) (hd : 0 ≤ d) (hc : 0 ≤ c) : Spec (Fin 2) where
  kind x := if x = 0 then κ else .human
  Law := Bool
  goods l _ x := if l = true ∧ x = 1 then 0 else c
  suffering l s x := if l = false ∧ s = 0 ∧ x = 0 then d else 0
  animalChance := 1 / 2
  cap := 2 * c
  goods_nonneg _ _ _ := by split_ifs <;> linarith
  suffering_nonneg _ _ _ := by split_ifs <;> linarith
  animalChance_pos := by norm_num
  animalChance_lt := by norm_num
  budget l _ := by cases l <;> simp [Fin.sum_univ_two] <;> linarith

variable (κ : Kind) {d c : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c)

theorem val_true (φ : ℝ → ℝ) : val (spec κ d c hd hc) φ true = 2 * wt κ * φ c + 2 * φ 0 := by
  simp [val, Fin.sum_univ_two, wt] <;> ring

theorem val_false (φ : ℝ → ℝ) :
    val (spec κ d c hd hc) φ false = wt κ * φ (c - d) + wt κ * φ c + 2 * φ c := by
  simp [val, Fin.sum_univ_two, wt] <;> ring

theorem suffering_true (s : Fin 2) (b : Fin 2 ⊕ Fin 2) : (contract (spec κ d c hd hc)).suffering true s b = 0 := by
  cases b <;> simp

theorem least (l : Bool) (s : Fin 2) (b : Fin 2 ⊕ Fin 2) :
    (contract (spec κ d c hd hc)).suffering true s b ≤ (contract (spec κ d c hd hc)).suffering l s b := by
  rw [suffering_true]
  exact (contract _).suffering_nonneg _ _ _

theorem protects_true : ProtectsExAnte (contract (spec κ d c hd hc)) true :=
  protects_of_least fun l _ s b => least κ hd hc l s b

theorem not_protects_false (hd' : 0 < d) : ¬ ProtectsExAnte (contract (spec κ d c hd hc)) false :=
  protective_end_fails (lK := true) (Set.mem_univ _) (fun s b => least κ hd hc false s b) (s := 0) (x := .inr 0)
    (by simpa using hd') (by simp) (by simp [Fin.sum_univ_two]; linarith)

theorem veiled_true : VeiledProtects (contract (spec κ d c hd hc)) true :=
  protective_end_passes_veiled fun l _ s b => least κ hd hc l s b

theorem not_veiled_false (hd' : 0 < d) : ¬ VeiledProtects (contract (spec κ d c hd hc)) false :=
  protective_end_fails_veiled (lK := true) (Set.mem_univ _) (fun s b => least κ hd hc false s b) (s := 0)
    (x := .inr 0) (by simpa using hd') (fun h => h)

theorem justified_true (hcd : c < d) : (contract (spec κ d c hd hc)).Justified true := by
  refine justified_of_val (spec κ d c hd hc) true fun l' h => ⟨fun x => min x 0, chooser_min 0, ?_⟩
  cases l'
  · rw [val_true, val_false]
    have h1 : min (c - d) 0 = c - d := min_eq_left (by linarith)
    have h2 : min c 0 = 0 := min_eq_right hc
    have h3 : min (0 : ℝ) 0 = 0 := min_self 0
    rw [h1, h2, h3]
    nlinarith [wt_pos κ]
  · exact absurd rfl h

theorem util_drops (h : wt κ * d < 2 * c) : val (spec κ d c hd hc) id true < val (spec κ d c hd hc) id false := by
  rw [val_true, val_false]
  simp only [id]
  linarith

theorem justified_false (h : wt κ * d < 2 * c) : (contract (spec κ d c hd hc)).Justified false := by
  refine justified_of_val (spec κ d c hd hc) false fun l' hl' => ⟨id, chooser_id, ?_⟩
  cases l'
  · exact absurd rfl hl'
  · exact util_drops κ hd hc h

theorem not_justified_true (hd' : 0 < d) (hdc : d ≤ c) : ¬ (contract (spec κ d c hd hc)).Justified true := by
  intro hJ
  refine hJ.2 false (Set.mem_univ _) (superior_of_val (spec κ d c hd hc) (fun φ hφ => ?_) chooser_id ?_)
  · rw [val_true, val_false]
    have m1 : φ 0 ≤ φ (c - d) := hφ.1 (by linarith)
    have m2 : φ (c - d) ≤ φ c := hφ.1 (by linarith)
    nlinarith [wt_pos κ, wt_le_one κ]
  · exact util_drops κ hd hc (by nlinarith [wt_le_one κ])

theorem justified_iff (hd' : 0 < d) : (contract (spec κ d c hd hc)).Justified true ↔ c < d :=
  ⟨fun h => not_le.1 fun hdc => not_justified_true κ hd hc hd' hdc h, justified_true κ hd hc⟩

theorem cascade_protect (hcd : c < d) (I : Institutions (contract (spec κ d c hd hc))) (t : ℝ) :
    (contract (spec κ d c hd hc)).Cascade I t = {true} := by
  have hd' : 0 < d := lt_of_le_of_lt hc hcd
  refine protective_end_cascade (justified_true κ hd hc hcd)
    (fun l _ s b => least κ hd hc l s b) fun l _ hne => ?_
  cases l
  · exact ⟨0, .inr 0, by simpa using hd', fun h => h⟩
  · exact absurd rfl hne

theorem cascade_lift (hd' : 0 < d) (hdc : d ≤ c) (I : Institutions (contract (spec κ d c hd hc))) (t : ℝ) :
    (contract (spec κ d c hd hc)).Cascade I t = {false} :=
  General.Cascade.cascade_of_only_justified (fun k _ => General.Cascade.bool_cover false k)
    (justified_false κ hd hc (by nlinarith [wt_le_one κ])) (not_justified_true κ hd hc hd' hdc)

theorem cascade_iff (hd' : 0 < d) (I : Institutions (contract (spec κ d c hd hc))) (t : ℝ) :
    (contract (spec κ d c hd hc)).Cascade I t = {true} ↔ c < d := by
  refine ⟨fun h => not_le.1 fun hdc => ?_, fun h => cascade_protect κ hd hc h I t⟩
  have := (cascade_lift κ hd hc hd' hdc I t).symm.trans h
  exact Bool.false_ne_true (Set.singleton_eq_singleton_iff.1 this)

theorem reversal (hcd : c < d) (hu : wt κ * d < 2 * c) (I : Institutions (contract (spec κ d c hd hc))) (t : ℝ) :
    val (spec κ d c hd hc) id true < val (spec κ d c hd hc) id false ∧
      (contract (spec κ d c hd hc)).Cascade I t = {true} :=
  ⟨util_drops κ hd hc hu, cascade_protect κ hd hc hcd I t⟩

theorem reversal_nonempty : wt κ * 4 < 2 * 3 ∧ (3 : ℝ) < 4 := ⟨by nlinarith [wt_le_one κ], by norm_num⟩

theorem idle_money (S : Set Bool) : stepSuffering (contract (spec κ 0 c le_rfl hc)) S = S :=
  step1_idle_of_same fun l l' s b => by
    rcases b with i | x
    · simp
    · simp [extX]

end Prot

namespace Thr

noncomputable abbrev spec (D H : ℝ) (hD : 0 ≤ D) (hH : 0 ≤ H) : Spec (Fin 2) where
  kind _ := .human
  Law := Bool
  goods _ _ _ := 0
  suffering l s x := if l = true then (if x = 0 then D else 0) else (if s = 0 ∧ x = 1 then H else 0)
  animalChance := 1 / 2
  cap := 0
  goods_nonneg _ _ _ := le_rfl
  suffering_nonneg _ _ _ := by split_ifs <;> linarith
  animalChance_pos := by norm_num
  animalChance_lt := by norm_num
  budget _ _ := by simp

variable {D H : ℝ} (hD : 0 ≤ D) (hH : 0 ≤ H)

theorem val_true (φ : ℝ → ℝ) : val (spec D H hD hH) φ true = 2 * φ (-D) + 2 * φ 0 := by
  simp [val, Fin.sum_univ_two] <;> ring

theorem val_false (φ : ℝ → ℝ) : val (spec D H hD hH) φ false = φ (-H) + 3 * φ 0 := by
  simp [val, Fin.sum_univ_two] <;> ring

theorem exp_true (b : Fin 2 ⊕ Fin 2) :
    expSuffering (contract (spec D H hD hH)) true b = if b = .inr 0 then 2 * D else 0 := by
  rcases b with i | x
  · simp
  · fin_cases x <;> simp [Fin.sum_univ_two] <;> ring

theorem exp_false (b : Fin 2 ⊕ Fin 2) :
    expSuffering (contract (spec D H hD hH)) false b = if b = .inr 1 then H else 0 := by
  rcases b with i | x
  · simp
  · fin_cases x <;> simp [Fin.sum_univ_two]

theorem protects_act (h : 2 * D ≤ H) (hH' : 0 < H) : ProtectsExAnte (contract (spec D H hD hH)) true :=
  affected_passes (l' := false) (fun k _ => by cases k <;> simp) fun _ x _ =>
    ⟨.inr 1, by rw [exp_true, exp_false]; simpa using hH', by
      rw [exp_true, exp_false]; split_ifs <;> simp_all <;> linarith⟩

theorem not_protects_not (h : 2 * D < H) : ¬ ProtectsExAnte (contract (spec D H hD hH)) false :=
  affected_fails (l' := true) (Set.mem_univ _) (s := 0) (x := .inr 1) (by simp; linarith) (by simp)
    (by simp [Fin.sum_univ_two]; linarith) fun y hy => by
      rw [exp_true, exp_false] at hy ⊢
      split_ifs at hy ⊢ <;> simp_all <;> linarith

theorem protects_not (h : H ≤ 2 * D) (hD' : 0 < D) : ProtectsExAnte (contract (spec D H hD hH)) false :=
  affected_passes (l' := true) (fun k _ => by cases k <;> simp) fun _ x _ =>
    ⟨.inr 0, by rw [exp_true, exp_false]; simp; linarith, by
      rw [exp_true, exp_false]; split_ifs <;> simp_all <;> linarith⟩

theorem not_protects_act (h : H < 2 * D) : ¬ ProtectsExAnte (contract (spec D H hD hH)) true :=
  affected_fails (l' := false) (Set.mem_univ _) (s := 0) (x := .inr 0) (by simp; linarith) (by simp)
    (by simp [Fin.sum_univ_two]; linarith) fun y hy => by
      rw [exp_true, exp_false] at hy ⊢
      split_ifs at hy ⊢ <;> simp_all <;> linarith

theorem p5_act (h : 2 * D < H) : SettledFamilies.stepP5 (contract (spec D H hD hH)) = {true} := by
  have hJ : (contract (spec D H hD hH)).Justified true :=
    justified_of_val (spec D H hD hH) true fun l' hl' => by
      cases l'
      · exact ⟨id, chooser_id, by rw [val_true, val_false]; simp only [id]; linarith⟩
      · exact absurd rfl hl'
  exact General.Cascade.filterOr_eq_of_cover (P := ProtectsExAnte _) (b := false) hJ
    (fun k _ => General.Cascade.bool_cover true k) (protects_act hD hH h.le (by linarith)) (not_protects_not hD hH h)

theorem p5_not (h : H < 2 * D) : SettledFamilies.stepP5 (contract (spec D H hD hH)) = {false} := by
  have hJ : (contract (spec D H hD hH)).Justified false :=
    justified_of_val (spec D H hD hH) false fun l' hl' => by
      cases l'
      · exact absurd rfl hl'
      · exact ⟨id, chooser_id, by rw [val_true, val_false]; simp only [id]; linarith⟩
  exact General.Cascade.filterOr_eq_of_cover (P := ProtectsExAnte _) (b := true) hJ
    (fun k _ => General.Cascade.bool_cover false k) (protects_not hD hH h.le (by linarith)) (not_protects_act hD hH h)

theorem act_superior (h : 2 * D < H) : (contract (spec D H hD hH)).Superior true false :=
  superior_of_val (spec D H hD hH) (fun φ hφ => by
    rw [val_true, val_false]
    have := two_point_mix hφ (c := 0) (x := H) (y := D) (α := 1) (β := 2) hD (by linarith) (by linarith)
      (by norm_num) (by linarith)
    simp only [zero_sub, one_mul] at this
    linarith) chooser_id (by rw [val_true, val_false]; simp only [id]; linarith)

theorem not_superior (h : H ≤ D) (hD' : 0 < D) : (contract (spec D H hD hH)).Superior false true :=
  superior_of_val (spec D H hD hH) (fun φ hφ => by
    rw [val_true, val_false]
    have h1 := hφ.1 (show -D ≤ -H by linarith)
    have h2 := hφ.1 (show -D ≤ 0 by linarith)
    linarith) chooser_id (by rw [val_true, val_false]; simp only [id]; linarith)

theorem cascade_act (h : 2 * D < H) (I : Institutions (contract (spec D H hD hH))) (t : ℝ) :
    (contract (spec D H hD hH)).Cascade I t = {true} :=
  General.Cascade.cascade_of_superior_pair (fun k _ => General.Cascade.bool_cover true k) (Set.mem_univ _) (act_superior hD hH h)

theorem cascade_not (h : H ≤ D) (hD' : 0 < D) (I : Institutions (contract (spec D H hD hH))) (t : ℝ) :
    (contract (spec D H hD hH)).Cascade I t = {false} :=
  General.Cascade.cascade_of_superior_pair (fun k _ => General.Cascade.bool_cover false k) (Set.mem_univ _) (not_superior hD hH h hD')

theorem maximin_prefers_act (h : D < H) :
    val (spec D H hD hH) (fun x => min x (-D)) false < val (spec D H hD hH) (fun x => min x (-D)) true := by
  rw [val_true, val_false]
  rw [min_self, min_eq_right (by linarith : -D ≤ (0 : ℝ)), min_eq_left (by linarith : -H ≤ -D)]
  linarith

theorem both_justified (h1 : H < 2 * D) (h2 : D < H) (l : Bool) : (contract (spec D H hD hH)).Justified l := by
  refine justified_of_val (spec D H hD hH) l fun l' hl' => ?_
  cases l <;> cases l'
  · exact absurd rfl hl'
  · exact ⟨id, chooser_id, by rw [val_true, val_false]; simp only [id]; linarith⟩
  · exact ⟨fun x => min x (-D), chooser_min (-D), maximin_prefers_act hD hH h2⟩
  · exact absurd rfl hl'

theorem settled_p5 :
    (2 * D < H → SettledFamilies.stepP5 (contract (spec D H hD hH)) = {true}) ∧
      (H < 2 * D → SettledFamilies.stepP5 (contract (spec D H hD hH)) = {false}) :=
  ⟨fun h => p5_act hD hH h, fun h => p5_not hD hH h⟩

theorem settled (I : Institutions (contract (spec D H hD hH))) (t : ℝ) :
    (2 * D < H → (contract (spec D H hD hH)).Cascade I t = {true}) ∧
      (H ≤ D → 0 < D → (contract (spec D H hD hH)).Cascade I t = {false}) :=
  ⟨fun h => cascade_act hD hH h I t, fun h hD' => cascade_not hD hH h hD' I t⟩

end Thr

namespace Spread

noncomputable abbrev spec (D H : ℝ) (hD : 0 ≤ D) (hH : 0 ≤ H) : Spec (Fin 3) where
  kind _ := .human
  Law := Bool
  goods _ _ _ := 0
  suffering l s x := if s = 0 then (if l = true then (if x = 0 then D else 0) else (if x = 0 then 0 else H)) else 0
  animalChance := 1 / 2
  cap := 0
  goods_nonneg _ _ _ := le_rfl
  suffering_nonneg _ _ _ := by split_ifs <;> linarith
  animalChance_pos := by norm_num
  animalChance_lt := by norm_num
  budget _ _ := by simp

variable {D H : ℝ} (hD : 0 ≤ D) (hH : 0 ≤ H)

theorem val_true (φ : ℝ → ℝ) : val (spec D H hD hH) φ true = φ (-D) + 5 * φ 0 := by
  simp [val, Fin.sum_univ_two, Fin.sum_univ_three] <;> ring

theorem val_false (φ : ℝ → ℝ) : val (spec D H hD hH) φ false = 2 * φ (-H) + 4 * φ 0 := by
  simp [val, Fin.sum_univ_two, Fin.sum_univ_three] <;> ring

theorem exp_true (b : Fin 2 ⊕ Fin 3) :
    expSuffering (contract (spec D H hD hH)) true b = if b = .inr 0 then D else 0 := by
  rcases b with i | x
  · simp
  · fin_cases x <;> simp [Fin.sum_univ_two]

theorem exp_false (b : Fin 2 ⊕ Fin 3) :
    expSuffering (contract (spec D H hD hH)) false b = if b = .inr 0 ∨ b.isLeft then 0 else H := by
  rcases b with i | x
  · simp
  · fin_cases x <;> simp [Fin.sum_univ_two]

theorem util_prefers_act (h : D < 2 * H) :
    val (spec D H hD hH) id false < val (spec D H hD hH) id true := by
  rw [val_true, val_false]; simp only [id]; linarith

theorem protects_act (h : D ≤ H) (hH' : 0 < H) : ProtectsExAnte (contract (spec D H hD hH)) true :=
  affected_passes (l' := false) (fun k _ => by cases k <;> simp) fun _ x _ =>
    ⟨.inr 1, by rw [exp_true, exp_false]; simpa using hH', by
      rw [exp_true, exp_false]; split_ifs <;> simp_all <;> linarith⟩

theorem not_protects_ban (h : D < H) : ¬ ProtectsExAnte (contract (spec D H hD hH)) false :=
  affected_fails (l' := true) (Set.mem_univ _) (s := 0) (x := .inr 1) (by simp; linarith) (by simp)
    (by simp [Fin.sum_univ_two]; linarith) fun y hy => by
      rw [exp_true, exp_false] at hy ⊢
      split_ifs at hy ⊢ <;> simp_all <;> linarith

theorem protects_ban (h : H ≤ D) (hD' : 0 < D) : ProtectsExAnte (contract (spec D H hD hH)) false :=
  affected_passes (l' := true) (fun k _ => by cases k <;> simp) fun _ x _ =>
    ⟨.inr 0, by rw [exp_true, exp_false]; simp; linarith, by
      rw [exp_true, exp_false]; split_ifs <;> simp_all <;> linarith⟩

theorem not_protects_act (h : H < D) : ¬ ProtectsExAnte (contract (spec D H hD hH)) true :=
  affected_fails (l' := false) (Set.mem_univ _) (s := 0) (x := .inr 0) (by simp; linarith) (by simp)
    (by simp [Fin.sum_univ_two]; linarith) fun y hy => by
      rw [exp_true, exp_false] at hy ⊢
      split_ifs at hy ⊢ <;> simp_all <;> linarith

theorem justified_ban (h : H < D) : (contract (spec D H hD hH)).Justified false :=
  justified_of_val (spec D H hD hH) false fun l' hl' => by
    cases l'
    · exact absurd rfl hl'
    · refine ⟨fun x => min x (-H), chooser_min (-H), ?_⟩
      rw [val_true, val_false, min_self, min_eq_right (by linarith : -H ≤ (0 : ℝ)),
        min_eq_left (by linarith : -D ≤ -H)]
      linarith

theorem p5_ban (h : H < D) : SettledFamilies.stepP5 (contract (spec D H hD hH)) = {false} := by
  exact General.Cascade.filterOr_eq_of_cover (P := ProtectsExAnte _) (b := true) (justified_ban hD hH h)
    (fun k _ => General.Cascade.bool_cover false k) (protects_ban hD hH h.le (by linarith)) (not_protects_act hD hH h)

theorem p5_act (h : D < H) : SettledFamilies.stepP5 (contract (spec D H hD hH)) = {true} := by
  have hJ : (contract (spec D H hD hH)).Justified true :=
    justified_of_val (spec D H hD hH) true fun l' hl' => by
      cases l'
      · exact ⟨id, chooser_id, util_prefers_act hD hH (by linarith)⟩
      · exact absurd rfl hl'
  exact General.Cascade.filterOr_eq_of_cover (P := ProtectsExAnte _) (b := false) hJ
    (fun k _ => General.Cascade.bool_cover true k) (protects_act hD hH h.le (by linarith)) (not_protects_ban hD hH h)

theorem act_superior (h : D < H) : (contract (spec D H hD hH)).Superior true false :=
  superior_of_val (spec D H hD hH) (fun φ hφ => by
    rw [val_true, val_false]
    have h1 := hφ.1 (show -H ≤ -D by linarith)
    have h2 := hφ.1 (show -H ≤ 0 by linarith)
    linarith) chooser_id (by rw [val_true, val_false]; simp only [id]; linarith)

theorem ban_superior (h : 2 * H < D) : (contract (spec D H hD hH)).Superior false true :=
  superior_of_val (spec D H hD hH) (fun φ hφ => by
    rw [val_true, val_false]
    have := two_point_mix hφ (c := 0) (x := D) (y := H) (α := 1) (β := 2) hH (by linarith) (by linarith)
      (by norm_num) (by linarith)
    simp only [zero_sub, one_mul] at this
    linarith) chooser_id (by rw [val_true, val_false]; simp only [id]; linarith)

theorem cascade_ban (h : 2 * H < D) (I : Institutions (contract (spec D H hD hH))) (t : ℝ) :
    (contract (spec D H hD hH)).Cascade I t = {false} :=
  General.Cascade.cascade_of_superior_pair (fun k _ => General.Cascade.bool_cover false k) (Set.mem_univ _) (ban_superior hD hH h)

theorem cascade_act (h : D < H) (I : Institutions (contract (spec D H hD hH))) (t : ℝ) :
    (contract (spec D H hD hH)).Cascade I t = {true} :=
  General.Cascade.cascade_of_superior_pair (fun k _ => General.Cascade.bool_cover true k) (Set.mem_univ _) (act_superior hD hH h)

theorem deep_split_p5 (h1 : H < D) (h2 : D < 2 * H) :
    val (spec D H hD hH) id false < val (spec D H hD hH) id true ∧
      SettledFamilies.stepP5 (contract (spec D H hD hH)) = {false} :=
  ⟨util_prefers_act hD hH h2, p5_ban hD hH h1⟩

theorem deep_split (h1 : H < D) (h2 : D < 2 * H) :
    val (spec D H hD hH) id false < val (spec D H hD hH) id true ∧
      (∀ l, (contract (spec D H hD hH)).Justified l) ∧
      stepSuffering (contract (spec D H hD hH)) {l | (contract (spec D H hD hH)).Justified l} =
        {l | (contract (spec D H hD hH)).Justified l} := by
  refine ⟨util_prefers_act hD hH h2, fun l => ?_, stepSuffering_idle (spec D H hD hH) 0 fun _ _ _ => rfl⟩
  cases l
  · exact justified_ban hD hH h1
  · exact justified_of_val (spec D H hD hH) true fun l' hl' => by
      cases l'
      · exact ⟨id, chooser_id, util_prefers_act hD hH h2⟩
      · exact absurd rfl hl'

end Spread

section Courts

open Prot in

theorem K1_3_kept_while_justified {d c : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c) (hcd : c < d) (hu : wt .human * d < 2 * c)
    (I : Institutions (contract (spec .human d c hd hc))) (t : ℝ) :
    val (spec .human d c hd hc) id true < val (spec .human d c hd hc) id false ∧
      (contract (spec .human d c hd hc)).Cascade I t = {true} :=
  reversal .human hd hc hcd hu I t

open Prot in

theorem K3_3_provide {d c : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c) (hd' : 0 < d)
    (I : Institutions (contract (spec .human d c hd hc))) (t : ℝ) :
    (contract (spec .human d c hd hc)).Cascade I t = {true} ↔ c < d :=
  cascade_iff .human hd hc hd' I t

open Prot in

theorem K11_3_larger_bench {d c : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c) (hd' : 0 < d)
    (I : Institutions (contract (spec .human d c hd hc))) (t : ℝ) :
    (contract (spec .human d c hd hc)).Cascade I t = {true} ↔ c < d :=
  cascade_iff .human hd hc hd' I t

open Prot in

theorem K14_K15_K16_fuller_review {d c : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c) (hd' : 0 < d)
    (I : Institutions (contract (spec .human d c hd hc))) (t : ℝ) :
    (contract (spec .human d c hd hc)).Cascade I t = {true} ↔ c < d :=
  cascade_iff .human hd hc hd' I t

open Prot in

theorem K18_4_clemency_board {d c : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c) (hd' : 0 < d)
    (I : Institutions (contract (spec .human d c hd hc))) (t : ℝ) :
    (contract (spec .human d c hd hc)).Cascade I t = {true} ↔ c < d :=
  cascade_iff .human hd hc hd' I t

open Prot in

theorem K26_K38_K41_K68_K70_shortest_justified {d c : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c) (hd' : 0 < d)
    (I : Institutions (contract (spec .human d c hd hc))) (t : ℝ) :
    (contract (spec .human d c hd hc)).Cascade I t = {true} ↔ c < d :=
  cascade_iff .human hd hc hd' I t

open Prot in

theorem K56_1_bodily_precaution {d c : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c) (hcd : c < d) (hu : wt .human * d < 2 * c)
    (I : Institutions (contract (spec .human d c hd hc))) (t : ℝ) :
    val (spec .human d c hd hc) id true < val (spec .human d c hd hc) id false ∧
      (contract (spec .human d c hd hc)).Cascade I t = {true} :=
  reversal .human hd hc hcd hu I t

open Prot in

theorem K56_5_strict {d c : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c) (hd' : 0 < d)
    (I : Institutions (contract (spec .human d c hd hc))) (t : ℝ) :
    (contract (spec .human d c hd hc)).Cascade I t = {true} ↔ c < d :=
  cascade_iff .human hd hc hd' I t

open Prot in

theorem K72_3c_backstop {d c : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c) (hd' : 0 < d)
    (I : Institutions (contract (spec .human d c hd hc))) (t : ℝ) :
    ((contract (spec .human d c hd hc)).Cascade I t = {true} ↔ c < d) ∧
      (d ≤ c → (contract (spec .human d c hd hc)).Cascade I t = {false}) :=
  ⟨cascade_iff .human hd hc hd' I t, fun h => cascade_lift .human hd hc hd' h I t⟩

open Prot in

theorem K47_K83_standing_blind (κ : Kind) {d c : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c) (hd' : 0 < d)
    (I : Institutions (contract (spec κ d c hd hc))) (t : ℝ) :
    (contract (spec κ d c hd hc)).Cascade I t = {true} ↔ c < d :=
  cascade_iff κ hd hc hd' I t

open Prot in

theorem K_money_idle {c : ℝ} (hc : 0 ≤ c) (S : Set Bool) : stepSuffering (contract (spec .human 0 c le_rfl hc)) S = S :=
  idle_money .human hc S

open Thr in

theorem K_binary_measures {D H : ℝ} (hD : 0 ≤ D) (hH : 0 ≤ H) (I : Institutions (contract (Thr.spec D H hD hH)))
    (t : ℝ) :
    (2 * D < H → (contract (Thr.spec D H hD hH)).Cascade I t = {true}) ∧
      (H ≤ D → 0 < D → (contract (Thr.spec D H hD hH)).Cascade I t = {false}) :=
  settled hD hH I t

open Thr in

theorem K_binary_measures_p5 {D H : ℝ} (hD : 0 ≤ D) (hH : 0 ≤ H) :
    (2 * D < H → SettledFamilies.stepP5 (contract (Thr.spec D H hD hH)) = {true}) ∧
      (H < 2 * D → SettledFamilies.stepP5 (contract (Thr.spec D H hD hH)) = {false}) :=
  settled_p5 hD hH

open Spread in

theorem K_F1_per_victim_p5 {D H : ℝ} (hD : 0 ≤ D) (hH : 0 ≤ H) (h1 : H < D) (h2 : D < 2 * H) :
    val (Spread.spec D H hD hH) id false < val (Spread.spec D H hD hH) id true ∧
      SettledFamilies.stepP5 (contract (Spread.spec D H hD hH)) = {false} :=
  deep_split_p5 hD hH h1 h2

open Spread in

theorem K_F1_per_victim {D H : ℝ} (hD : 0 ≤ D) (hH : 0 ≤ H) (h1 : H < D) (h2 : D < 2 * H) :
    val (Spread.spec D H hD hH) id false < val (Spread.spec D H hD hH) id true ∧
      (∀ l, (contract (Spread.spec D H hD hH)).Justified l) ∧
      stepSuffering (contract (Spread.spec D H hD hH)) {l | (contract (Spread.spec D H hD hH)).Justified l} =
        {l | (contract (Spread.spec D H hD hH)).Justified l} :=
  deep_split hD hH h1 h2

end Courts

section Const

open Spread in

theorem C44_C92_C94_C96_deep_split {D H : ℝ} (hD : 0 ≤ D) (hH : 0 ≤ H) (h1 : H < D) (h2 : D < 2 * H) :
    val (Spread.spec D H hD hH) id false < val (Spread.spec D H hD hH) id true ∧
      (∀ l, (contract (Spread.spec D H hD hH)).Justified l) ∧
      stepSuffering (contract (Spread.spec D H hD hH)) {l | (contract (Spread.spec D H hD hH)).Justified l} =
        {l | (contract (Spread.spec D H hD hH)).Justified l} :=
  deep_split hD hH h1 h2

open Spread in

theorem C44_C92_C94_C96_deep_split_p5 {D H : ℝ} (hD : 0 ≤ D) (hH : 0 ≤ H) (h1 : H < D) (h2 : D < 2 * H) :
    val (Spread.spec D H hD hH) id false < val (Spread.spec D H hD hH) id true ∧
      SettledFamilies.stepP5 (contract (Spread.spec D H hD hH)) = {false} :=
  deep_split_p5 hD hH h1 h2

open Prot in

theorem C29_3_separation {d c : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c) (hcd : c < d) (hu : wt .human * d < 2 * c)
    (I : Institutions (contract (spec .human d c hd hc))) (t : ℝ) :
    val (spec .human d c hd hc) id true < val (spec .human d c hd hc) id false ∧
      (contract (spec .human d c hd hc)).Cascade I t = {true} :=
  reversal .human hd hc hcd hu I t

open Prot in

theorem C50_3_animal_level {d c : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c) (hd' : 0 < d)
    (I : Institutions (contract (spec .animal d c hd hc))) (t : ℝ) :
    (contract (spec .animal d c hd hc)).Cascade I t = {true} ↔ c < d :=
  cascade_iff .animal hd hc hd' I t

theorem C37_C40_C136_C138_C140_idle {W : World} {C : Contract W} {I : Institutions C} {t : ℝ}
    (h : ∀ l l' : C.Law, ∀ s b, C.suffering l s b = C.suffering l' s b) :
    C.Cascade I t = filterOr C (filterOr C (filterOr C (filterOr C {l | C.Justified l}
      (WeighedFreedomStrict C I.competent I.lift)) (CheckedC C I.holder I.toControl))
      (fun l => EqualRightsAmong C (Alike C l) l)) (Floor C t) :=
  cascade_step1_idle h

end Const

section Civil

open Prot in

theorem V61_V110_V188_animal_level {d c : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c) (hd' : 0 < d)
    (I : Institutions (contract (spec .animal d c hd hc))) (t : ℝ) :
    (contract (spec .animal d c hd hc)).Cascade I t = {true} ↔ c < d :=
  cascade_iff .animal hd hc hd' I t

open Prot in

theorem V62_2_treatment {d c : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c) (hcd : c < d) (hu : wt .animal * d < 2 * c)
    (I : Institutions (contract (spec .animal d c hd hc))) (t : ℝ) :
    val (spec .animal d c hd hc) id true < val (spec .animal d c hd hc) id false ∧
      (contract (spec .animal d c hd hc)).Cascade I t = {true} :=
  reversal .animal hd hc hcd hu I t

open Prot in

theorem V132_V133_V150_V162_V165_protect {d c : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c) (hd' : 0 < d)
    (I : Institutions (contract (spec .human d c hd hc))) (t : ℝ) :
    (contract (spec .human d c hd hc)).Cascade I t = {true} ↔ c < d :=
  cascade_iff .human hd hc hd' I t

open Prot in

theorem V171_2_idle {c : ℝ} (hc : 0 ≤ c) (S : Set Bool) : stepSuffering (contract (spec .human 0 c le_rfl hc)) S = S :=
  idle_money .human hc S

end Civil

end Step1DefaultsA
end Lex
