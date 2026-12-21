import Lex.SettledFamilies

namespace Lex
namespace Step1DefaultsB

open Contract Filter ChoicesSettled SettledFamilies Suffering

section General

variable {W : World} {C : Contract W}

theorem step1_idle_of_equal_suffering (h : ∀ l l' s b, C.suffering l s b = C.suffering l' s b) (S : Set C.Law) :
    stepSuffering C S = S :=
  General.Cascade.filterOr_of_all (P := VeiledProtects C) fun l _ l' _ hs => (not_vSuperior_of_eq (fun s b => h l' l s b) hs).elim

alias cascade_of_single := General.Cascade.cascade_of_justified_singleton

theorem deprivation_cascade {I : Institutions C} {t : ℝ} {lU lM : C.Law} (hJ : {l | C.Justified l} = {lM, lU})
    (hf : ∀ k ∈ C.feasible, k = lU ∨ k = lM) (hU : lU ∈ C.feasible) (hM : lM ∈ C.feasible) {σ : ℝ → ℝ}
    (hσ : Antitone σ) {θ : ℝ} (hθ : ∀ w, θ ≤ w → σ w = 0) (hsU : ∀ s b, C.suffering lU s b = σ (C.welfare lU s b))
    (hsM : ∀ s b, C.suffering lM s b = σ (C.welfare lM s b))
    (hsafe : ∀ s b, C.welfare lM s b < C.welfare lU s b → θ ≤ C.welfare lM s b)
    {s : C.State} {x : W.Being} (hs : C.suffering lM s x < C.suffering lU s x) (hc : ¬ C.consents lU s x)
    (hw : C.expWelfare lU x < C.expWelfare lM x) : C.Cascade I t = {lM} :=
  have h := split_by_deprivation_veiled hf hU hM hσ hθ hsU hsM hsafe hs hc
  step1_settles_pair hJ h.1 h.2

end General

section Posterior

variable {W : World} {C : Contract W}

structure PosteriorCase (C : Contract W) (lA lN : C.Law) (a v : W.Being) (q D H : ℝ) : Prop where
  two : ∀ k ∈ C.feasible, k = lA ∨ k = lN
  feasA : lA ∈ C.feasible
  feasN : lN ∈ C.feasible
  onlyA : ∀ s b, b ≠ a → C.suffering lA s b ≤ C.suffering lN s b
  onlyV : ∀ s b, b ≠ v → C.suffering lN s b ≤ C.suffering lA s b
  sufA : ∃ s, C.suffering lN s a < C.suffering lA s a
  sufV : ∃ s, C.suffering lA s v < C.suffering lN s v
  consA : ∀ s, ¬ C.consents lA s a
  consV : ∀ s, ¬ C.consents lN s v
  goodA : C.expWelfare lA a < C.expWelfare lN a
  goodV : C.expWelfare lN v < C.expWelfare lA v
  q_pos : 0 < q
  q_lt : q < 1
  D_pos : 0 < D
  H_pos : 0 < H
  eA : expSuffering C lA a = (1 - q) * D
  eV : expSuffering C lN v = q * H
  eA0 : expSuffering C lA v = 0
  eN0 : expSuffering C lN a = 0

variable {lA lN : C.Law} {a v : W.Being} {q D H : ℝ}

theorem PosteriorCase.act_iff (P : PosteriorCase C lA lN a v q D H) : ProtectsExAnte C lA ↔ D / (D + H) ≤ q :=
  case_threshold_affected P.two P.feasN P.onlyA P.onlyV P.sufA P.consA P.goodA P.q_pos P.D_pos P.H_pos P.eA P.eV
    P.eA0

theorem PosteriorCase.none_iff (P : PosteriorCase C lA lN a v q D H) : ProtectsExAnte C lN ↔ q ≤ D / (D + H) := by
  have h := pair_threshold_affected (fun k hk => (P.two k hk).symm) P.feasA P.onlyV P.onlyA P.sufV P.consV P.goodV
  rw [P.eN0, P.eA, P.eV] at h
  refine h.trans ?_
  have hDH : 0 < D + H := by linarith [P.D_pos, P.H_pos]
  have h1 : 0 < (1 - q) * D := mul_pos (by linarith [P.q_lt]) P.D_pos
  rw [← Chooser.le_ratio_iff hDH]
  constructor
  · rintro ⟨-, h2⟩
    nlinarith
  · intro h2
    exact ⟨h1, by nlinarith⟩

theorem PosteriorCase.cascade (P : PosteriorCase C lA lN a v q D H) (hJ : {l | C.Justified l} = {lA, lN}) :
    (D / (D + H) < q → stepP5 C = {lA}) ∧ (q < D / (D + H) → stepP5 C = {lN}) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · show filterOr C {l | C.Justified l} (ProtectsExAnte C) = {lA}
    rw [hJ]
    exact filterOr_pair (P.act_iff.2 h.le) fun h' => absurd (P.none_iff.1 h') (not_le.2 h)
  · show filterOr C {l | C.Justified l} (ProtectsExAnte C) = {lN}
    rw [hJ, Set.pair_comm]
    exact filterOr_pair (P.none_iff.2 h.le) fun h' => absurd (P.act_iff.1 h') (not_le.2 h)

theorem PosteriorCase.tie (P : PosteriorCase C lA lN a v q D H) (hJ : {l | C.Justified l} = {lA, lN})
    (hq : q = D / (D + H)) : stepP5 C = {lA, lN} := by
  show filterOr C {l | C.Justified l} (ProtectsExAnte C) = {lA, lN}
  rw [hJ]
  ext l
  refine ⟨fun hl => filterOr_subset _ _ hl, fun hl => mem_filterOr hl ?_⟩
  rcases hl with rfl | hl
  · exact P.act_iff.2 hq.ge
  · rw [Set.mem_singleton_iff] at hl
    subst hl
    exact P.none_iff.2 hq.le

end Posterior

structure SMData where
  p : ℝ
  c : ℝ
  g : ℝ
  d : ℝ
  c_nonneg : 0 ≤ c
  c_le : c ≤ p
  g_nonneg : 0 ≤ g
  d_pos : 0 < d

namespace SMData

variable (M : SMData)

noncomputable abbrev spec : Spec (Fin 2) where
  kind _ := .human
  Law := Bool
  goods l _ x := if x = 0 then (if l = true then M.p - M.c else M.p) else M.g
  suffering l _ x := if x = 1 ∧ l = false then M.d else 0
  animalChance := 1 / 2
  cap := M.p + M.g
  goods_nonneg l _ x := by
    have := M.c_nonneg; have := M.c_le; have := M.g_nonneg
    split_ifs <;> linarith
  suffering_nonneg _ _ _ := by
    have := M.d_pos
    split_ifs <;> linarith
  animalChance_pos := by norm_num
  animalChance_lt := by norm_num
  budget l _ := by
    have := M.c_nonneg
    cases l <;> simp [Fin.sum_univ_two] <;> linarith

theorem val_true (φ : ℝ → ℝ) : val M.spec φ true = 2 * (φ (M.p - M.c) + φ M.g) := by
  simp [val, Fin.sum_univ_two]
  ring

theorem val_false (φ : ℝ → ℝ) : val M.spec φ false = 2 * (φ M.p + φ (M.g - M.d)) := by
  simp [val, Fin.sum_univ_two]
  ring

theorem step1 : ProtectsExAnte (contract M.spec) true ∧ ¬ ProtectsExAnte (contract M.spec) false := by
  refine suffering_beats_money (C := contract M.spec) (l := true) (l' := false) (Set.mem_univ _) (fun s b => ?_) (s := 0) (x := .inr 1)
    ?_ (fun h => h) ?_
  · rcases b with i | x
    · rfl
    · show (if x = 1 ∧ true = false then M.d else 0) = 0
      simp
  · show 0 < (if (1 : Fin 2) = 1 ∧ false = false then M.d else 0)
    simp [M.d_pos]
  · rw [expWelfare_inr, expWelfare_inr]
    simp [Fin.sum_univ_two]
    linarith [M.d_pos]

theorem step1_veiled : VeiledProtects (contract M.spec) true ∧ ¬ VeiledProtects (contract M.spec) false := by
  refine suffering_beats_money_veiled (C := contract M.spec) (l := true) (l' := false) (Set.mem_univ _)
    (fun s b => ?_) (s := 0) (x := .inr 1) ?_ (fun h => h)
  · rcases b with i | x
    · rfl
    · show (if x = 1 ∧ true = false then M.d else 0) = 0
      simp
  · show 0 < (if (1 : Fin 2) = 1 ∧ false = false then M.d else 0)
    simp [M.d_pos]

theorem util_true (hcd : M.c < M.d) : val M.spec id false < val M.spec id true := by
  rw [val_true, val_false]
  simp only [id]
  linarith

theorem justified_true (hcd : M.c < M.d) : (contract M.spec).Justified true :=
  justified_of_val M.spec true fun l' hl' => by
    cases l'
    · exact ⟨id, chooser_id, M.util_true hcd⟩
    · exact absurd rfl hl'

theorem justified_false (hc : 0 < M.c) (hcaut : M.p - M.c < M.g - M.d) : (contract M.spec).Justified false :=
  justified_of_val M.spec false fun l' hl' => by
    cases l'
    · exact absurd rfl hl'
    · refine ⟨fun x => min x (M.g - M.d), chooser_min _, ?_⟩
      rw [val_true, val_false]
      have h1 : min (M.p - M.c) (M.g - M.d) = M.p - M.c := min_eq_left hcaut.le
      have h2 : min M.g (M.g - M.d) = M.g - M.d := min_eq_right (by linarith [M.d_pos])
      have h3 : M.p - M.c < min M.p (M.g - M.d) := lt_min (by linarith) hcaut
      simp only [h1, h2, min_self]
      linarith

theorem cascade_split (hc : 0 < M.c) (hcd : M.c < M.d) (hcaut : M.p - M.c < M.g - M.d)
    (I : Institutions (contract M.spec)) (t : ℝ) : (contract M.spec).Cascade I t = {true} :=
  General.Cascade.cascade_of_pair_step1 (fun k _ => General.Cascade.bool_cover true k) (M.justified_true hcd)
    (M.justified_false hc hcaut) M.step1_veiled.1 M.step1_veiled.2

theorem superior (hcd : M.c < M.d) (hrich : M.g - M.d ≤ M.p - M.c) : (contract M.spec).Superior true false := by
  refine superior_of_val M.spec (fun φ hφ => ?_) chooser_id (M.util_true hcd)
  rw [val_true, val_false]
  have h := Suffering.two_point hφ (x := M.g - M.d) (y := M.p - M.c) (σ := M.d) (σ' := M.c) hrich M.c_nonneg hcd.le
  rw [sub_add_cancel, sub_add_cancel] at h
  linarith

theorem superior_zero (hcd : M.c < M.d) (h0 : M.c = 0) : (contract M.spec).Superior true false := by
  refine superior_of_val M.spec (fun φ hφ => ?_) chooser_id (M.util_true hcd)
  rw [val_true, val_false, h0, sub_zero]
  have := hφ.1 (show M.g - M.d ≤ M.g by linarith [M.d_pos])
  linarith

theorem justified_single (hcd : M.c < M.d) (hs : (contract M.spec).Superior true false) :
    {l | (contract M.spec).Justified l} = ({true} : Set Bool) :=
  General.Cascade.justified_eq_single (fun k _ => General.Cascade.bool_cover true k) (M.justified_true hcd).1 hs

theorem cascade (hcd : M.c < M.d) (I : Institutions (contract M.spec)) (t : ℝ) :
    (contract M.spec).Cascade I t = {true} := by
  rcases M.c_nonneg.eq_or_lt with h0 | h0
  · exact cascade_of_single (M.justified_single hcd (M.superior_zero hcd h0.symm))
  · rcases lt_or_ge (M.p - M.c) (M.g - M.d) with h | h
    · exact M.cascade_split h0 hcd h I t
    · exact cascade_of_single (M.justified_single hcd (M.superior hcd h))

theorem cascade_of_justified (hT : (contract M.spec).Justified true) (hF : (contract M.spec).Justified false)
    (I : Institutions (contract M.spec)) (t : ℝ) : (contract M.spec).Cascade I t = {true} :=
  General.Cascade.cascade_of_pair_step1 (fun k _ => General.Cascade.bool_cover true k) hT hF M.step1_veiled.1
    M.step1_veiled.2

end SMData

noncomputable def SMData.witness : SMData where
  p := 10
  c := 2
  g := 3
  d := 1
  c_nonneg := by norm_num
  c_le := by norm_num
  g_nonneg := by norm_num
  d_pos := by norm_num

namespace SMData.Witness

theorem against_util (I : Institutions (contract SMData.witness.spec)) (t : ℝ) :
    val SMData.witness.spec id true < val SMData.witness.spec id false ∧
      (contract SMData.witness.spec).Cascade I t = {true} := by
  have hp : SMData.witness.p = 10 := rfl
  have hc : SMData.witness.c = 2 := rfl
  have hg : SMData.witness.g = 3 := rfl
  have hd : SMData.witness.d = 1 := rfl
  have hu : val SMData.witness.spec id true < val SMData.witness.spec id false := by
    rw [SMData.val_true, SMData.val_false, hp, hc, hg, hd]
    simp only [id]
    norm_num
  have hm : val SMData.witness.spec (fun x => min x (5 / 2)) false <
      val SMData.witness.spec (fun x => min x (5 / 2)) true := by
    rw [SMData.val_true, SMData.val_false, hp, hc, hg, hd]
    norm_num [min_def]
  refine ⟨hu, SMData.cascade_of_justified SMData.witness ?_ ?_ I t⟩
  · refine justified_of_val SMData.witness.spec true fun l' hl' => ?_
    cases l'
    · exact ⟨_, chooser_min _, hm⟩
    · exact absurd rfl hl'
  · refine justified_of_val SMData.witness.spec false fun l' hl' => ?_
    cases l'
    · exact absurd rfl hl'
    · exact ⟨id, chooser_id, hu⟩

end SMData.Witness

structure SPData where
  g : ℝ
  a : ℝ
  b : ℝ
  g_nonneg : 0 ≤ g
  a_pos : 0 < a
  b_pos : 0 < b

namespace SPData

variable (M : SPData)

noncomputable abbrev spec : Spec (Fin 3) where
  kind _ := .human
  Law := Bool
  goods _ _ _ := M.g
  suffering l _ x := if l = true then (if x = 0 then M.a else 0) else (if x = 0 then 0 else M.b)
  animalChance := 1 / 2
  cap := 3 * M.g
  goods_nonneg _ _ _ := M.g_nonneg
  suffering_nonneg _ _ _ := by
    have := M.a_pos; have := M.b_pos
    split_ifs <;> linarith
  animalChance_pos := by norm_num
  animalChance_lt := by norm_num
  budget _ _ := by
    simp only [Fin.sum_univ_three]
    linarith

theorem val_true (φ : ℝ → ℝ) : val M.spec φ true = 2 * (φ (M.g - M.a) + 2 * φ M.g) := by
  simp [val, Fin.sum_univ_three]
  ring

theorem val_false (φ : ℝ → ℝ) : val M.spec φ false = 2 * (φ M.g + 2 * φ (M.g - M.b)) := by
  simp [val, Fin.sum_univ_three]
  ring

theorem step1 (hba : M.b < M.a) : ProtectsExAnte (contract M.spec) false ∧ ¬ ProtectsExAnte (contract M.spec) true := by
  constructor
  · refine affected_passes (C := contract M.spec) (l := false) (l' := true) (fun k _ => by cases k <;> simp) fun s x _ => ?_
    refine ⟨.inr 0, ?_, ?_⟩
    · rw [expSuffering_inr, expSuffering_inr]
      simp [Fin.sum_univ_two]
      linarith [M.a_pos]
    · rcases x with i | x
      · rw [expSuffering_inl, expSuffering_inr]
        simp [Fin.sum_univ_two]
        linarith [M.a_pos]
      · rw [expSuffering_inr, expSuffering_inr]
        fin_cases x <;> simp [Fin.sum_univ_two] <;> linarith [M.a_pos]
  · refine affected_fails (C := contract M.spec) (l := true) (l' := false) (Set.mem_univ _) (s := 0) (x := .inr 0) ?_ (fun h => h) ?_ ?_
    · show (if false = true then (if (0 : Fin 3) = 0 then M.a else 0) else (if (0 : Fin 3) = 0 then 0 else M.b)) <
        (if true = true then (if (0 : Fin 3) = 0 then M.a else 0) else (if (0 : Fin 3) = 0 then 0 else M.b))
      simp [M.a_pos]
    · rw [expWelfare_inr, expWelfare_inr]
      simp [Fin.sum_univ_two]
      linarith [M.a_pos]
    · intro y hy
      rcases y with i | y
      · simp at hy
      · rw [expSuffering_inr, expSuffering_inr] at hy ⊢
        fin_cases y <;> simp [Fin.sum_univ_two] at hy ⊢ <;> linarith [M.a_pos, M.b_pos]

theorem util_true (h : M.a < 2 * M.b) : val M.spec id false < val M.spec id true := by
  rw [val_true, val_false]
  simp only [id]
  linarith

theorem caut_false (hba : M.b < M.a) :
    val M.spec (fun x => min x (M.g - M.b)) true < val M.spec (fun x => min x (M.g - M.b)) false := by
  rw [val_true, val_false]
  have h1 : min (M.g - M.a) (M.g - M.b) = M.g - M.a := min_eq_left (by linarith)
  have h2 : min M.g (M.g - M.b) = M.g - M.b := min_eq_right (by linarith [M.b_pos])
  simp only [h1, h2, min_self]
  linarith

theorem against_util (hba : M.b < M.a) (h2 : M.a < 2 * M.b) :
    val M.spec id false < val M.spec id true ∧ stepP5 (contract M.spec) = {false} := by
  refine ⟨M.util_true h2, General.Cascade.filterOr_eq_of_cover (P := ProtectsExAnte _) (b := true) ?_
    (fun k _ => General.Cascade.bool_cover false k) (M.step1 hba).1 (M.step1 hba).2⟩
  exact justified_of_val M.spec false fun l' hl' => by
    cases l'
    · exact absurd rfl hl'
    · exact ⟨_, chooser_min _, M.caut_false hba⟩

theorem band_veiled :
    stepSuffering (contract M.spec) {l | (contract M.spec).Justified l} = {l | (contract M.spec).Justified l} :=
  stepSuffering_idle M.spec M.g fun _ _ _ => rfl

theorem superior_true (hab : M.a < M.b) : (contract M.spec).Superior true false := by
  refine superior_of_val M.spec (fun φ hφ => ?_) chooser_id (M.util_true (by linarith [M.a_pos]))
  rw [val_true, val_false]
  have h1 := hφ.1 (show M.g - M.b ≤ M.g - M.a by linarith)
  have h2 := hφ.1 (show M.g - M.b ≤ M.g by linarith [M.b_pos])
  linarith

theorem superior_false (h2 : 2 * M.b ≤ M.a) : (contract M.spec).Superior false true := by
  refine superior_of_val M.spec (fun φ hφ => ?_) (chooser_min (M.g - M.b)) (M.caut_false (by linarith [M.b_pos]))
  rw [val_true, val_false]
  have h := Suffering.two_point hφ (x := M.g - 2 * M.b) (y := M.g - M.b) (σ := M.b) (σ' := M.b)
    (by linarith [M.b_pos]) M.b_pos.le le_rfl
  rw [show M.g - M.b + M.b = M.g by ring, show M.g - 2 * M.b + M.b = M.g - M.b by ring] at h
  have h3 := hφ.1 (show M.g - M.a ≤ M.g - 2 * M.b by linarith)
  linarith

theorem single_of_superior {l l' : Bool} (hne : l' ≠ l) (hs : (contract M.spec).Superior l l')
    (hl : (contract M.spec).Justified l) : {k | (contract M.spec).Justified k} = ({l} : Set Bool) :=
  General.Cascade.justified_eq_single (fun k _ => General.Cascade.bool_cover_of_ne hne k) hl.1 hs

theorem cascade (I : Institutions (contract M.spec)) (t : ℝ) :
    (M.a < M.b → (contract M.spec).Cascade I t = {true}) ∧
      (2 * M.b ≤ M.a → (contract M.spec).Cascade I t = {false}) := by
  constructor
  · intro hab
    have hs := M.superior_true hab
    refine cascade_of_single (M.single_of_superior (l := true) (l' := false) (by decide) hs ?_)
    exact justified_of_val M.spec true fun l' hl' => by
      cases l'
      · exact ⟨id, chooser_id, M.util_true (by linarith [M.a_pos])⟩
      · exact absurd rfl hl'
  · intro h2
    have hba : M.b < M.a := by linarith [M.b_pos]
    have hs := M.superior_false h2
    refine cascade_of_single (M.single_of_superior (l := false) (l' := true) (by decide) hs ?_)
    exact justified_of_val M.spec false fun l' hl' => by
      cases l'
      · exact absurd rfl hl'
      · exact ⟨_, chooser_min _, M.caut_false hba⟩

end SPData

structure EXData where
  g : ℝ
  u : ℝ
  r : ℝ
  g_nonneg : 0 ≤ g
  u_pos : 0 < u
  r_pos : 0 < r

namespace EXData

variable (M : EXData)

noncomputable abbrev spec : Spec (Fin 2) where
  kind _ := .human
  Law := Bool
  goods _ _ _ := M.g
  suffering l s x := if l = true then (if x = s then M.u else 0) else M.r
  animalChance := 1 / 2
  cap := 2 * M.g
  goods_nonneg _ _ _ := M.g_nonneg
  suffering_nonneg _ _ _ := by
    have := M.u_pos; have := M.r_pos
    split_ifs <;> linarith
  animalChance_pos := by norm_num
  animalChance_lt := by norm_num
  budget _ _ := by
    simp only [Fin.sum_univ_two]
    linarith

theorem val_true (φ : ℝ → ℝ) : val M.spec φ true = 2 * (φ (M.g - M.u) + φ M.g) := by
  simp [val, Fin.sum_univ_two]
  ring

theorem val_false (φ : ℝ → ℝ) : val M.spec φ false = 4 * φ (M.g - M.r) := by
  simp [val, Fin.sum_univ_two]
  ring

theorem step1 (h2 : M.u < 2 * M.r) :
    ProtectsExAnte (contract M.spec) true ∧ ¬ ProtectsExAnte (contract M.spec) false := by
  constructor
  · intro s b l' _ hlt
    cases l'
    · rcases b with i | x
      · simp at hlt
      · refine Or.inr (Or.inl ?_)
        rw [expWelfare_inr, expWelfare_inr]
        fin_cases x <;> simp [Fin.sum_univ_two] <;> linarith
    · exact absurd hlt (lt_irrefl _)
  · refine affected_fails (C := contract M.spec) (l := false) (l' := true) (Set.mem_univ _) (s := 0) (x := .inr 1) ?_ (fun h => h) ?_ ?_
    · show (if true = true then (if (1 : Fin 2) = 0 then M.u else 0) else M.r) <
        (if false = true then (if (1 : Fin 2) = 0 then M.u else 0) else M.r)
      simp [M.r_pos]
    · rw [expWelfare_inr, expWelfare_inr]
      simp [Fin.sum_univ_two]
      linarith
    · intro y hy
      rcases y with i | y
      · simp at hy
      · rw [expSuffering_inr, expSuffering_inr] at hy
        fin_cases y <;> simp [Fin.sum_univ_two] at hy <;> linarith

theorem util_true (h2 : M.u < 2 * M.r) : val M.spec id false < val M.spec id true := by
  rw [val_true, val_false]
  simp only [id]
  linarith

theorem caut_false (hru : M.r < M.u) :
    val M.spec (fun x => min x (M.g - M.r)) true < val M.spec (fun x => min x (M.g - M.r)) false := by
  rw [val_true, val_false]
  have h1 : min (M.g - M.u) (M.g - M.r) = M.g - M.u := min_eq_left (by linarith)
  have h2 : min M.g (M.g - M.r) = M.g - M.r := min_eq_right (by linarith [M.r_pos])
  simp only [h1, h2, min_self]
  linarith

theorem justified_true (h2 : M.u < 2 * M.r) : (contract M.spec).Justified true :=
  justified_of_val M.spec true fun l' hl' => by
    cases l'
    · exact ⟨id, chooser_id, M.util_true h2⟩
    · exact absurd rfl hl'

theorem for_util (hru : M.r < M.u) (h2 : M.u < 2 * M.r) : stepP5 (contract M.spec) = {true} :=
  General.Cascade.filterOr_eq_of_cover (P := ProtectsExAnte _) (b := false) (M.justified_true h2)
    (fun k _ => General.Cascade.bool_cover true k) (M.step1 h2).1 (M.step1 h2).2

theorem band_veiled :
    stepSuffering (contract M.spec) {l | (contract M.spec).Justified l} = {l | (contract M.spec).Justified l} :=
  stepSuffering_idle M.spec M.g fun _ _ _ => rfl

theorem superior_true (hur : M.u ≤ M.r) : (contract M.spec).Superior true false := by
  refine superior_of_val M.spec (fun φ hφ => ?_) chooser_id (M.util_true (by linarith [M.r_pos]))
  rw [val_true, val_false]
  have h1 := hφ.1 (show M.g - M.r ≤ M.g - M.u by linarith)
  have h2 := hφ.1 (show M.g - M.r ≤ M.g by linarith [M.r_pos])
  linarith

theorem superior_false (h2 : 2 * M.r ≤ M.u) : (contract M.spec).Superior false true := by
  refine superior_of_val M.spec (fun φ hφ => ?_) (chooser_min (M.g - M.r)) (M.caut_false (by linarith [M.r_pos]))
  rw [val_true, val_false]
  have h := Suffering.two_point hφ (x := M.g - 2 * M.r) (y := M.g - M.r) (σ := M.r) (σ' := M.r)
    (by linarith [M.r_pos]) M.r_pos.le le_rfl
  rw [show M.g - M.r + M.r = M.g by ring, show M.g - 2 * M.r + M.r = M.g - M.r by ring] at h
  have h3 := hφ.1 (show M.g - M.u ≤ M.g - 2 * M.r by linarith)
  linarith

theorem single_of_superior {l l' : Bool} (hne : l' ≠ l) (hs : (contract M.spec).Superior l l')
    (hl : (contract M.spec).Justified l) : {k | (contract M.spec).Justified k} = ({l} : Set Bool) :=
  General.Cascade.justified_eq_single (fun k _ => General.Cascade.bool_cover_of_ne hne k) hl.1 hs

theorem cascade (I : Institutions (contract M.spec)) (t : ℝ) :
    (M.u ≤ M.r → (contract M.spec).Cascade I t = {true}) ∧
      (2 * M.r ≤ M.u → (contract M.spec).Cascade I t = {false}) := by
  constructor
  · intro hur
    exact cascade_of_single (M.single_of_superior (by decide) (M.superior_true hur)
      (M.justified_true (by linarith [M.r_pos])))
  · intro h2
    refine cascade_of_single (M.single_of_superior (l := false) (l' := true) (by decide) (M.superior_false h2) ?_)
    exact justified_of_val M.spec false fun l' hl' => by
      cases l'
      · exact absurd rfl hl'
      · exact ⟨_, chooser_min _, M.caut_false (by linarith [M.r_pos])⟩

end EXData

structure AWData where
  g : ℝ
  h : ℝ
  e : ℝ
  α : ℝ
  g_nonneg : 0 ≤ g
  h_pos : 0 < h
  e_pos : 0 < e
  α_pos : 0 < α
  α_lt : α < 1

namespace AWData

variable (M : AWData)

noncomputable abbrev spec : Spec (Fin 2) where
  kind x := if x = 0 then .human else .animal
  Law := Bool
  goods _ _ _ := M.g
  suffering l _ x := if l = true then (if x = 0 then M.h else 0) else (if x = 0 then 0 else M.e)
  animalChance := M.α
  cap := 2 * M.g
  goods_nonneg _ _ _ := M.g_nonneg
  suffering_nonneg _ _ _ := by
    have := M.h_pos; have := M.e_pos
    split_ifs <;> linarith
  animalChance_pos := M.α_pos
  animalChance_lt := M.α_lt
  budget _ _ := by
    simp only [Fin.sum_univ_two]
    linarith

theorem val_true (φ : ℝ → ℝ) : val M.spec φ true = 2 * (φ (M.g - M.h) + M.α * φ M.g) := by
  simp [val, Fin.sum_univ_two]
  ring

theorem val_false (φ : ℝ → ℝ) : val M.spec φ false = 2 * (φ M.g + M.α * φ (M.g - M.e)) := by
  simp [val, Fin.sum_univ_two]
  ring

theorem step1_ban (hhe : M.h < M.e) :
    ProtectsExAnte (contract M.spec) true ∧ ¬ ProtectsExAnte (contract M.spec) false := by
  constructor
  · refine affected_passes (C := contract M.spec) (l := true) (l' := false) (fun k _ => by cases k <;> simp) fun s x _ => ?_
    refine ⟨.inr 1, ?_, ?_⟩
    · rw [expSuffering_inr, expSuffering_inr]
      simp [Fin.sum_univ_two]
      linarith [M.e_pos]
    · rcases x with i | x
      · rw [expSuffering_inl, expSuffering_inr]
        simp [Fin.sum_univ_two]
        linarith [M.e_pos]
      · rw [expSuffering_inr, expSuffering_inr]
        fin_cases x <;> simp [Fin.sum_univ_two] <;> linarith [M.e_pos]
  · refine affected_fails (C := contract M.spec) (l := false) (l' := true) (Set.mem_univ _) (s := 0) (x := .inr 1) ?_ (fun h => h) ?_ ?_
    · show (if true = true then (if (1 : Fin 2) = 0 then M.h else 0) else (if (1 : Fin 2) = 0 then 0 else M.e)) <
        (if false = true then (if (1 : Fin 2) = 0 then M.h else 0) else (if (1 : Fin 2) = 0 then 0 else M.e))
      simp [M.e_pos]
    · rw [expWelfare_inr, expWelfare_inr]
      simp [Fin.sum_univ_two]
      linarith [M.e_pos]
    · intro y hy
      rcases y with i | y
      · simp at hy
      · rw [expSuffering_inr, expSuffering_inr] at hy ⊢
        fin_cases y <;> simp [Fin.sum_univ_two] at hy ⊢ <;> linarith [M.h_pos, M.e_pos]

theorem step1_take (heh : M.e < M.h) :
    ProtectsExAnte (contract M.spec) false ∧ ¬ ProtectsExAnte (contract M.spec) true := by
  constructor
  · refine affected_passes (C := contract M.spec) (l := false) (l' := true) (fun k _ => by cases k <;> simp) fun s x _ => ?_
    refine ⟨.inr 0, ?_, ?_⟩
    · rw [expSuffering_inr, expSuffering_inr]
      simp [Fin.sum_univ_two]
      linarith [M.h_pos]
    · rcases x with i | x
      · rw [expSuffering_inl, expSuffering_inr]
        simp [Fin.sum_univ_two]
        linarith [M.h_pos]
      · rw [expSuffering_inr, expSuffering_inr]
        fin_cases x <;> simp [Fin.sum_univ_two] <;> linarith [M.h_pos]
  · refine affected_fails (C := contract M.spec) (l := true) (l' := false) (Set.mem_univ _) (s := 0) (x := .inr 0) ?_ (fun h => h) ?_ ?_
    · show (if false = true then (if (0 : Fin 2) = 0 then M.h else 0) else (if (0 : Fin 2) = 0 then 0 else M.e)) <
        (if true = true then (if (0 : Fin 2) = 0 then M.h else 0) else (if (0 : Fin 2) = 0 then 0 else M.e))
      simp [M.h_pos]
    · rw [expWelfare_inr, expWelfare_inr]
      simp [Fin.sum_univ_two]
      linarith [M.h_pos]
    · intro y hy
      rcases y with i | y
      · simp at hy
      · rw [expSuffering_inr, expSuffering_inr] at hy ⊢
        fin_cases y <;> simp [Fin.sum_univ_two] at hy ⊢ <;> linarith [M.h_pos, M.e_pos]

theorem ban_in_band (h1 : M.α * M.e < M.h) (h2 : M.h < M.e) :
    val M.spec id true < val M.spec id false ∧ stepP5 (contract M.spec) = {true} := by
  have hu : val M.spec id true < val M.spec id false := by
    rw [val_true, val_false]
    simp only [id]
    nlinarith
  have hc : val M.spec (fun x => min x (M.g - M.h)) false < val M.spec (fun x => min x (M.g - M.h)) true := by
    rw [val_true, val_false]
    have k1 : min M.g (M.g - M.h) = M.g - M.h := min_eq_right (by linarith [M.h_pos])
    have k2 : min (M.g - M.e) (M.g - M.h) = M.g - M.e := min_eq_left (by linarith)
    simp only [k1, k2, min_self]
    nlinarith [M.α_pos]
  refine ⟨hu, General.Cascade.filterOr_eq_of_cover (P := ProtectsExAnte _) (b := false) ?_
    (fun k _ => General.Cascade.bool_cover true k) (M.step1_ban h2).1 (M.step1_ban h2).2⟩
  exact justified_of_val M.spec true fun l' hl' => by
    cases l'
    · exact ⟨_, chooser_min _, hc⟩
    · exact absurd rfl hl'

theorem band_veiled :
    stepSuffering (contract M.spec) {l | (contract M.spec).Justified l} = {l | (contract M.spec).Justified l} :=
  stepSuffering_idle M.spec M.g fun _ _ _ => rfl

theorem take_of_justified (heh : M.e < M.h) (hT : (contract M.spec).Justified true)
    (hF : (contract M.spec).Justified false) : stepP5 (contract M.spec) = {false} :=
  General.Cascade.filterOr_eq_of_cover (P := ProtectsExAnte _) (b := true) hF
    (fun k _ => General.Cascade.bool_cover false k) (M.step1_take heh).1 (M.step1_take heh).2

end AWData

noncomputable def specInst {B : Type} [Fintype B] (S : Spec B) : Institutions (contract S) where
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

section Criminal

theorem R27_4_permission (M : SMData) (hcd : M.c < M.d) (I : Institutions (contract M.spec)) (t : ℝ) :
    (contract M.spec).Cascade I t = {true} :=
  M.cascade hcd I t

theorem R25_2_bar (M : SMData) (I : Institutions (contract M.spec)) (t : ℝ) :
    (M.c < M.d → (contract M.spec).Cascade I t = {true}) ∧
      ((contract M.spec).Justified true → (contract M.spec).Justified false →
        (contract M.spec).Cascade I t = {true}) :=
  ⟨fun h => M.cascade h I t, fun hT hF => M.cascade_of_justified hT hF I t⟩

theorem R18_3_review (M : SMData) (I : Institutions (contract M.spec)) (t : ℝ) :
    (M.c < M.d → (contract M.spec).Cascade I t = {true}) ∧
      ((contract M.spec).Justified true → (contract M.spec).Justified false →
        (contract M.spec).Cascade I t = {true}) :=
  R25_2_bar M I t

theorem R5_1_measure (M : SMData) (I : Institutions (contract M.spec)) (t : ℝ) :
    (M.c < M.d → (contract M.spec).Cascade I t = {true}) ∧
      ((contract M.spec).Justified true → (contract M.spec).Justified false →
        (contract M.spec).Cascade I t = {true}) :=
  R25_2_bar M I t

theorem R42_fine (M : SMData) (hT : (contract M.spec).Justified true) (hF : (contract M.spec).Justified false)
    (I : Institutions (contract M.spec)) (t : ℝ) : (contract M.spec).Cascade I t = {true} :=
  M.cascade_of_justified hT hF I t

theorem R47_fine (M : SMData) (I : Institutions (contract M.spec)) (t : ℝ) :
    (M.c < M.d → (contract M.spec).Cascade I t = {true}) ∧
      ((contract M.spec).Justified true → (contract M.spec).Justified false →
        (contract M.spec).Cascade I t = {true}) :=
  R25_2_bar M I t

theorem R28_4_per_being (M : SPData) (I : Institutions (contract M.spec)) (t : ℝ) :
    (M.a < M.b → (contract M.spec).Cascade I t = {true}) ∧
      (2 * M.b ≤ M.a → (contract M.spec).Cascade I t = {false}) :=
  M.cascade I t

theorem R28_4_not_hand (M : SPData) (hba : M.b < M.a) (h2 : M.a < 2 * M.b) :
    val M.spec id false < val M.spec id true ∧ stepP5 (contract M.spec) = {false} :=
  M.against_util hba h2

theorem R11_3_threshold (M : SPData) (I : Institutions (contract M.spec)) (t : ℝ) :
    (M.a < M.b → (contract M.spec).Cascade I t = {true}) ∧
      (2 * M.b ≤ M.a → (contract M.spec).Cascade I t = {false}) :=
  M.cascade I t

theorem R12_threshold (M : SPData) (I : Institutions (contract M.spec)) (t : ℝ) :
    (M.a < M.b → (contract M.spec).Cascade I t = {true}) ∧
      (2 * M.b ≤ M.a → (contract M.spec).Cascade I t = {false}) :=
  M.cascade I t

theorem R2_4_per_being (M : SPData) (I : Institutions (contract M.spec)) (t : ℝ) :
    (M.a < M.b → (contract M.spec).Cascade I t = {true}) ∧
      (2 * M.b ≤ M.a → (contract M.spec).Cascade I t = {false}) :=
  M.cascade I t

theorem R7_4_per_being (M : SPData) (I : Institutions (contract M.spec)) (t : ℝ) :
    (M.a < M.b → (contract M.spec).Cascade I t = {true}) ∧
      (2 * M.b ≤ M.a → (contract M.spec).Cascade I t = {false}) :=
  M.cascade I t

theorem R19_4_per_being (M : SPData) (I : Institutions (contract M.spec)) (t : ℝ) :
    (M.a < M.b → (contract M.spec).Cascade I t = {true}) ∧
      (2 * M.b ≤ M.a → (contract M.spec).Cascade I t = {false}) :=
  M.cascade I t

theorem R55_1_per_being (M : SPData) (I : Institutions (contract M.spec)) (t : ℝ) :
    (M.a < M.b → (contract M.spec).Cascade I t = {true}) ∧
      (2 * M.b ≤ M.a → (contract M.spec).Cascade I t = {false}) :=
  M.cascade I t

theorem R26_1_2_threshold {W : World} {C : Contract W} {force noAct : C.Law} {innocent defender : W.Being}
    {q h A : ℝ} (P : PosteriorCase C force noAct innocent defender q h A)
    (hJ : {l | C.Justified l} = {force, noAct}) :
    (h / (h + A) < q → stepP5 C = {force}) ∧ (q < h / (h + A) → stepP5 C = {noAct}) :=
  P.cascade hJ

theorem R25_6_threshold {W : World} {C : Contract W} {force noAct : C.Law} {attacker defender : W.Being}
    {q f A : ℝ} (P : PosteriorCase C force noAct attacker defender q f A)
    (hJ : {l | C.Justified l} = {force, noAct}) :
    (f / (f + A) < q → stepP5 C = {force}) ∧ (q < f / (f + A) → stepP5 C = {noAct}) :=
  P.cascade hJ

theorem R43_2_threshold {W : World} {C : Contract W} {access noAct : C.Law} {target victim : W.Being}
    {q D H : ℝ} (P : PosteriorCase C access noAct target victim q D H)
    (hJ : {l | C.Justified l} = {access, noAct}) :
    (D / (D + H) < q → stepP5 C = {access}) ∧ (q < D / (D + H) → stepP5 C = {noAct}) :=
  P.cascade hJ

theorem R25_4a_no_duty {W : World} {C : Contract W} {I : Institutions C} {t : ℝ} {duty stand : C.Law}
    {b : W.Being} {x : W.Liberty} (hJ : {l | C.Justified l} = {duty, stand}) (hx : ¬ C.free duty b x)
    (hlift : I.lift duty b x = stand) (hfeas : stand ∈ C.feasible)
    (hu : ∀ᶠ T in atTop, C.value T id duty ≤ C.value T id stand)
    (hF : WeighedFreedomStrict C I.competent I.lift stand) (hP : VeiledProtects C duty ↔ VeiledProtects C stand) :
    C.Cascade I t = {stand} :=
  freedom_settles_alike hJ hx hlift hfeas hu hF hP

theorem R25_4d_two_steps {W : World} {C : Contract W} {I : Institutions C} {t : ℝ} {duty stand : C.Law}
    {b : W.Being} {x : W.Liberty} (hJ : {l | C.Justified l} = {duty, stand}) (hx : ¬ C.free duty b x)
    (hlift : I.lift duty b x = stand) (hfeas : stand ∈ C.feasible)
    (hu : ∀ᶠ T in atTop, C.value T id duty ≤ C.value T id stand)
    (hF : WeighedFreedomStrict C I.competent I.lift stand) :
    (VeiledProtects C duty ∧ ¬ VeiledProtects C stand → C.Cascade I t = {duty}) ∧
      (¬ (VeiledProtects C duty ∧ ¬ VeiledProtects C stand) → C.Cascade I t = {stand}) :=
  freedom_settles hJ hx hlift hfeas hu hF

theorem R32_4_capacity {W : World} {C : Contract W} {I : Institutions C} {t : ℝ} {capacity age : C.Law}
    (h3 : stepChecks C I {l | C.Justified l} = {capacity, age})
    (hE : EqualRightsAmong C (AlikeV C) capacity) (hU : ¬ EqualRightsAmong C (AlikeV C) age) :
    C.Cascade I t = {capacity} :=
  rights_settles h3 hE hU

theorem R26_4_fund {W : World} {C : Contract W} {noClaim claim : C.Law} {payer innocent : W.Being}
    (hxy : payer ≠ innocent) (hch : C.chance payer = C.chance innocent) {s₀ : C.State} {d : ℝ} (hd : 0 ≤ d)
    (hno : C.welfare noClaim s₀ innocent + d ≤ C.welfare noClaim s₀ payer - d)
    (hx : C.welfare claim s₀ payer = C.welfare noClaim s₀ payer - d)
    (hy : C.welfare claim s₀ innocent = C.welfare noClaim s₀ innocent + d)
    (hrest : ∀ s b, (s ≠ s₀ ∨ (b ≠ payer ∧ b ≠ innocent)) → C.welfare claim s b = C.welfare noClaim s b) :
    C.Prefers claim noClaim :=
  pigou_dalton hxy hch hd hno hx hy hrest

end Criminal

section Markets

theorem M4_2_ban (M : SMData) (I : Institutions (contract M.spec)) (t : ℝ) :
    (M.c < M.d → (contract M.spec).Cascade I t = {true}) ∧
      ((contract M.spec).Justified true → (contract M.spec).Justified false →
        (contract M.spec).Cascade I t = {true}) :=
  R25_2_bar M I t

theorem M83_2_licence (M : SMData) (I : Institutions (contract M.spec)) (t : ℝ) :
    (M.c < M.d → (contract M.spec).Cascade I t = {true}) ∧
      ((contract M.spec).Justified true → (contract M.spec).Justified false →
        (contract M.spec).Cascade I t = {true}) :=
  R25_2_bar M I t

theorem M87_1_control (M : SMData) (I : Institutions (contract M.spec)) (t : ℝ) :
    (M.c < M.d → (contract M.spec).Cascade I t = {true}) ∧
      ((contract M.spec).Justified true → (contract M.spec).Justified false →
        (contract M.spec).Cascade I t = {true}) :=
  R25_2_bar M I t

theorem M33_3_upper (M : SMData) (I : Institutions (contract M.spec)) (t : ℝ) :
    (M.c < M.d → (contract M.spec).Cascade I t = {true}) ∧
      ((contract M.spec).Justified true → (contract M.spec).Justified false →
        (contract M.spec).Cascade I t = {true}) :=
  R25_2_bar M I t

theorem M39_2_health (M : SMData) (I : Institutions (contract M.spec)) (t : ℝ) :
    (M.c < M.d → (contract M.spec).Cascade I t = {true}) ∧
      ((contract M.spec).Justified true → (contract M.spec).Justified false →
        (contract M.spec).Cascade I t = {true}) :=
  R25_2_bar M I t

theorem M39_2_economic {W : World} {C : Contract W} {I : Institutions C} {t : ℝ} {pool rating : C.Law}
    {b : W.Being} {x : W.Liberty} (hJ : {l | C.Justified l} = {pool, rating}) (hx : ¬ C.free pool b x)
    (hlift : I.lift pool b x = rating) (hfeas : rating ∈ C.feasible)
    (hu : ∀ᶠ T in atTop, C.value T id pool ≤ C.value T id rating)
    (hF : WeighedFreedomStrict C I.competent I.lift rating)
    (hP : VeiledProtects C pool ↔ VeiledProtects C rating) : C.Cascade I t = {rating} :=
  freedom_settles_alike hJ hx hlift hfeas hu hF hP

theorem M3_5_regulation (M : EXData) (I : Institutions (contract M.spec)) (t : ℝ) :
    (M.u ≤ M.r → (contract M.spec).Cascade I t = {true}) ∧
      (2 * M.r ≤ M.u → (contract M.spec).Cascade I t = {false}) :=
  M.cascade I t

theorem M97_1_benefit (M : EXData) (I : Institutions (contract M.spec)) (t : ℝ) :
    (M.u ≤ M.r → (contract M.spec).Cascade I t = {true}) ∧
      (2 * M.r ≤ M.u → (contract M.spec).Cascade I t = {false}) :=
  M.cascade I t

theorem M97_2_life_years (M : EXData) (hru : M.r < M.u) (h2 : M.u < 2 * M.r) :
    stepP5 (contract M.spec) = {true} :=
  M.for_util hru h2

theorem M45_5_band {W : World} {C : Contract W} {I : Institutions C} {t : ℝ} {measure present : C.Law}
    {b : W.Being} {x : W.Liberty} (hJ : {l | C.Justified l} = {measure, present}) (hx : ¬ C.free measure b x)
    (hlift : I.lift measure b x = present) (hfeas : present ∈ C.feasible)
    (hu : ∀ᶠ T in atTop, C.value T id measure ≤ C.value T id present)
    (hF : WeighedFreedomStrict C I.competent I.lift present) :
    (VeiledProtects C measure ∧ ¬ VeiledProtects C present → C.Cascade I t = {measure}) ∧
      (¬ (VeiledProtects C measure ∧ ¬ VeiledProtects C present) → C.Cascade I t = {present}) :=
  freedom_settles hJ hx hlift hfeas hu hF

theorem M69_2_trait {W : World} {C : Contract W} {I : Institutions C} {t : ℝ} {ban use : C.Law}
    {b : W.Being} {x : W.Liberty} (hJ : {l | C.Justified l} = {ban, use}) (hx : ¬ C.free ban b x)
    (hlift : I.lift ban b x = use) (hfeas : use ∈ C.feasible)
    (hu : ∀ᶠ T in atTop, C.value T id ban ≤ C.value T id use)
    (hF : WeighedFreedomStrict C I.competent I.lift use) :
    (VeiledProtects C ban ∧ ¬ VeiledProtects C use → C.Cascade I t = {ban}) ∧
      (¬ (VeiledProtects C ban ∧ ¬ VeiledProtects C use) → C.Cascade I t = {use}) :=
  freedom_settles hJ hx hlift hfeas hu hF

end Markets

section Intl

theorem I8_3_band (M : AWData) (h1 : M.α * M.e < M.h) (h2 : M.h < M.e) :
    val M.spec id true < val M.spec id false ∧ stepP5 (contract M.spec) = {true} :=
  M.ban_in_band h1 h2

theorem I8_3_take (M : AWData) (heh : M.e < M.h) (hT : (contract M.spec).Justified true)
    (hF : (contract M.spec).Justified false) : stepP5 (contract M.spec) = {false} :=
  M.take_of_justified heh hT hF

theorem I11_2_I20_2_survival (M : SMData) (I : Institutions (contract M.spec)) (t : ℝ) :
    (M.c < M.d → (contract M.spec).Cascade I t = {true}) ∧
      ((contract M.spec).Justified true → (contract M.spec).Justified false →
        (contract M.spec).Cascade I t = {true}) :=
  R25_2_bar M I t

theorem I85_3_child (M : SMData) (I : Institutions (contract M.spec)) (t : ℝ) :
    (M.c < M.d → (contract M.spec).Cascade I t = {true}) ∧
      ((contract M.spec).Justified true → (contract M.spec).Justified false →
        (contract M.spec).Cascade I t = {true}) :=
  R25_2_bar M I t

theorem I66_2_insurance (M : SMData) (I : Institutions (contract M.spec)) (t : ℝ) :
    (M.c < M.d → (contract M.spec).Cascade I t = {true}) ∧
      ((contract M.spec).Justified true → (contract M.spec).Justified false →
        (contract M.spec).Cascade I t = {true}) :=
  R25_2_bar M I t

theorem I1_9_channel (M : SMData) (I : Institutions (contract M.spec)) (t : ℝ) :
    (M.c < M.d → (contract M.spec).Cascade I t = {true}) ∧
      ((contract M.spec).Justified true → (contract M.spec).Justified false →
        (contract M.spec).Cascade I t = {true}) :=
  R25_2_bar M I t

theorem I16_4_exception {W : World} {C : Contract W} {act noAct : C.Law} {a v : W.Being} {q D H : ℝ}
    (P : PosteriorCase C act noAct a v q D H) (hJ : {l | C.Justified l} = {act, noAct}) :
    (D / (D + H) < q → stepP5 C = {act}) ∧ (q < D / (D + H) → stepP5 C = {noAct}) :=
  P.cascade hJ

theorem I17_6_test {W : World} {C : Contract W} {force noAct : C.Law} {a v : W.Being} {q D H : ℝ}
    (P : PosteriorCase C force noAct a v q D H)
    (hJ : {l | C.Justified l} = {force, noAct}) :
    (D / (D + H) < q → stepP5 C = {force}) ∧ (q < D / (D + H) → stepP5 C = {noAct}) :=
  P.cascade hJ

theorem I15_5_idle {W : World} {C : Contract W} (h : ∀ l l' s b, C.suffering l s b = C.suffering l' s b)
    (S : Set C.Law) : stepSuffering C S = S :=
  step1_idle_of_equal_suffering h S

theorem I15_5_per_being (M : SPData) (I : Institutions (contract M.spec)) (t : ℝ) :
    (M.a < M.b → (contract M.spec).Cascade I t = {true}) ∧
      (2 * M.b ≤ M.a → (contract M.spec).Cascade I t = {false}) :=
  M.cascade I t

end Intl

section Tax

theorem X6_4_nit (M : SMData) (I : Institutions (contract M.spec)) (t : ℝ) :
    (M.c < M.d → (contract M.spec).Cascade I t = {true}) ∧
      ((contract M.spec).Justified true → (contract M.spec).Justified false →
        (contract M.spec).Cascade I t = {true}) :=
  R25_2_bar M I t

theorem X6_4_witness (I : Institutions (contract SMData.witness.spec)) (t : ℝ) :
    val SMData.witness.spec id true < val SMData.witness.spec id false ∧
      (contract SMData.witness.spec).Cascade I t = {true} :=
  SMData.Witness.against_util I t

theorem X48_1_universal (M : SMData) (I : Institutions (contract M.spec)) (t : ℝ) :
    (M.c < M.d → (contract M.spec).Cascade I t = {true}) ∧
      ((contract M.spec).Justified true → (contract M.spec).Justified false →
        (contract M.spec).Cascade I t = {true}) :=
  R25_2_bar M I t

theorem X49_3_basic_income (M : SMData) (I : Institutions (contract M.spec)) (t : ℝ) :
    (M.c < M.d → (contract M.spec).Cascade I t = {true}) ∧
      ((contract M.spec).Justified true → (contract M.spec).Justified false →
        (contract M.spec).Cascade I t = {true}) :=
  R25_2_bar M I t

theorem X_deprivation {W : World} {C : Contract W} {I : Institutions C} {t : ℝ} {lU lM : C.Law}
    (hJ : {l | C.Justified l} = {lM, lU}) (hf : ∀ k ∈ C.feasible, k = lU ∨ k = lM) (hU : lU ∈ C.feasible)
    (hM : lM ∈ C.feasible) {σ : ℝ → ℝ} (hσ : Antitone σ) {θ : ℝ} (hθ : ∀ w, θ ≤ w → σ w = 0)
    (hsU : ∀ s b, C.suffering lU s b = σ (C.welfare lU s b)) (hsM : ∀ s b, C.suffering lM s b = σ (C.welfare lM s b))
    (hsafe : ∀ s b, C.welfare lM s b < C.welfare lU s b → θ ≤ C.welfare lM s b)
    {s : C.State} {x : W.Being} (hs : C.suffering lM s x < C.suffering lU s x) (hc : ¬ C.consents lU s x)
    (hw : C.expWelfare lU x < C.expWelfare lM x) : C.Cascade I t = {lM} :=
  deprivation_cascade hJ hf hU hM hσ hθ hsU hsM hsafe hs hc hw

theorem X_idle {W : World} {C : Contract W} (h : ∀ l l' s b, C.suffering l s b = C.suffering l' s b)
    (S : Set C.Law) : stepSuffering C S = S :=
  step1_idle_of_equal_suffering h S

end Tax

end Step1DefaultsB
end Lex
