import Lex.Criminal
import Lex.Tax
import Lex.Courts
import Lex.GeneralTheorems

open Finset

namespace Lex.ThreeActors

namespace Tax3

open Worlds.Gen3 (world B3 upto_univ)

noncomputable abbrev econU3 (L : Type) (F : Set L) (w : L → B3 → ℝ) : Contract world where
  Law := L
  feasible := F
  State := Fin 3
  states := Finset.univ
  mem_states := Finset.mem_univ
  prob _ := 1
  prob_pos _ := one_pos
  bad := Worlds.oneBad 3
  bad_actor _ _ _ := trivial
  some_bad := Worlds.oneBad_some_bad
  some_good s := (Worlds.oneBad_some_good (by norm_num) s).imp fun _ hb => ⟨trivial, hb⟩
  bad_possible b _ := Worlds.oneBad_possible (by norm_num) b
  chance _ := 1
  chance_pos _ := one_pos
  standing _ := 1
  standing_split := fun L => by simp
  copies_equal := fun _ _ _ => rfl
  persons_equal := fun _ _ _ _ => rfl
  animal_lower := fun _ _ h _ => by apply le_of_lt; cases h
  welfare l _ b := w l b
  suffering l _ b := max (-w l b) 0
  share l _ b := max (w l b) 0
  good _ x _ := x
  env l _ _ _ := ∑ b, max (w l b) 0
  use l _ _ _ := ∑ b, max (w l b) 0
  regen _ x := 2 * x
  suffering_nonneg := fun _ _ _ => le_max_right _ _
  suffering_sentient := fun _ _ _ h => absurd trivial h
  consents _ _ _ := False
  consents_party := fun _ _ _ h => h.elim
  welfare_eq := fun l _ b => (max_zero_sub_max_neg_zero_eq_self (w l b)).symm
  good_mono_share := fun _ _ _ _ h => h
  good_mono_env := fun _ _ => monotone_const
  use_nonneg := fun _ _ _ _ => Finset.sum_nonneg fun _ _ => le_max_right _ _
  env_nonneg := fun _ _ _ _ => Finset.sum_nonneg fun _ _ => le_max_right _ _
  env_step := fun _ _ _ _ => by ring
  regen_mono := fun _ a b h => by show 2 * a ≤ 2 * b; linarith
  share_nonneg := fun _ _ _ => le_max_right _ _
  budget := fun l _ _ _ g _ => Finset.sum_le_univ_sum_of_nonneg fun _ => le_max_right _ _
  Action := Unit
  act _ _ _ := ()
  payoffIf l _ b _ := w l b
  malice _ _ _ := 0
  malice_nonneg := fun _ _ _ => le_rfl
  malice_good := fun _ _ _ _ => rfl
  payoff_act := fun _ _ _ => by simp
  selfish _ _ := True
  self_interest := fun _ _ _ _ _ _ => le_rfl
  mostly_selfish := fun _ _ => by simp
  holds _ _ _ := True
  free _ _ _ := True
  Measure := Unit
  inForce _ _ := False
  without l _ := l
  without_feasible := fun _ _ _ h => h.elim
  Office := Unit
  Act := Unit
  coercive _ := False
  checks _ _ _ := True
  needs _ _ := Set.univ
  power _ _ _ _ := 0
  power_nonneg := fun _ _ _ _ => le_rfl
  power_total := fun _ _ _ _ => by simp
  Level := Unit
  Task := Unit
  smaller _ _ := False
  scope _ := Set.univ
  affected _ := Set.univ
  able _ _ := True
  assigned _ _ := ()
  smaller_scope := fun _ _ h => h.elim
  smaller_irrefl := fun _ h => h
  able_scope := fun _ _ _ => subset_rfl

theorem econU3_badMinority {L : Type} {F : Set L} {w : L → B3 → ℝ} : BadMinority (econU3 L F w) :=
  BadMinority.of_unique (fun b b' _ _ => Worlds.oneBad_chance_eq b b') (by simp) (fun _ => trivial) fun s => ⟨s, rfl, fun _ h => h⟩

theorem econU3_value {L : Type} {F : Set L} {w : L → B3 → ℝ} {T : ℕ} (hT : 1 ≤ T) (φ : ℝ → ℝ) (l : L) :
    (econU3 L F w).value T φ l = 3 * (φ (w l 0) + φ (w l 1) + φ (w l 2)) := by
  simp only [Contract.value, upto_univ hT]
  simp [Fin.sum_univ_three]
  ring

theorem wt_econU3 {L : Type} {F : Set L} {w : L → B3 → ℝ} (i : Bool) :
    Contract.wt (econU3 L F w) {0, 1} Tax.Models.tyM i = 1 := by
  cases i <;> simp [Contract.wt, Tax.Models.tyM, Finset.filter_insert, Finset.filter_singleton]

noncomputable def econU3_lift {L : Type} {F : Set L} (w : L → Fin 2 → B3 → ℝ) (hw : ∀ l b, w l 1 b = w l 0 b) :
    General.Lift (Tax.Models.econU L F w) (econU3 L F fun l b => w l 0 b) :=
  General.Lift.ofAffine id Function.surjective_id (fun _ => Iff.rfl) (3 / 2) (by norm_num) (fun _ _ => 0)
    fun T φ l => by
      simp [Contract.value, Fin.sum_univ_two, hw]
      ring

theorem econU3_justified_iff {L : Type} {F : Set L} (w : L → Fin 2 → B3 → ℝ) (hw : ∀ l b, w l 1 b = w l 0 b)
    (l : L) : (econU3 L F fun l b => w l 0 b).Justified l ↔ (Tax.Models.econU L F w).Justified l :=
  (econU3_lift w hw).justified_iff l

noncomputable abbrev mirC : Contract world :=
  econU3 Tax.Alloc {A | Tax.Admissible Tax.Models.vLq Tax.Models.vHq 1 1 0 A} fun A b => Tax.Models.wM A 0 b

theorem mir_badMinority : BadMinority mirC := econU3_badMinority

theorem mir_twoTypes : Tax.TwoTypes mirC {0, 1} Tax.Models.tyM Tax.Models.vLq Tax.Models.vHq 0 id where
  wL_pos := by rw [wt_econU3]; norm_num
  wH_pos := by rw [wt_econU3]; norm_num
  inside := fun A s b hb => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl <;> simp [Tax.Models.wM, Tax.Models.tyM]
  outside := fun A A' s b hb => by
    fin_cases b <;> simp_all [Tax.Models.wM]
  rich := fun A hA => ⟨A, by rw [wt_econU3, wt_econU3] at hA; exact hA, rfl⟩

theorem Astar_justified : mirC.Justified Tax.Models.Astar :=
  (econU3_justified_iff Tax.Models.wM (fun _ _ => rfl) _).2 Tax.Models.Astar_justified

theorem mir_lf_not_justified : ¬ mirC.Justified (Tax.lf 1 1 0 1 2) := fun h =>
  Tax.Models.mir_lf_not_justified ((econU3_justified_iff Tax.Models.wM (fun _ _ => rfl) _).1 h)

theorem mir_band {A : Tax.Alloc} (h : mirC.Justified A) : 2 / 3 ≤ A.yL ∧ A.yL ≤ 1 ∧ A.yH = 2 :=
  Tax.Models.mir_band ((econU3_justified_iff Tax.Models.wM (fun _ _ => rfl) _).1 h)

theorem R0q_justified : mirC.Justified Tax.Models.R0q :=
  (econU3_justified_iff Tax.Models.wM (fun _ _ => rfl) _).2 Tax.Models.R0q_justified

theorem mir_rich_needed :
    (econU3 Tax.Alloc {Tax.lf 1 1 0 1 2} fun A b => Tax.Models.wM A 0 b).Justified (Tax.lf 1 1 0 1 2) ∧
      (Tax.lf 1 1 0 1 2).cL = (Tax.lf 1 1 0 1 2).yL :=
  ⟨Contract.justified_of_feasible_eq_singleton rfl, by norm_num [Tax.lf]⟩

noncomputable abbrev taxC : Contract world := econU3 Bool Set.univ fun l b => Tax.Models.wTax l 0 b

theorem tu_needed : taxC.Justified false ∧ true ∈ taxC.feasible ∧
    ∀ s, Contract.total taxC Finset.univ false s < Contract.total taxC Finset.univ true s := by
  refine ⟨(econU3_justified_iff Tax.Models.wTax (fun _ _ => rfl) _).2 Tax.Models.tu_needed.1, Set.mem_univ _,
    fun s => ?_⟩
  simp [Contract.total, Fin.sum_univ_three, Tax.Models.wTax]
  norm_num

noncomputable abbrev modelA : Contract world :=
  econU3 MarketFailures.Models.Split MarketFailures.Models.FA fun p b => MarketFailures.Models.wA p 0 b

theorem modelA_TU : Contract.TU modelA {0, 1} := MarketFailures.Models.modelA3_TU

theorem tu_instance : ¬ modelA.Justified Tax.Models.zeroA := fun h =>
  Tax.Models.tu_instance (((MarketFailures.Models.extC3_lift MarketFailures.Models.FA 0 (-2)).justified_iff _).1 h)

noncomputable abbrev asC : Contract world :=
  econU3 Tax.SAlloc {A | Tax.SAdmissible Tax.Models.vLq Tax.Models.vHq Tax.Models.hq Tax.Models.hq 1 1 1 0 A}
    fun A b => Tax.Models.wS Tax.Models.hq A 0 b

theorem as_twoTypes :
    Tax.TwoTypesS asC {0, 1} Tax.Models.tyM Tax.Models.vLq Tax.Models.vHq Tax.Models.hq Tax.Models.hq 1 0 id where
  wL_pos := by rw [wt_econU3]; norm_num
  wH_pos := by rw [wt_econU3]; norm_num
  inside := fun A s b hb => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl <;> simp [Tax.Models.wS, Tax.Models.tyM]
  outside := fun A A' s b hb => by
    fin_cases b <;> simp_all [Tax.Models.wS]
  rich := fun A hA => ⟨A, by rw [wt_econU3, wt_econU3] at hA; exact hA, rfl⟩

theorem as_result {A : Tax.SAlloc} (h : asC.Justified A)
    (hA : Tax.SAdmissible Tax.Models.vLq Tax.Models.vHq Tax.Models.hq Tax.Models.hq 1 1 1 0 A) :
    A.bL = 1 ∧ A.bH = 1 :=
  Tax.Models.as_result ((econU3_justified_iff (Tax.Models.wS Tax.Models.hq) (fun _ _ => rfl) _).1 h) hA

noncomputable abbrev nsC : Contract world :=
  econU3 Tax.SAlloc {A | Tax.SAdmissible Tax.Models.vLq Tax.Models.vHq Tax.Models.hq Tax.Models.hq' 1 1 1 (-20) A}
    fun A b => Tax.Models.wS Tax.Models.hq' A 0 b

theorem ns_twoTypes :
    Tax.TwoTypesS nsC {0, 1} Tax.Models.tyM Tax.Models.vLq Tax.Models.vHq Tax.Models.hq Tax.Models.hq' 1 (-20)
      id where
  wL_pos := by rw [wt_econU3]; norm_num
  wH_pos := by rw [wt_econU3]; norm_num
  inside := fun A s b hb => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl <;> simp [Tax.Models.wS, Tax.Models.tyM]
  outside := fun A A' s b hb => by
    fin_cases b <;> simp_all [Tax.Models.wS]
  rich := fun A hA => ⟨A, by rw [wt_econU3, wt_econU3] at hA; exact hA, rfl⟩

theorem Ans_justified : nsC.Justified Tax.Models.Ans :=
  (econU3_justified_iff (Tax.Models.wS Tax.Models.hq') (fun _ _ => rfl) _).2 Tax.Models.Ans_justified

theorem separability_needed :
    nsC.Justified Tax.Models.Ans ∧ Tax.Models.Ans.bL ≠ 1 ∧
      (∀ b, b ≠ 1 → Tax.Models.hq b - 1 * b < Tax.Models.hq 1 - 1 * 1) ∧ Tax.Models.hq 1 ≠ Tax.Models.hq' 1 :=
  ⟨Ans_justified, by norm_num [Tax.Models.Ans], Tax.Models.hq_unique,
    by norm_num [Tax.Models.hq, Tax.Models.hq']⟩

noncomputable abbrev heC : Contract world :=
  econU3 (ℝ × ℝ) {p | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1} fun p b => Tax.Models.wHe p 0 b

theorem he_heirs : Tax.Heirs heC {0, 1} Tax.Models.tyM 1 4 0 2 (fun t τ => (t, τ)) where
  wL_pos := by rw [wt_econU3]; norm_num
  wH_pos := by rw [wt_econU3]; norm_num
  inside := fun t τ s b hb => by
    rw [wt_econU3, wt_econU3]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl <;> simp [Tax.Models.wHe, Tax.Models.tyM]
  outside := fun t τ t' τ' s b hb => by
    fin_cases b <;> simp_all [Tax.Models.wHe]
  feasible := fun t τ h1 h2 h3 h4 => ⟨h1, h2, h3, h4⟩
  x_nonneg := by norm_num
  x_le := by norm_num
  A_le := by norm_num

theorem he_justified : heC.Justified (3 / 8, 1) :=
  (econU3_justified_iff Tax.Models.wHe (fun _ _ => rfl) _).2 Tax.Models.he_justified

noncomputable abbrev raceC : Contract world := econU3 Bool Set.univ fun l b => Tax.Models.wRace l 0 b

theorem race_model :
    (∀ i x, Tax.Wj 10 1 1 2 (Function.update (fun _ : Fin 2 => Tax.tNash (Fin 2) 1 1 2) i x) i ≤
      Tax.Wj 10 1 1 2 (fun _ : Fin 2 => Tax.tNash (Fin 2) 1 1 2) i) ∧ ¬ raceC.Justified false :=
  ⟨Tax.Models.race_model.1, fun h =>
    Tax.Models.race_model.2 ((econU3_justified_iff Tax.Models.wRace (fun _ _ => rfl) _).1 h)⟩

theorem land_model : ¬ (econU3 Bool Set.univ fun l b => Tax.Models.wLand l 0 b).Justified false := fun h =>
  Tax.Models.land_model ((econU3_justified_iff Tax.Models.wLand (fun _ _ => rfl) _).1 h)

theorem models_badMinority :
    BadMinority mirC ∧ BadMinority taxC ∧ BadMinority modelA ∧ BadMinority asC ∧ BadMinority nsC ∧
      BadMinority heC ∧ BadMinority raceC ∧
      BadMinority (econU3 Bool Set.univ fun l b => Tax.Models.wLand l 0 b) :=
  ⟨econU3_badMinority, econU3_badMinority, econU3_badMinority, econU3_badMinority, econU3_badMinority,
    econU3_badMinority, econU3_badMinority, econU3_badMinority⟩

end Tax3

namespace Courts3

open Worlds (humans upto_humans)
open Courts (mass errAfter)

open Classical in

noncomputable abbrev court (n : ℕ) (luck : Fin (n + 1) → ℝ) (hluck : ∀ z, 0 < luck z) (L : Type) (feas : Set L)
    (σ : L → Fin 3 × Fin (n + 1) → Fin 3 → ℝ) (hσ : ∀ l s b, 0 ≤ σ l s b) : Contract (humans 3) where
  Law := L
  feasible := feas
  State := Fin 3 × Fin (n + 1)
  states := univ
  mem_states := mem_univ
  prob s := luck s.2 / 3
  prob_pos s := div_pos (hluck s.2) three_pos
  bad s b := Worlds.oneBad 3 s.1 b
  bad_actor _ _ _ := trivial
  some_bad s := ⟨s.1, rfl⟩
  some_good s := (Worlds.oneBad_some_good (by norm_num) s.1).imp fun _ hb => ⟨trivial, hb⟩
  bad_possible b _ := by
    obtain ⟨⟨s, hs⟩, s', hs'⟩ := Worlds.oneBad_possible (n := 3) (by norm_num) b
    exact ⟨⟨(s, 0), hs⟩, (s', 0), hs'⟩
  chance _ := 1
  chance_pos _ := one_pos
  standing _ := 1
  standing_split L := by
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_eq_one]
    exact Finset.card_eq_one.2 ⟨L, by ext; simp⟩
  copies_equal _ _ _ := rfl
  persons_equal _ _ _ _ := rfl
  animal_lower _ _ h _ := by apply le_of_lt; cases h
  welfare l s b := -σ l s b
  suffering := σ
  share _ _ _ := 0
  good _ x e := x + e
  env _ _ _ _ := 0
  use _ _ _ _ := 0
  regen _ x := x
  suffering_nonneg := hσ
  suffering_sentient _ _ _ h := absurd trivial h
  consents _ _ _ := False
  consents_party _ _ _ h := h.elim
  welfare_eq _ _ _ := by simp
  good_mono_share _ _ _ _ h := by simpa using h
  good_mono_env _ _ _ _ h := by simpa using h
  use_nonneg _ _ _ _ := le_rfl
  env_nonneg _ _ _ _ := le_rfl
  env_step _ _ _ _ := by simp
  regen_mono _ _ _ h := h
  share_nonneg _ _ _ := le_rfl
  budget _ _ _ _ _ _ := by simp
  Action := Unit
  act _ _ _ := ()
  payoffIf l s b x := if x = () then -σ l s b else -σ l s b - 1
  malice _ _ _ := 0
  malice_nonneg _ _ _ := le_rfl
  malice_good _ _ _ _ := rfl
  payoff_act _ _ _ := by simp
  selfish _ _ := True
  self_interest _ _ _ _ _ x := by cases x; exact le_rfl
  mostly_selfish _ _ := by
    have h : 0 < ∑ s ∈ (univ : Finset (Fin 3 × Fin (n + 1))), luck s.2 / 3 :=
      sum_pos (fun s _ => div_pos (hluck s.2) three_pos) univ_nonempty
    simp only [filter_true]
    linarith
  holds _ _ _ := True
  free _ _ _ := True
  Measure := Unit
  inForce _ _ := False
  without l _ := l
  without_feasible _ _ hl _ := hl
  Office := Unit
  Act := Unit
  coercive _ := False
  checks _ _ _ := False
  needs _ _ := ∅
  power _ _ _ _ := 0
  power_nonneg _ _ _ _ := le_rfl
  power_total _ _ _ _ := by simp
  Level := Unit
  Task := Unit
  smaller _ _ := False
  scope _ := Set.univ
  affected _ := Set.univ
  able _ _ := True
  assigned _ _ := ()
  smaller_scope _ _ h := h.elim
  smaller_irrefl _ h := h
  able_scope _ _ _ := subset_rfl

theorem court_badMinority (n : ℕ) (luck : Fin (n + 1) → ℝ) (hluck : ∀ z, 0 < luck z) (L : Type) (feas : Set L)
    (σ : L → Fin 3 × Fin (n + 1) → Fin 3 → ℝ) (hσ : ∀ l s b, 0 ≤ σ l s b) :
    BadMinority (court n luck hluck L feas σ hσ) :=
  BadMinority.of_unique (fun b b' _ _ => by
    dsimp only
    rw [Finset.sum_filter, Finset.sum_filter]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Worlds.oneBad]
    fin_cases b <;> fin_cases b' <;> simp) (by simp) (fun _ => trivial) fun s => ⟨s.1, rfl, fun _ h => h⟩

theorem mass_court4 {L : Type} {feas : Set L} {σ : L → Fin 3 × Fin 4 → Fin 3 → ℝ} {hσ : ∀ l s b, 0 ≤ σ l s b}
    {m : ℕ} (hm : m ≤ 2) (b : Fin 3) :
    mass (court 3 Courts.luck4 Courts.luck4_pos L feas σ hσ) (fun s _ => (s.2 : ℕ) + m < 3) b =
      errAfter (1 / 2) (1 / 2) 0 m := by
  interval_cases m <;>
    simp [mass, Fintype.sum_prod_type, Fin.sum_univ_four, Courts.luck4, errAfter] <;> norm_num

theorem total_court4 {L : Type} {feas : Set L} {σ : L → Fin 3 × Fin 4 → Fin 3 → ℝ} {hσ : ∀ l s b, 0 ≤ σ l s b}
    (τ : ℝ) : ∑ s ∈ (court 3 Courts.luck4 Courts.luck4_pos L feas σ hσ).states,
      (court 3 Courts.luck4 Courts.luck4_pos L feas σ hσ).prob s * τ = τ := by
  simp [Fintype.sum_prod_type, Fin.sum_univ_four, Courts.luck4]
  ring

noncomputable def courtLift {n : ℕ} {luck : Fin (n + 1) → ℝ} {hluck : ∀ z, 0 < luck z} {L : Type} {feas : Set L}
    {σ : L → Fin 2 × Fin (n + 1) → Fin 2 → ℝ} {hσ : ∀ l s b, 0 ≤ σ l s b}
    {σ3 : L → Fin 3 × Fin (n + 1) → Fin 3 → ℝ} {hσ3 : ∀ l s b, 0 ≤ σ3 l s b}
    (h0 : ∀ l k z, σ3 l (k, z) 0 = σ l (0, z) 0) (h1 : ∀ l k z, σ3 l (k, z) 1 = σ l (0, z) 1)
    (h2 : ∀ l s, σ3 l s 2 = 0) (hk : ∀ l z b, σ l (1, z) b = σ l (0, z) b) :
    General.Lift (Courts.court n luck hluck L feas σ hσ) (court n luck hluck L feas σ3 hσ3) :=
  General.Lift.ofAffine id Function.surjective_id (fun _ => Iff.rfl) 1 one_pos (fun _ φ => (∑ z, luck z) * φ 0)
    fun T φ l => by
      show ∑ s ∈ univ, ∑ b ∈ (humans 3).upto T, luck s.2 / 3 * 1 * φ (-σ3 l s b) =
        1 * ∑ s ∈ univ, ∑ b ∈ Courts.two.upto T, luck s.2 / 2 * 1 * φ (-σ l s b) + (∑ z, luck z) * φ 0
      simp only [upto_humans, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, h0, h1, h2, hk, neg_zero,
        mul_one, one_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      ring

noncomputable def σD (τ : ℝ) (l : Fin 3) (s : Fin 3 × Fin 4) (b : Fin 3) : ℝ :=
  if b = 0 then 1 + (if l = 2 then τ else 0) + (if (s.2 : ℕ) + (if l = 0 then 0 else 1) < 3 then 1 else 0)
  else if b = 1 then (if l = 1 then τ else 0) else 0

theorem σD_nonneg {τ : ℝ} (hτ : 0 ≤ τ) (l : Fin 3) (s : Fin 3 × Fin 4) (b : Fin 3) : 0 ≤ σD τ l s b := by
  unfold σD
  split_ifs <;> linarith

noncomputable abbrev CD (τ : ℝ) (hτ : 0 ≤ τ) (feas : Set (Fin 3)) : Contract (humans 3) :=
  court 3 Courts.luck4 Courts.luck4_pos (Fin 3) feas (σD τ) (σD_nonneg hτ)

noncomputable def liftD (τ : ℝ) (hτ : 0 ≤ τ) (feas : Set (Fin 3)) :
    General.Lift (Courts.CD τ hτ feas) (CD τ hτ feas) :=
  courtLift (fun _ _ _ => by simp [σD, Courts.σD]) (fun _ _ _ => by simp [σD, Courts.σD])
    (fun _ _ => by simp [σD]) fun _ _ _ => rfl

theorem disj01 : Disjoint ({0} : Finset (Fin 3)) {1} := Finset.disjoint_singleton.2 (by decide)

theorem eq_two {b : Fin 3} (h0 : b ∉ ({0} : Finset (Fin 3))) (h1 : b ∉ ({1} : Finset (Fin 3))) : b = 2 := by
  fin_cases b <;> simp_all

noncomputable def RD (τ : ℝ) (hτ : 0 ≤ τ) (feas : Set (Fin 3)) : Courts.Reform (CD τ hτ feas) 0 1 where
  parties := {0}
  payers := {1}
  disjoint := disj01
  t := -1
  w _ := -1
  L _ := 1
  w_le _ _ := le_rfl
  L_nonneg _ _ := zero_le_one
  wrong s _ := (s.2 : ℕ) + 0 < 3
  wrong' s _ := (s.2 : ℕ) + 1 < 3
  party_l s b hb := by
    rw [Finset.mem_singleton.1 hb]
    show -σD τ 0 s 0 = _
    simp only [σD]
    split_ifs <;> norm_num at *
  party_l' s b hb := by
    rw [Finset.mem_singleton.1 hb]
    show -σD τ 1 s 0 = _
    simp only [σD]
    split_ifs <;> norm_num at *
  cost _ _ := τ
  cost_nonneg _ _ := hτ
  payer_l' s j hj := by
    rw [Finset.mem_singleton.1 hj]
    show -σD τ 1 s 1 = -σD τ 0 s 1 - τ
    simp [σD]
  other s b hb hj := by
    rw [eq_two hb hj]
    show -σD τ 1 s 2 = -σD τ 0 s 2
    simp [σD]

theorem RD_progressive {τ : ℝ} (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) (feas : Set (Fin 3)) : (RD τ hτ feas).Progressive := by
  intro s j hj
  rw [Finset.mem_singleton.1 hj]
  show (-1 : ℝ) ≤ -σD τ 1 s 1
  simp [σD]
  exact hτ1

theorem RD_rates {τ : ℝ} (hτ : 0 ≤ τ) (feas : Set (Fin 3)) :
    ∀ b ∈ (RD τ hτ feas).parties, mass (CD τ hτ feas) (RD τ hτ feas).wrong b = 1 / 2 * 1 ∧
      mass (CD τ hτ feas) (RD τ hτ feas).wrong' b = 1 / 4 * 1 := by
  intro b _
  refine ⟨?_, ?_⟩
  · rw [show (RD τ hτ feas).wrong = fun s _ => (s.2 : ℕ) + 0 < 3 from rfl, mass_court4 (by norm_num)]
    norm_num [errAfter]
  · rw [show (RD τ hτ feas).wrong' = fun s _ => (s.2 : ℕ) + 1 < 3 from rfl, mass_court4 (by norm_num)]
    norm_num [errAfter]

theorem RD_stake {τ : ℝ} (hτ : 0 ≤ τ) (feas : Set (Fin 3)) : (RD τ hτ feas).stake (fun _ => 1) = 1 := by
  simp [Courts.Reform.stake, RD]

theorem RD_burden {τ : ℝ} (hτ : 0 ≤ τ) (feas : Set (Fin 3)) : (RD τ hτ feas).burden = τ := by
  unfold Courts.Reform.burden
  rw [show (RD τ hτ feas).payers = {1} from rfl, Finset.sum_singleton]
  show 1 * _ = τ
  rw [one_mul]
  exact total_court4 τ

theorem RD_gain {τ : ℝ} (hτ : 0 ≤ τ) (feas : Set (Fin 3)) : (RD τ hτ feas).gain = 1 / 4 := by
  rw [Courts.Reform.gain_rates _ (RD_rates hτ feas), RD_stake]
  norm_num

theorem model_public_reform {τ : ℝ} (hτ0 : 0 < τ) (hτ : τ < 1 / 4) :
    (CD τ hτ0.le Set.univ).Justified 1 ∧ ¬ (CD τ hτ0.le Set.univ).Justified 0 ∧
      ¬ (CD τ hτ0.le Set.univ).Justified 2 := by
  have e := (liftD τ hτ0.le Set.univ).justified_iff
  obtain ⟨h1, h0, h2⟩ := Courts.model_public_reform hτ0 hτ
  exact ⟨(e 1).2 h1, fun h => h0 ((e 0).1 h), fun h => h2 ((e 2).1 h)⟩

theorem progressive_needed {τ : ℝ} (hτ0 : 0 < τ) (hτ : τ < 1 / 4) :
    (CD τ hτ0.le {0, 2}).Justified 0 ∧
      ∀ T, (CD τ hτ0.le {0, 2}).value T id 0 < (CD τ hτ0.le {0, 2}).value T id 2 := by
  obtain ⟨h1, h2⟩ := Courts.progressive_needed hτ0 hτ
  exact ⟨((liftD τ hτ0.le {0, 2}).justified_iff 0).2 h1,
    fun T => ((liftD τ hτ0.le {0, 2}).lt_iff T id 0 2).2 (h2 T)⟩

theorem worth_needed {τ : ℝ} (hτ0 : 1 / 4 < τ) (hτ1 : τ ≤ 1) :
    (CD τ (by linarith) {0, 1}).Justified 0 ∧ (RD τ (by linarith) {0, 1}).Progressive :=
  ⟨((liftD τ (by linarith) {0, 1}).justified_iff 0).2 (Courts.worth_needed hτ0 hτ1).1,
    RD_progressive (by linarith) hτ1 _⟩

theorem parts_consistent :
    (CD (1 / 8) (by norm_num) Set.univ).Prefers 1 0 ∧ (CD (1 / 8) (by norm_num) Set.univ).Superior 1 0 ∧
      (CD (1 / 8) (by norm_num) Set.univ).Superior 1 0 ∧ (CD (1 / 8) (by norm_num) Set.univ).Prefers 1 0 ∧
      (CD (1 / 8) (by norm_num) Set.univ).Superior 1 0 := by
  have ep := (liftD (1 / 8) (by norm_num) Set.univ).prefers_iff 1 0
  have es := (liftD (1 / 8) (by norm_num) Set.univ).superior_iff 1 0
  obtain ⟨h1, h2, h3, h4, h5⟩ := Courts.parts_consistent
  exact ⟨ep.2 h1, es.2 h2, es.2 h3, ep.2 h4, es.2 h5⟩

noncomputable def σA (τ : ℝ) (m : ℕ) (s : Fin 3 × Fin 4) (b : Fin 3) : ℝ :=
  if b = 0 then 1 + (if (s.2 : ℕ) + m < 3 then 1 else 0) else if b = 1 then m * τ else 0

theorem σA_nonneg {τ : ℝ} (hτ : 0 ≤ τ) (m : ℕ) (s : Fin 3 × Fin 4) (b : Fin 3) : 0 ≤ σA τ m s b := by
  unfold σA
  split_ifs <;> positivity

noncomputable abbrev CA (τ : ℝ) (hτ : 0 ≤ τ) : Contract (humans 3) :=
  court 3 Courts.luck4 Courts.luck4_pos ℕ {m | m ≤ 2} (σA τ) (σA_nonneg hτ)

noncomputable def liftA (τ : ℝ) (hτ : 0 ≤ τ) : General.Lift (Courts.CA τ hτ) (CA τ hτ) :=
  courtLift (fun _ _ _ => by simp [σA, Courts.σA]) (fun _ _ _ => by simp [σA, Courts.σA]) (fun _ _ => by simp [σA])
    fun _ _ _ => rfl

theorem model_appeal_layers (n : ℕ) (hn : n ≤ 2) : (CA (3 / 16) (by norm_num)).Justified n ↔ 1 ≤ n :=
  ((liftA (3 / 16) (by norm_num)).justified_iff n).trans (Courts.model_appeal_layers n hn)

noncomputable def σB (τ : ℝ) (m : ℕ) (s : Fin 3 × Fin 3) (b : Fin 3) : ℝ :=
  if b = 0 then 1 + (if (s.2 : ℕ) + m < 2 then 1 else 0) else if b = 1 then m * τ else 0

theorem σB_nonneg {τ : ℝ} (hτ : 0 ≤ τ) (m : ℕ) (s : Fin 3 × Fin 3) (b : Fin 3) : 0 ≤ σB τ m s b := by
  unfold σB
  split_ifs <;> positivity

noncomputable abbrev CB (τ : ℝ) (hτ : 0 ≤ τ) : Contract (humans 3) :=
  court 2 Courts.luck3 Courts.luck3_pos ℕ {m | m ≤ 1} (σB τ) (σB_nonneg hτ)

theorem mass_bench {τ : ℝ} {hτ : 0 ≤ τ} {m : ℕ} (hm : m ≤ 1) (b : Fin 3) :
    mass (CB τ hτ) (fun s _ => (s.2 : ℕ) + m < 2) b = 1 - Courts.juryRec (3 / 4) m := by
  interval_cases m <;>
    simp [mass, Fintype.sum_prod_type, Fin.sum_univ_three, Courts.luck3, Courts.juryRec] <;> norm_num

noncomputable def liftB (τ : ℝ) (hτ : 0 ≤ τ) : General.Lift (Courts.CB τ hτ) (CB τ hτ) :=
  courtLift (fun _ _ _ => by simp [σB, Courts.σB]) (fun _ _ _ => by simp [σB, Courts.σB]) (fun _ _ => by simp [σB])
    fun _ _ _ => rfl

theorem model_bench (n : ℕ) (hn : n ≤ 1) : (CB (1 / 16) (by norm_num)).Justified n ↔ 1 ≤ n :=
  ((liftB (1 / 16) (by norm_num)).justified_iff n).trans (Courts.model_bench n hn)

noncomputable def luckG : Fin 3 → ℝ := ![7 / 27, 2 / 27, 2 / 3]

theorem luckG_pos (z : Fin 3) : 0 < luckG z := by fin_cases z <;> norm_num [luckG]

noncomputable abbrev CG (τ : ℝ) (hτ : 0 ≤ τ) : Contract (humans 3) :=
  court 2 luckG luckG_pos ℕ {m | m ≤ 1} (σB τ) (σB_nonneg hτ)

open Classical in

theorem CG_competence {τ : ℝ} {hτ : 0 ≤ τ} :
    1 - (CG τ hτ).pBad 0 / ∑ s ∈ (CG τ hτ).states, (CG τ hτ).prob s = 2 / 3 := by
  simp only [Contract.pBad]
  rw [Finset.sum_filter]
  simp [Fintype.sum_prod_type, Fin.sum_univ_three, luckG, Worlds.oneBad]
  norm_num

theorem mass_benchG {τ : ℝ} {hτ : 0 ≤ τ} {m : ℕ} (hm : m ≤ 1) (b : Fin 3) :
    mass (CG τ hτ) (fun s _ => (s.2 : ℕ) + m < 2) b = 1 - Majority.jury (2 / 3) m := by
  interval_cases m
  · rw [Majority.jury_zero]
    simp [mass, Fintype.sum_prod_type, Fin.sum_univ_three, luckG]
    norm_num
  · rw [Majority.jury_one]
    simp [mass, Fintype.sum_prod_type, luckG]
    norm_num

noncomputable def LG (τ : ℝ) (hτ : 0 ≤ τ) : Courts.Ladder (CG τ hτ) where
  lay m := m
  K := 1
  feasible_lay _ hm := hm
  only_lay l hl := ⟨l, hl, rfl⟩
  parties := {0}
  payers := {1}
  disjoint := disj01
  t := -1
  w _ := -1
  L _ := 1
  w_le _ _ := le_rfl
  L_nonneg _ _ := zero_le_one
  case _ := 1
  case_nonneg _ _ := zero_le_one
  E m := 1 - Majority.jury (1 - (CG τ hτ).pBad 0 / ∑ s ∈ (CG τ hτ).states, (CG τ hτ).prob s) m
  wrong m s _ := (s.2 : ℕ) + m < 2
  wrong_mass m hm b _ := by
    rw [mass_benchG hm b, CG_competence, mul_one]
  party m _ s b hb := by
    rw [Finset.mem_singleton.1 hb]
    show -σB τ m s 0 = _
    simp only [σB]
    split_ifs <;> norm_num at *
  tax _ _ := τ
  tax_nonneg _ _ := hτ
  payer m _ s j hj := by
    rw [Finset.mem_singleton.1 hj]
    show -σB τ m s 1 = -σB τ 0 s 1 - m * τ
    simp [σB]
  other m _ s b hb hj := by
    rw [eq_two hb hj]
    show -σB τ m s 2 = -σB τ 0 s 2
    simp [σB]

theorem model_bench_G3 (n : ℕ) (hn : n ≤ 1) : (CG (1 / 27) (by norm_num)).Justified n ↔ 1 ≤ n := by
  have hp : (LG (1 / 27) (by norm_num)).Progressive := by
    intro s j hj
    rw [Finset.mem_singleton.1 hj]
    show (-1 : ℝ) ≤ -σB (1 / 27) 1 s 1
    simp only [σB]
    norm_num
  have hstake : (LG (1 / 27) (by norm_num)).stake = 1 := by simp [Courts.Ladder.stake, LG]
  have hrung : (LG (1 / 27) (by norm_num)).perRung = 1 / 27 := by
    unfold Courts.Ladder.perRung
    rw [show (LG (1 / 27) (by norm_num)).payers = {1} from rfl, Finset.sum_singleton]
    show 1 * ∑ s : Fin 3 × Fin 3, luckG s.2 / 3 * (1 / 27) = 1 / 27
    simp [Fintype.sum_prod_type, Fin.sum_univ_three, luckG]
    norm_num
  obtain ⟨k, -, hk2, hk3⟩ := Courts.bench_size_of_badMinority (LG (1 / 27) (by norm_num))
    (court_badMinority _ _ _ _ _ _ _) (j := 0) trivial rfl hp (by rw [hstake]; norm_num)
    (by rw [hrung]; norm_num)
  have hk : 1 ≤ k := by
    by_contra h
    obtain rfl : k = 0 := by omega
    rw [CG_competence, hstake, hrung, Majority.jury_one, Majority.jury_zero] at hk2
    norm_num at hk2
  have hmin : min k (LG (1 / 27) (by norm_num)).K = 1 := by
    show min k 1 = 1
    omega
  have h := hk3 n hn
  rw [hmin] at h
  exact h

theorem models_badMinority {τ : ℝ} (hτ : 0 ≤ τ) (feas : Set (Fin 3)) :
    BadMinority (CD τ hτ feas) ∧ BadMinority (CA τ hτ) ∧ BadMinority (CB τ hτ) :=
  ⟨court_badMinority _ _ _ _ _ _ _, court_badMinority _ _ _ _ _ _ _, court_badMinority _ _ _ _ _ _ _⟩

end Courts3

namespace Due3

open Worlds (humans upto_humans)

section Court

variable {E : Type} [Fintype E] [Nonempty E] [DecidableEq E]

noncomputable abbrev court (q : Fin 3 → E → ℝ) (hq : ∀ k e, 0 < q k e) (h1 : ∑ e, q 1 e = ∑ e, q 0 e)
    (h2 : ∑ e, q 2 e = ∑ e, q 0 e) {a c v h : ℝ} (ha : a ≤ 0) (hc : 0 ≤ c) (hv : v ≤ 0) (hh : 0 ≤ h) :
    Contract (humans 3) :=
  DueProcess.mk (Finset E) (Fin 3 × E) Unit (fun s => q s.1 s.2) (fun s => hq s.1 s.2)
    (fun s b => Worlds.oneBad 3 s.1 b) (fun s => ⟨s.1, rfl⟩) (fun s => Worlds.oneBad_some_good (by norm_num) s.1)
    (fun b => by
      obtain ⟨⟨s, hs⟩, s', hs'⟩ := Worlds.oneBad_possible (n := 3) (by norm_num) b
      exact ⟨⟨(s, Classical.arbitrary E), hs⟩, (s', Classical.arbitrary E), hs'⟩)
    (fun b b' => by
      rw [Finset.sum_filter, Finset.sum_filter]
      simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Worlds.oneBad]
      fin_cases b <;> fin_cases b' <;> simp [h1, h2])
    (fun r s b => if b = 0 then -a + (if s.2 ∈ r then c else 0)
      else if b = 1 then -v + (if (0 : Fin 3) = s.1 ∧ s.2 ∉ r then h else 0) else 0)
    (fun r s b => by split_ifs <;> linarith) (fun _ _ _ => ())

theorem court_badMinority (q : Fin 3 → E → ℝ) (hq : ∀ k e, 0 < q k e) (h1 : ∑ e, q 1 e = ∑ e, q 0 e)
    (h2 : ∑ e, q 2 e = ∑ e, q 0 e) {a c v h : ℝ} (ha : a ≤ 0) (hc : 0 ≤ c) (hv : v ≤ 0) (hh : 0 ≤ h) :
    BadMinority (court q hq h1 h2 ha hc hv hh) :=
  BadMinority.of_unique DueProcess.mk_equalBadChance (by simp) (fun _ => trivial) fun s => ⟨s.1, rfl, fun _ h => h⟩

noncomputable def courtTrial (q : Fin 3 → E → ℝ) (hq : ∀ k e, 0 < q k e) (h1 : ∑ e, q 1 e = ∑ e, q 0 e)
    (h2 : ∑ e, q 2 e = ∑ e, q 0 e) {a c v h : ℝ} (ha : a ≤ 0) (hc : 0 < c) (hv : v ≤ 0) (hh : 0 < h) :
    DueProcess.Trial (court q hq h1 h2 ha hc.le hv hh.le) E where
  ev s := s.2
  accused := 0
  victim := 1
  accused_actor := trivial
  accused_ne_victim := by decide
  law r := r
  law_feasible _ := Set.mem_univ _
  wA := a
  pen := c
  wV := v
  harm := h
  pen_pos := hc
  harm_pos := hh
  welfare_accused r s := by
    by_cases h2 : s.2 ∈ r <;> simp [h2]
    ring
  welfare_victim r s := by
    by_cases h1 : (0 : Fin 3) = s.1
    · have h1' : s.1 = 0 := h1.symm
      by_cases h2 : s.2 ∈ r
      · simp [h1', h2, Worlds.oneBad]
      · simp [h1', h2, Worlds.oneBad]
        ring
    · by_cases h2 : s.2 ∈ r <;> simp [h1, h2, Worlds.oneBad]
  welfare_other r s b h0 h1 := by
    have hb : b = 2 := by fin_cases b <;> simp_all
    subst hb
    simp

variable (q : Fin 3 → E → ℝ) (hq : ∀ k e, 0 < q k e) (h1 : ∑ e, q 1 e = ∑ e, q 0 e)
  (h2 : ∑ e, q 2 e = ∑ e, q 0 e) {a c v h : ℝ} (ha : a ≤ 0) (hc : 0 < c) (hv : v ≤ 0) (hh : 0 < h)

theorem courtTrial_pG (e : E) : (courtTrial q hq h1 h2 ha hc hv hh).pG e = q 0 e := by
  simp [DueProcess.Trial.pG, courtTrial, Fintype.sum_prod_type, Fin.sum_univ_three, Worlds.oneBad]

theorem courtTrial_pI (e : E) : (courtTrial q hq h1 h2 ha hc hv hh).pI e = q 1 e + q 2 e := by
  simp [DueProcess.Trial.pI, courtTrial, Fintype.sum_prod_type, Fin.sum_univ_three, Worlds.oneBad]

theorem courtTrial_cost₁ (φ : ℝ → ℝ) : (courtTrial q hq h1 h2 ha hc hv hh).cost₁ φ = φ a - φ (a - c) := by
  simp [DueProcess.Trial.cost₁, courtTrial]

theorem courtTrial_cost₂ (φ : ℝ → ℝ) :
    (courtTrial q hq h1 h2 ha hc hv hh).cost₂ φ = (φ v - φ (v - h)) - (φ a - φ (a - c)) := by
  simp [DueProcess.Trial.cost₂, DueProcess.Trial.cost₁, courtTrial]

end Court

noncomputable abbrev C1 : Contract (humans 3) :=
  court (E := Unit) (fun _ _ => 1) (fun _ _ => one_pos) rfl rfl (a := 0) (c := 1) (v := 0) (h := 3 / 2)
    le_rfl zero_le_one le_rfl (by norm_num)

noncomputable abbrev T1 : DueProcess.Trial C1 Unit :=
  courtTrial (E := Unit) (fun _ _ => 1) (fun _ _ => one_pos) rfl rfl (a := 0) (c := 1) (v := 0) (h := 3 / 2)
    le_rfl one_pos le_rfl (by norm_num)

theorem T1_net (φ : ℝ → ℝ) : T1.net φ () = (φ 0 - φ (0 - 3 / 2)) - 3 * (φ 0 - φ (0 - 1)) := by
  simp only [DueProcess.Trial.net, courtTrial_pG, courtTrial_pI, courtTrial_cost₁, courtTrial_cost₂]
  ring

theorem T1_justified : C1.Justified (T1.law univ) := by
  refine ⟨T1.law_feasible _, fun l _ hsup => ?_⟩
  rcases Finset.eq_empty_or_nonempty l with h | ⟨u, hu⟩
  · subst h
    have := ((T1.superior_iff ∅ univ).1 hsup).1 _ (chooser_min (-1))
    simp only [DueProcess.Trial.gain, sum_empty, univ_unique, sum_singleton] at this
    rw [T1_net] at this
    norm_num [min_def] at this
  · have : l = univ := eq_univ_of_forall fun x => by cases x; cases u; exact hu
    subst this
    exact Contract.superior_irrefl _ hsup

theorem severe_needed : ∃ (C : Contract (humans 3)) (T : DueProcess.Trial C Unit) (r : Finset Unit),
    BadMinority C ∧ T.VictimSevere ∧ ¬ T.Severe ∧ 0 < T.cost₂ id ∧
    T.cost₂ id * ∑ e, T.pG e < T.cost₁ id * ∑ e, T.pI e ∧
    C.Justified (T.law r) ∧ r ≠ ∅ ∧ ∃ e ∈ r, T.net id e < 0 := by
  refine ⟨C1, T1, univ, court_badMinority _ _ _ _ _ _ _ _, ⟨le_rfl, by norm_num [courtTrial]⟩, fun h => ?_, ?_, ?_,
    T1_justified, univ_nonempty.ne_empty, (), mem_univ _, ?_⟩
  · have := h.finish
    norm_num [courtTrial] at this
  · rw [courtTrial_cost₂]
    norm_num
  · simp only [univ_unique, sum_singleton, courtTrial_pG, courtTrial_pI, courtTrial_cost₁, courtTrial_cost₂]
    norm_num
  · rw [T1_net]
    norm_num

noncomputable abbrev C2 : Contract (humans 3) :=
  court (E := Unit) (fun _ _ => 1) (fun _ _ => one_pos) rfl rfl (a := -3) (c := 1) (v := 0) (h := 4)
    (by norm_num) zero_le_one le_rfl (by norm_num)

noncomputable abbrev T2 : DueProcess.Trial C2 Unit :=
  courtTrial (E := Unit) (fun _ _ => 1) (fun _ _ => one_pos) rfl rfl (a := -3) (c := 1) (v := 0) (h := 4)
    (by norm_num) one_pos le_rfl (by norm_num)

theorem T2_net : T2.net id () = 1 := by
  simp only [DueProcess.Trial.net, courtTrial_pG, courtTrial_pI, courtTrial_cost₁, courtTrial_cost₂, id]
  norm_num

theorem prior_needed : ∃ (C : Contract (humans 3)) (T : DueProcess.Trial C Unit) (r : Finset Unit),
    BadMinority C ∧ T.Severe ∧ 0 < T.cost₂ id ∧ T.cost₁ id < T.cost₂ id ∧
    ¬ T.cost₂ id * ∑ e, T.pG e < T.cost₁ id * ∑ e, T.pI e ∧ C.Justified (T.law r) ∧ r ≠ ∅ := by
  have hthr : T2.thr id = univ := eq_univ_of_forall fun e => by
    cases e
    exact mem_filter.2 ⟨mem_univ _, by rw [T2_net]; norm_num⟩
  refine ⟨C2, T2, univ, court_badMinority _ _ _ _ _ _ _ _, ⟨by norm_num [courtTrial], by norm_num [courtTrial]⟩,
    ?_, ?_, ?_, ?_, univ_nonempty.ne_empty⟩
  · rw [courtTrial_cost₂]
    norm_num
  · rw [courtTrial_cost₁, courtTrial_cost₂]
    norm_num
  · simp only [univ_unique, sum_singleton, courtTrial_pG, courtTrial_pI, courtTrial_cost₁, courtTrial_cost₂, id]
    norm_num
  · rw [← hthr]
    exact T2.threshold_justified (fun l _ => ⟨l, rfl⟩) chooser_id fun e => by
      cases e
      rw [T2_net]
      norm_num

noncomputable def q3 (k : Fin 3) (e : Bool) : ℝ := if k = 0 then (if e then 9 else 1) else (if e then 1 else 9)

theorem q3_pos (k : Fin 3) (e : Bool) : 0 < q3 k e := by
  unfold q3
  split_ifs <;> norm_num

theorem q3_sym1 : ∑ e, q3 1 e = ∑ e, q3 0 e := by norm_num [q3]

theorem q3_sym2 : ∑ e, q3 2 e = ∑ e, q3 0 e := by norm_num [q3]

noncomputable abbrev C3 : Contract (humans 3) :=
  court q3 q3_pos q3_sym1 q3_sym2 (a := -3) (c := 2) (v := 0) (h := 3) (by norm_num) (by norm_num) le_rfl
    (by norm_num)

noncomputable abbrev T3 : DueProcess.Trial C3 Bool :=
  courtTrial q3 q3_pos q3_sym1 q3_sym2 (a := -3) (c := 2) (v := 0) (h := 3) (by norm_num) (by norm_num) le_rfl
    (by norm_num)

theorem T3_net_true : T3.net id true = 5 := by
  simp only [DueProcess.Trial.net, courtTrial_pG, courtTrial_pI, courtTrial_cost₁, courtTrial_cost₂, id, q3]
  norm_num

theorem T3_net_false : T3.net id false = -35 := by
  simp only [DueProcess.Trial.net, courtTrial_pG, courtTrial_pI, courtTrial_cost₁, courtTrial_cost₂, id, q3]
  norm_num

theorem T3_thr : T3.thr id = {true} := by
  ext e
  cases e <;> simp [DueProcess.Trial.thr, T3_net_true, T3_net_false]

theorem T3_tOf : T3.tOf id = 2 / 3 := by
  simp only [DueProcess.Trial.tOf, courtTrial_cost₁, courtTrial_cost₂, id]
  norm_num

theorem T3_post_true : T3.post true = 9 / 11 := by
  simp only [DueProcess.Trial.post, courtTrial_pG, courtTrial_pI, q3]
  norm_num

theorem T3_post_false : T3.post false = 1 / 19 := by
  simp only [DueProcess.Trial.post, courtTrial_pG, courtTrial_pI, q3]
  norm_num

theorem T3_severe : T3.Severe := ⟨by norm_num [courtTrial], by norm_num [courtTrial]⟩

theorem T3_justified : C3.Justified (T3.law {true}) := by
  rw [← T3_thr]
  exact T3.threshold_justified (fun l _ => ⟨l, rfl⟩) chooser_id fun e => by
    cases e
    · rw [T3_net_false]; norm_num
    · rw [T3_net_true]; norm_num

theorem trial_consistent : ∃ (C : Contract (humans 3)) (T : DueProcess.Trial C Bool) (r : Finset Bool),
    BadMinority C ∧ T.Severe ∧ 0 < T.cost₂ id ∧ T.cost₂ id * ∑ e, T.pG e < T.cost₁ id * ∑ e, T.pI e ∧
    C.Justified (T.law r) ∧ r = {true} ∧ T.tOf id = 2 / 3 ∧ T.post true = 9 / 11 ∧
    T.post false = 1 / 19 := by
  refine ⟨C3, T3, {true}, court_badMinority _ _ _ _ _ _ _ _, T3_severe, ?_, ?_, T3_justified, rfl, T3_tOf,
    T3_post_true, T3_post_false⟩
  · rw [courtTrial_cost₂]
    norm_num
  · simp only [Fintype.sum_bool, courtTrial_pG, courtTrial_pI, courtTrial_cost₁, courtTrial_cost₂, id, q3]
    norm_num

theorem T3_net_min (e : Bool) : T3.net (fun x => min x (-4)) e < 0 := by
  cases e <;>
    simp only [DueProcess.Trial.net, courtTrial_pG, courtTrial_pI, courtTrial_cost₁, courtTrial_cost₂, q3] <;>
    norm_num [min_def]

theorem T3_acquit_justified : C3.Justified (T3.law ∅) := by
  have h : T3.thr (fun x => min x (-4)) = ∅ := filter_false_of_mem fun e _ => not_lt.2 (T3_net_min e).le
  rw [← h]
  exact T3.threshold_justified (fun l _ => ⟨l, rfl⟩) (chooser_min (-4)) fun e => (T3_net_min e).ne

theorem T3_justified_iff (r : Finset Bool) : C3.Justified (T3.law r) ↔ r = ∅ ∨ r = {true} := by
  constructor
  · intro hj
    have hf : false ∉ r := fun he => by
      have := T3.floor T3_severe hj he
      rw [T3_net_false] at this
      norm_num at this
    refine subset_singleton_iff.1 fun e he => ?_
    cases e
    · exact absurd he hf
    · exact mem_singleton_self _
  · rintro (rfl | rfl)
    · exact T3_acquit_justified
    · exact T3_justified

noncomputable abbrev mk3 (L A : Type) [DecidableEq A] (σ : L → Fin 3 → Fin 3 → ℝ)
    (σ_nonneg : ∀ l s b, 0 ≤ σ l s b) (act : L → Fin 3 → Fin 3 → A) : Contract (humans 3) :=
  DueProcess.mk L (Fin 3) A (fun _ => 1) (fun _ => one_pos) (Worlds.oneBad 3) Worlds.oneBad_some_bad
    (Worlds.oneBad_some_good (by norm_num)) (Worlds.oneBad_possible (by norm_num))
    (fun b b' => Worlds.oneBad_chance_eq b b') σ σ_nonneg act

theorem mk3_badMinority {L A : Type} [DecidableEq A] {σ : L → Fin 3 → Fin 3 → ℝ} {hσ : ∀ l s b, 0 ≤ σ l s b}
    {act : L → Fin 3 → Fin 3 → A} : BadMinority (mk3 L A σ hσ act) :=
  BadMinority.of_unique DueProcess.mk_equalBadChance (by simp) (fun _ => trivial) fun s => ⟨s, rfl, fun _ h => h⟩

theorem mk3_value {L A : Type} [DecidableEq A] (σ : L → Fin 3 → Fin 3 → ℝ) (hσ : ∀ l s b, 0 ≤ σ l s b)
    (act : L → Fin 3 → Fin 3 → A) (n : ℕ) (φ : ℝ → ℝ) (l : L) :
    (mk3 L A σ hσ act).value n φ l = ∑ s : Fin 3, ∑ b : Fin 3, φ (-σ l s b) := by
  simp [Contract.value, upto_humans]

def actR0 (l : Bool × Bool) (s b : Fin 3) : Bool := decide (b = s ∧ l.1 = false)

noncomputable def sanR0 (l : Bool × Bool) (s b : Fin 3) : ℝ :=
  if l.2 = true ∧ l.1 = false ∧ b = s then 1 else 0

noncomputable def σR0 (l : Bool × Bool) (s b : Fin 3) : ℝ :=
  (if b = s + 1 ∧ l.1 = false then 4 else 0) + sanR0 l s b

theorem sanR0_nonneg (l : Bool × Bool) (s b : Fin 3) : 0 ≤ sanR0 l s b := by
  unfold sanR0
  split_ifs <;> norm_num

theorem σR0_nonneg (l : Bool × Bool) (s b : Fin 3) : 0 ≤ σR0 l s b := by
  have := sanR0_nonneg l s b
  unfold σR0
  split_ifs <;> linarith

noncomputable abbrev CR0 : Contract (humans 3) := mk3 (Bool × Bool) Bool σR0 σR0_nonneg actR0

noncomputable def SR0 : DueProcess.Sanctions CR0 where
  Ann := Bool
  ann l := l.1
  sanction := sanR0
  prescribed _ _ _ := 0
  prescribed_ann _ _ _ _ _ _ := rfl
  prosp l := (l.1, false)
  prosp_feasible _ _ := Set.mem_univ _
  ann_prosp _ := rfl
  sanction_prosp l s b := by
    rw [min_eq_right (sanR0_nonneg l s b)]
    simp [sanR0]

noncomputable def outR (_ : Fin 3) (f : Fin 3 → Bool) (b : Fin 3) : ℝ := if f (b + 2) = true then -4 else 0

theorem retro_consistent : ∃ (C : Contract (humans 3)) (S : DueProcess.Sanctions C), BadMinority C ∧
    DueProcess.Announced S ∧ DueProcess.CostOnly S ∧
    (∃ l, C.Justified l ∧ ∀ s b, S.sanction l s b ≤ S.prescribed l s b) ∧
    ∃ l, S.Retroactive l ∧ ¬ C.Justified l := by
  have hA : DueProcess.Announced SR0 := ⟨fun l l' h => by
    change l.1 = l'.1 at h
    funext s b
    change actR0 l s b = actR0 l' s b
    simp only [actR0, h]⟩
  have hC : DueProcess.CostOnly SR0 := ⟨⟨outR, fun l s b => by
    change -σR0 l s b = outR s (actR0 l s) b - sanR0 l s b
    rcases l with ⟨x, y⟩
    fin_cases s <;> fin_cases b <;> cases x <;> cases y <;> simp [σR0, sanR0, actR0, outR]⟩⟩
  refine ⟨CR0, SR0, mk3_badMinority, hA, hC, ⟨(true, false), ⟨Set.mem_univ _, fun l' _ =>
    Contract.not_superior_of_le fun s b => ?_⟩, fun s b => ?_⟩, (false, true), ⟨0, 0, ?_⟩, fun hj => ?_⟩
  · change -σR0 l' s b ≤ -σR0 (true, false) s b
    have h1 : σR0 (true, false) s b = 0 := by simp [σR0, sanR0]
    have h2 := σR0_nonneg l' s b
    linarith
  · change sanR0 (true, false) s b ≤ 0
    simp [sanR0]
  · change (0 : ℝ) < sanR0 (false, true) 0 0
    simp [sanR0]
  · have := DueProcess.nulla_poena hA hC hj 0 0
    change sanR0 (false, true) 0 0 ≤ 0 at this
    norm_num [sanR0] at this

def actR1 (l : Bool) (s b : Fin 3) : Bool := decide (b = s ∧ (l = false ∨ s = 0))

noncomputable def sanR1 (l : Bool) (s b : Fin 3) : ℝ := if l = true ∧ s = 0 ∧ b = 0 then 1 else 0

noncomputable def σR1 (l : Bool) (s b : Fin 3) : ℝ :=
  (if b = s + 1 ∧ (l = false ∨ s = 0) then 4 else 0) + sanR1 l s b

theorem sanR1_nonneg (l : Bool) (s b : Fin 3) : 0 ≤ sanR1 l s b := by
  unfold sanR1
  split_ifs <;> norm_num

theorem σR1_nonneg (l : Bool) (s b : Fin 3) : 0 ≤ σR1 l s b := by
  have := sanR1_nonneg l s b
  unfold σR1
  split_ifs <;> linarith

noncomputable abbrev CR1 : Contract (humans 3) := mk3 Bool Bool σR1 σR1_nonneg actR1

noncomputable def SR1 : DueProcess.Sanctions CR1 where
  Ann := Unit
  ann _ := ()
  sanction := sanR1
  prescribed _ _ _ := 0
  prescribed_ann _ _ _ _ _ _ := rfl
  prosp _ := false
  prosp_feasible _ _ := Set.mem_univ _
  ann_prosp _ := rfl
  sanction_prosp l s b := by
    rw [min_eq_right (sanR1_nonneg l s b)]
    simp [sanR1]

theorem announced_needed : ∃ (C : Contract (humans 3)) (S : DueProcess.Sanctions C) (l : C.Law),
    BadMinority C ∧ DueProcess.CostOnly S ∧ ¬ DueProcess.Announced S ∧ C.Justified l ∧ S.Retroactive l := by
  refine ⟨CR1, SR1, true, mk3_badMinority, ⟨⟨outR, fun l s b => ?_⟩⟩, fun h => ?_,
    ⟨Set.mem_univ _, fun l' _ => ?_⟩, 0, 0, ?_⟩
  · change -σR1 l s b = outR s (actR1 l s) b - sanR1 l s b
    fin_cases s <;> fin_cases b <;> cases l <;> simp [σR1, sanR1, actR1, outR]
  · have := congrFun (congrFun (h.conduct true false rfl) 1) 1
    change actR1 true 1 1 = actR1 false 1 1 at this
    exact absurd this (by decide)
  · cases l'
    · refine Contract.not_superior_of_lt chooser_id (Filter.Eventually.of_forall fun n => ?_)
      rw [mk3_value, mk3_value]
      norm_num [Fin.sum_univ_three, σR1, sanR1]
    · exact Contract.superior_irrefl _
  · change (0 : ℝ) < sanR1 true 0 0
    simp [sanR1]

def actR2 (_ : Bool) (s b : Fin 3) : Bool := decide (b = s)

noncomputable def sanR2 (l : Bool) (s b : Fin 3) : ℝ := if l = true ∧ b = s then 1 else 0

noncomputable def σR2 (l : Bool) (s b : Fin 3) : ℝ :=
  (if b = s + 1 then (if l = true then 4 else 8) else 0) + sanR2 l s b

theorem sanR2_nonneg (l : Bool) (s b : Fin 3) : 0 ≤ sanR2 l s b := by
  unfold sanR2
  split_ifs <;> norm_num

theorem σR2_nonneg (l : Bool) (s b : Fin 3) : 0 ≤ σR2 l s b := by
  have := sanR2_nonneg l s b
  unfold σR2
  split_ifs <;> linarith

noncomputable abbrev CR2 : Contract (humans 3) := mk3 Bool Bool σR2 σR2_nonneg actR2

noncomputable def SR2 : DueProcess.Sanctions CR2 where
  Ann := Unit
  ann _ := ()
  sanction := sanR2
  prescribed _ _ _ := 0
  prescribed_ann _ _ _ _ _ _ := rfl
  prosp _ := false
  prosp_feasible _ _ := Set.mem_univ _
  ann_prosp _ := rfl
  sanction_prosp l s b := by
    rw [min_eq_right (sanR2_nonneg l s b)]
    simp [sanR2]

theorem costOnly_needed : ∃ (C : Contract (humans 3)) (S : DueProcess.Sanctions C) (l : C.Law),
    BadMinority C ∧ DueProcess.Announced S ∧ ¬ DueProcess.CostOnly S ∧ C.Justified l ∧ S.Retroactive l := by
  refine ⟨CR2, SR2, true, mk3_badMinority, ⟨fun _ _ _ => rfl⟩, ?_, ⟨Set.mem_univ _, fun l' _ => ?_⟩, 0, 0, ?_⟩
  · rintro ⟨⟨out, hout⟩⟩
    have h1 := hout true 0 1
    have h2 := hout false 0 1
    change -σR2 true 0 1 = out 0 (actR2 true 0) 1 - sanR2 true 0 1 at h1
    change -σR2 false 0 1 = out 0 (actR2 true 0) 1 - sanR2 false 0 1 at h2
    simp [σR2, sanR2] at h1 h2
    linarith
  · cases l'
    · refine Contract.not_superior_of_lt chooser_id (Filter.Eventually.of_forall fun n => ?_)
      rw [mk3_value, mk3_value]
      simp [Fin.sum_univ_three, σR2, sanR2]
      norm_num
    · exact Contract.superior_irrefl _
  · change (0 : ℝ) < sanR2 true 0 0
    simp [sanR2]

@[deprecated (since := "2026-12-11")] alias sum_pG_add_sum_pI := DueProcess.Trial.sum_pG_add_sum_pI
@[deprecated (since := "2026-12-11")] alias prior_lt_half := DueProcess.Trial.prior_lt_half
@[deprecated (since := "2026-12-11")] alias prior_below_of_badMinority := DueProcess.Trial.prior_below_of_badMinority
@[deprecated (since := "2026-12-11")] alias acquits_of_badMinority := DueProcess.Trial.acquits_of_badMinority
@[deprecated (since := "2026-12-11")] alias needs_evidence_of_badMinority := DueProcess.Trial.needs_evidence_of_badMinority

end Due3

namespace Crim3

open Worlds (pers upto_pers)

open Classical in

noncomputable abbrev mk3 {kd : Fin 3 → Kind} {hna : ∀ b, kd b ≠ .animal} (L X A : Type) [Fintype X]
    [Nonempty X] (q : X → ℝ) (hq : ∀ x, 0 < q x) (w : L → Fin 3 × X → Fin 3 → ℝ)
    (act : L → Fin 3 × X → Fin 3 → A) (pay : L → Fin 3 × X → Fin 3 → A → ℝ)
    (mal : L → Fin 3 × X → Fin 3 → ℝ) (sel : Fin 3 × X → Fin 3 → Prop)
    (mal_nonneg : ∀ l s b, 0 ≤ mal l s b) (mal_good : ∀ l s b, ¬ b = s.1 → mal l s b = 0)
    (pay_act : ∀ l s b, pay l s b (act l s b) = w l s b + mal l s b)
    (self_int : ∀ l s b, sel s b → ∀ a, pay l s b a ≤ pay l s b (act l s b))
    (mostly : ∀ b, ∑ s : Fin 3 × X, q s.2 < 2 * ∑ s ∈ univ.filter (sel · b), q s.2)
    (fr : L → Fin 3 → Prop) : Contract (pers 3 kd hna) :=
  Worlds.mkPers L (Fin 3 × X) A (fun s => q s.2) (fun s => hq s.2) (fun s b => Worlds.oneBad 3 s.1 b)
    (fun s => ⟨s.1, rfl⟩) (fun s => Worlds.oneBad_some_good (by norm_num) s.1)
    (fun b => by
      obtain ⟨⟨s, hs⟩, s', hs'⟩ := Worlds.oneBad_possible (n := 3) (by norm_num) b
      exact ⟨⟨(s, Classical.arbitrary X), hs⟩, (s', Classical.arbitrary X), hs'⟩)
    (fun b b' => by
      rw [Finset.sum_filter, Finset.sum_filter]
      simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Worlds.oneBad]
      fin_cases b <;> fin_cases b' <;> simp)
    w act pay mal sel mal_nonneg mal_good pay_act self_int mostly fr

open Classical in

theorem mk3_chance_eq {X : Type} [Fintype X] (q : X → ℝ) (b b' : Fin 3) :
    ∑ s ∈ univ.filter (fun s : Fin 3 × X => Worlds.oneBad 3 s.1 b), q s.2 =
      ∑ s ∈ univ.filter (fun s : Fin 3 × X => Worlds.oneBad 3 s.1 b'), q s.2 := by
  rw [Finset.sum_filter, Finset.sum_filter]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Worlds.oneBad]
  fin_cases b <;> fin_cases b' <;> simp

noncomputable abbrev mk3T {kd : Fin 3 → Kind} {hna : ∀ b, kd b ≠ .animal} (L X : Type) [Fintype X] [Nonempty X]
    (q : X → ℝ) (hq : ∀ x, 0 < q x) (w : L → Fin 3 × X → Fin 3 → ℝ) (fr : L → Fin 3 → Prop) :
    Contract (pers 3 kd hna) :=
  mk3 L X Unit q hq w (fun _ _ _ => ()) (fun l s b _ => w l s b) (fun _ _ _ => 0) (fun _ _ => True)
    (fun _ _ _ => le_rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => (add_zero _).symm) (fun _ _ _ _ _ => le_rfl)
    (fun _ => by
      have h : 0 < ∑ s : Fin 3 × X, q s.2 := sum_pos (fun s _ => hq s.2) univ_nonempty
      simp only [filter_true]
      linarith)
    fr

open Classical in

theorem mk3_badMinority {kd : Fin 3 → Kind} {hna : ∀ b, kd b ≠ .animal} {L X A : Type} [Fintype X] [Nonempty X]
    {q : X → ℝ} {hq : ∀ x, 0 < q x} {w : L → Fin 3 × X → Fin 3 → ℝ}
    {act : L → Fin 3 × X → Fin 3 → A} {pay : L → Fin 3 × X → Fin 3 → A → ℝ}
    {mal : L → Fin 3 × X → Fin 3 → ℝ} {sel : Fin 3 × X → Fin 3 → Prop}
    {mal_nonneg : ∀ l s b, 0 ≤ mal l s b} {mal_good : ∀ l s b, ¬ b = s.1 → mal l s b = 0}
    {pay_act : ∀ l s b, pay l s b (act l s b) = w l s b + mal l s b}
    {self_int : ∀ l s b, sel s b → ∀ a, pay l s b a ≤ pay l s b (act l s b)}
    {mostly : ∀ b, ∑ s : Fin 3 × X, q s.2 < 2 * ∑ s ∈ univ.filter (sel · b), q s.2}
    {fr : L → Fin 3 → Prop} :
    BadMinority (mk3 (kd := kd) (hna := hna) L X A q hq w act pay mal sel mal_nonneg mal_good pay_act self_int
      mostly fr) :=
  BadMinority.of_unique Worlds.mkPers_equalBadChance (by simp) (fun _ => trivial) fun s => ⟨s.1, rfl, fun _ h => h⟩

open Classical in

theorem mk3_value {kd : Fin 3 → Kind} {hna : ∀ b, kd b ≠ .animal} {L X A : Type} [Fintype X] [Nonempty X]
    {q : X → ℝ} {hq : ∀ x, 0 < q x} {w : L → Fin 3 × X → Fin 3 → ℝ}
    {act : L → Fin 3 × X → Fin 3 → A} {pay : L → Fin 3 × X → Fin 3 → A → ℝ}
    {mal : L → Fin 3 × X → Fin 3 → ℝ} {sel : Fin 3 × X → Fin 3 → Prop}
    {mal_nonneg : ∀ l s b, 0 ≤ mal l s b} {mal_good : ∀ l s b, ¬ b = s.1 → mal l s b = 0}
    {pay_act : ∀ l s b, pay l s b (act l s b) = w l s b + mal l s b}
    {self_int : ∀ l s b, sel s b → ∀ a, pay l s b a ≤ pay l s b (act l s b)}
    {mostly : ∀ b, ∑ s : Fin 3 × X, q s.2 < 2 * ∑ s ∈ univ.filter (sel · b), q s.2}
    {fr : L → Fin 3 → Prop} (T : ℕ) (φ : ℝ → ℝ) (l : L) :
    (mk3 (kd := kd) (hna := hna) L X A q hq w act pay mal sel mal_nonneg mal_good pay_act self_int mostly
      fr).value T φ l = ∑ s : Fin 3 × X, q s.2 * (φ (w l s 0) + φ (w l s 1) + φ (w l s 2)) := by
  simp only [Contract.value, upto_pers, Fin.sum_univ_three]
  exact sum_congr rfl fun s _ => by ring

open Classical in

theorem mk3_valueP {kd : Fin 3 → Kind} {hna : ∀ b, kd b ≠ .animal} {L X A : Type} [Fintype X] [Nonempty X]
    {q : X → ℝ} {hq : ∀ x, 0 < q x} {w : L → Fin 3 × X → Fin 3 → ℝ}
    {act : L → Fin 3 × X → Fin 3 → A} {pay : L → Fin 3 × X → Fin 3 → A → ℝ}
    {mal : L → Fin 3 × X → Fin 3 → ℝ} {sel : Fin 3 × X → Fin 3 → Prop}
    {mal_nonneg : ∀ l s b, 0 ≤ mal l s b} {mal_good : ∀ l s b, ¬ b = s.1 → mal l s b = 0}
    {pay_act : ∀ l s b, pay l s b (act l s b) = w l s b + mal l s b}
    {self_int : ∀ l s b, sel s b → ∀ a, pay l s b a ≤ pay l s b (act l s b)}
    {mostly : ∀ b, ∑ s : Fin 3 × X, q s.2 < 2 * ∑ s ∈ univ.filter (sel · b), q s.2}
    {fr : L → Fin 3 → Prop} (T : ℕ) (φ : ℝ → ℝ) (v : Fin 3 × X → Fin 3 → ℝ) :
    Contract.valueP (mk3 (kd := kd) (hna := hna) L X A q hq w act pay mal sel mal_nonneg mal_good pay_act
      self_int mostly fr) T φ v = ∑ s : Fin 3 × X, q s.2 * (φ (v s 0) + φ (v s 1) + φ (v s 2)) := by
  simp only [Contract.valueP, upto_pers, Fin.sum_univ_three]
  exact sum_congr rfl fun s _ => by ring

namespace DM3

variable (P : Criminal.DM)

def cm (r : Finset Bool) (s : Fin 3 × Bool) : Prop := s.1 = 0 ∧ (s.2 = false ∨ ¬ P.deters r)

open Classical in

noncomputable def wel (r : Finset Bool) (s : Fin 3 × Bool) (b : Fin 3) : ℝ :=
  if b = 0 then -P.sanc r (decide (cm P r s)) else if b = 1 then (if cm P r s then -P.harm else 0) else 0

open Classical in

noncomputable def act (r : Finset Bool) (s : Fin 3 × Bool) (b : Fin 3) : Bool := decide (b = 0 ∧ cm P r s)

open Classical in

noncomputable def pay (r : Finset Bool) (s : Fin 3 × Bool) (b : Fin 3) (a : Bool) : ℝ :=
  if b = 0 then
    (if s.1 = 0 then (if a then P.gain - P.sanc r true else -P.sanc r false)
      else (if a then -P.sanc r false - 1 else -P.sanc r false))
  else wel P r s b

open Classical in

noncomputable def mal (r : Finset Bool) (s : Fin 3 × Bool) (b : Fin 3) : ℝ :=
  if b = 0 ∧ cm P r s then P.gain else 0

def sel (s : Fin 3 × Bool) (b : Fin 3) : Prop := b ≠ s.1 ∨ s.2 = true

theorem mal_nonneg (r : Finset Bool) (s : Fin 3 × Bool) (b : Fin 3) : 0 ≤ mal P r s b := by
  unfold mal; split_ifs; exacts [P.gain_pos.le, le_rfl]

theorem mal_good (r : Finset Bool) (s : Fin 3 × Bool) (b : Fin 3) (h : ¬ b = s.1) : mal P r s b = 0 := by
  unfold mal cm
  split_ifs with h'
  · exact absurd (h'.1.trans h'.2.1.symm) h
  · rfl

theorem pay_act (r : Finset Bool) (s : Fin 3 × Bool) (b : Fin 3) :
    pay P r s b (act P r s b) = wel P r s b + mal P r s b := by
  rcases s with ⟨j, x⟩
  by_cases hb : b = 0
  · subst hb
    by_cases hj : j = 0
    · subst hj
      by_cases hc : cm P r (0, x)
      · simp [pay, act, wel, mal, hc]; ring
      · simp [pay, act, wel, mal, hc]
    · have hc : ¬ cm P r (j, x) := fun h => hj h.1
      simp [pay, act, wel, mal, hc, hj]
  · simp [pay, mal, hb]

theorem self_int (r : Finset Bool) (s : Fin 3 × Bool) (b : Fin 3) (hs : sel s b) (a : Bool) :
    pay P r s b a ≤ pay P r s b (act P r s b) := by
  rcases s with ⟨j, x⟩
  by_cases hb : b = 0
  · subst hb
    by_cases hj : j = 0
    · subst hj
      have hx : x = true := hs.resolve_left (by simp)
      subst hx
      by_cases hd : P.deters r
      · have hc : ¬ cm P r (0, true) := fun h => h.2.elim (by simp) (fun h' => h' hd)
        unfold Criminal.DM.deters at hd
        cases a <;> simp [pay, act, hc]
        linarith
      · have hc : cm P r (0, true) := ⟨rfl, Or.inr hd⟩
        unfold Criminal.DM.deters at hd
        push Not at hd
        cases a <;> simp [pay, act, hc]
        linarith
    · have hc : ¬ cm P r (j, x) := fun h => hj h.1
      cases a <;> simp [pay, act, hc, hj]
  · simp [pay, hb]

open Classical in

theorem mostly (b : Fin 3) :
    ∑ s : Fin 3 × Bool, P.q s.2 < 2 * ∑ s ∈ univ.filter (sel · b), P.q s.2 := by
  have hσ := P.σ_pos
  have hρ := P.ρ_pos
  rw [sum_filter]
  fin_cases b <;> simp [sel, Criminal.DM.q, Fintype.sum_prod_type, Fin.sum_univ_three] <;> linarith

noncomputable abbrev contract (kd : Fin 3 → Kind) (hna : ∀ b, kd b ≠ .animal) : Contract (pers 3 kd hna) :=
  mk3 (Finset Bool) Bool Bool P.q P.q_pos (wel P) (act P) (pay P) (mal P) sel (mal_nonneg P) (mal_good P)
    (pay_act P) (self_int P) (mostly P) (fun _ _ => True)

variable (kd : Fin 3 → Kind) (hna : ∀ b, kd b ≠ .animal)

theorem badMinority : BadMinority (contract P kd hna) := mk3_badMinority

open Classical in

noncomputable def case : Criminal.DeterCase (contract P kd hna) (Finset Bool) where
  offender := 0
  victim := 1
  offender_actor := trivial
  offender_ne_victim := show (0 : Fin 3) ≠ 1 from by decide
  law r := r
  law_feasible _ := Set.mem_univ _
  never := ∅
  wA := 0
  wV := 0
  pen := P.pen
  harm := P.harm
  pen_pos := P.pen_pos
  harm_pos := P.harm_pos
  commits := cm P
  convicted r s := decide (cm P r s) ∈ r
  never_convicts _ := Finset.notMem_empty _
  welfare_offender r s := by
    show wel P r s 0 = _
    simp [wel, Criminal.DM.sanc]
  welfare_victim r s := by
    show wel P r s 1 = _
    unfold wel
    split_ifs <;> simp_all
  welfare_other r s b h0 h1 := by
    show wel P r s b = wel P ∅ s b
    have hb : b = 2 := by fin_cases b <;> simp_all
    subst hb
    simp [wel]

open Classical in

theorem value_id (T : ℕ) (r : Finset Bool) :
    (contract P kd hna).value T id r =
      P.σ * (if P.deters r then -P.sanc r false else -P.sanc r true - P.harm) +
        P.ρ * (-P.sanc r true - P.harm) + 2 * (P.σ + P.ρ) * (-P.sanc r false) := by
  rw [mk3_value]
  by_cases hd : P.deters r <;>
    simp [Fintype.sum_prod_type, Fin.sum_univ_three, wel, cm, Criminal.DM.q, hd] <;> ring

theorem value_lt_of_false_mem (T : ℕ) {r : Finset Bool} (hf : false ∈ r) :
    (contract P kd hna).value T id r < (contract P kd hna).value T id (r.erase false) := by
  have hnd : ¬ P.deters r := by
    unfold Criminal.DM.deters
    rw [P.sanc_of_mem hf]
    by_cases ht : true ∈ r
    · rw [P.sanc_of_mem ht]; linarith [P.gain_pos]
    · rw [P.sanc_of_not_mem ht]; linarith [P.gain_pos, P.pen_pos]
  have hf' : false ∉ r.erase false := Finset.notMem_erase false r
  have hσ := P.σ_pos
  have hρ := P.ρ_pos
  have hp := P.pen_pos
  have hh := P.harm_pos
  have ht' : P.sanc (r.erase false) true = P.sanc r true := by
    by_cases ht : true ∈ r
    · rw [P.sanc_of_mem ht, P.sanc_of_mem (Finset.mem_erase.2 ⟨by decide, ht⟩)]
    · rw [P.sanc_of_not_mem ht, P.sanc_of_not_mem (fun h => ht (Finset.mem_of_mem_erase h))]
  rw [value_id, value_id, ite_eq_right hnd, P.sanc_of_mem hf, P.sanc_of_not_mem hf', ht']
  have hst : 0 ≤ P.sanc r true := by unfold Criminal.DM.sanc; split_ifs <;> linarith
  split_ifs with hd
  · unfold Criminal.DM.deters at hd
    rw [P.sanc_of_not_mem hf', ht'] at hd
    nlinarith [mul_nonneg hσ.le hst, mul_pos hσ hh, mul_pos (add_pos hσ hρ) hp]
  · nlinarith [mul_nonneg hσ.le hst, mul_pos hσ hh, mul_pos (add_pos hσ hρ) hp]

theorem pConv_true (hgp : P.gain ≤ P.pen) : (case P kd hna).pConv {true} = P.ρ := by
  have hd : P.deters {true} := P.deters_true_iff.2 hgp
  simp [Criminal.DeterCase.pConv, case, Fintype.sum_prod_type, cm, hd, Criminal.DM.q]

theorem pPrev_true (hgp : P.gain ≤ P.pen) : (case P kd hna).pPrev {true} = P.σ := by
  have hd : P.deters {true} := P.deters_true_iff.2 hgp
  have hn := P.not_deters_empty
  simp [Criminal.DeterCase.pPrev, case, Fintype.sum_prod_type, cm, hd, hn, Criminal.DM.q]

theorem deters_case_true : (case P kd hna).Deters {true} := fun _ h =>
  ⟨h.1, Or.inr P.not_deters_empty⟩

theorem superior_true (hgp : P.gain ≤ P.pen) (hph : P.pen ≤ P.harm) (hpays : P.pen * P.ρ < P.harm * P.σ) :
    (contract P kd hna).Superior ({true} : Finset Bool) ∅ ∧
      ¬ (contract P kd hna).Justified (∅ : Finset Bool) := by
  have hs : (case P kd hna).HarmSevere := ⟨le_rfl, by show (0 : ℝ) - P.harm ≤ 0 - P.pen; linarith⟩
  have hp : (case P kd hna).Pays {true} := by
    unfold Criminal.DeterCase.Pays
    rw [pConv_true P kd hna hgp, pPrev_true P kd hna hgp]
    show 1 * P.pen * P.ρ < 1 * P.harm * P.σ
    linarith
  exact ⟨(case P kd hna).superior (deters_case_true P kd hna) hs hp,
    (case P kd hna).never_not_justified (deters_case_true P kd hna) hs hp⟩

theorem value_lt_true (hgp : P.gain ≤ P.pen) (hpays : P.pen * P.ρ < P.harm * P.σ) (T : ℕ) {r : Finset Bool}
    (hr : r ≠ {true}) : (contract P kd hna).value T id r < (contract P kd hna).value T id {true} := by
  have hd : P.deters {true} := P.deters_true_iff.2 hgp
  have hσ := P.σ_pos
  have hρ := P.ρ_pos
  have hp := P.pen_pos
  have hh := P.harm_pos
  have vt : (contract P kd hna).value T id {true} = -(P.ρ * (P.pen + P.harm)) := by
    rw [value_id, ite_eq_left hd, P.sanc_of_not_mem (by simp), P.sanc_of_mem (by simp)]
    ring
  have ve : (contract P kd hna).value T id ∅ = -((P.σ + P.ρ) * P.harm) := by
    rw [value_id, ite_eq_right P.not_deters_empty, P.sanc_of_not_mem (by simp), P.sanc_of_not_mem (by simp)]
    ring
  by_cases hf : false ∈ r
  · have h1 := value_lt_of_false_mem P kd hna T hf
    have hf' : false ∉ r.erase false := Finset.notMem_erase false r
    by_cases ht : true ∈ r
    · rw [Criminal.DM.rule_eq_true (Finset.mem_erase.2 ⟨by decide, ht⟩) hf'] at h1
      linarith
    · rw [Criminal.DM.rule_eq_empty (fun h => ht (Finset.mem_of_mem_erase h)) hf', ve] at h1
      rw [vt]
      nlinarith
  · by_cases ht : true ∈ r
    · exact absurd (Criminal.DM.rule_eq_true ht hf) hr
    · rw [Criminal.DM.rule_eq_empty ht hf, ve, vt]
      nlinarith

theorem true_justified (hgp : P.gain ≤ P.pen) (hpays : P.pen * P.ρ < P.harm * P.σ) :
    (contract P kd hna).Justified ({true} : Finset Bool) := by
  refine ⟨Set.mem_univ _, fun r _ hsup => ?_⟩
  by_cases hr : r = {true}
  · subst hr
    exact Contract.superior_irrefl _ hsup
  · exact Contract.not_superior_of_lt chooser_id
      (Filter.Eventually.of_forall fun T => value_lt_true P kd hna hgp hpays T hr) hsup

open Classical in

theorem never_justified_of_harm_lt_pen (h : P.harm < P.pen) :
    (contract P kd hna).Justified (∅ : Finset Bool) := by
  refine ⟨Set.mem_univ _, fun r _ hsup => ?_⟩
  by_cases hr : r = ∅
  · subst hr
    exact Contract.superior_irrefl _ hsup
  · refine Contract.not_superior_of_floor (t := -P.harm) (fun s b => ?_) ?_ hsup
    · show -P.harm ≤ wel P ∅ s b
      have := P.harm_pos
      unfold wel
      rw [P.sanc_of_not_mem (Finset.notMem_empty _)]
      split_ifs <;> linarith
    · by_cases ht : true ∈ r
      · refine ⟨((0 : Fin 3), false), (0 : Fin 3), ?_⟩
        show wel P r (0, false) 0 < -P.harm
        have hc : cm P r (0, false) := ⟨rfl, Or.inl rfl⟩
        have e : wel P r (0, false) 0 = -P.pen := by simp [wel, hc, P.sanc_of_mem ht]
        rw [e]
        linarith
      · have hf : false ∈ r := by
          by_contra hf
          exact hr (Criminal.DM.rule_eq_empty ht hf)
        refine ⟨((1 : Fin 3), true), (0 : Fin 3), ?_⟩
        show wel P r (1, true) 0 < -P.harm
        have hc : ¬ cm P r (1, true) := fun h => absurd h.1 (by decide)
        have e : wel P r (1, true) 0 = -P.pen := by simp [wel, hc, P.sanc_of_mem hf]
        rw [e]
        linarith

theorem never_justified_of_not_pays (h : P.harm * P.σ < P.pen * P.ρ) :
    (contract P kd hna).Justified (∅ : Finset Bool) := by
  have hσ := P.σ_pos
  have hρ := P.ρ_pos
  have hp := P.pen_pos
  have hh := P.harm_pos
  have ve : ∀ T, (contract P kd hna).value T id ∅ = -((P.σ + P.ρ) * P.harm) := fun T => by
    rw [value_id, ite_eq_right P.not_deters_empty, P.sanc_of_not_mem (by simp), P.sanc_of_not_mem (by simp)]
    ring
  have vt : ∀ T, (contract P kd hna).value T id {true} < (contract P kd hna).value T id ∅ := fun T => by
    rw [ve, value_id, P.sanc_of_not_mem (by simp), P.sanc_of_mem (by simp)]
    split_ifs <;> nlinarith
  refine ⟨Set.mem_univ _, fun r _ hsup => ?_⟩
  by_cases hr : r = ∅
  · subst hr
    exact Contract.superior_irrefl _ hsup
  · refine Contract.not_superior_of_lt chooser_id (Filter.Eventually.of_forall fun T => ?_) hsup
    by_cases hf : false ∈ r
    · have h1 := value_lt_of_false_mem P kd hna T hf
      have hf' : false ∉ r.erase false := Finset.notMem_erase false r
      by_cases ht : true ∈ r
      · rw [Criminal.DM.rule_eq_true (Finset.mem_erase.2 ⟨by decide, ht⟩) hf'] at h1
        linarith [vt T]
      · rwa [Criminal.DM.rule_eq_empty (fun h => ht (Finset.mem_of_mem_erase h)) hf'] at h1
    · by_cases ht : true ∈ r
      · rw [Criminal.DM.rule_eq_true ht hf]
        exact vt T
      · exact absurd (Criminal.DM.rule_eq_empty ht hf) hr

end DM3

theorem deterrence_consistent (kd : Fin 3 → Kind) (hna : ∀ b, kd b ≠ .animal) :
    ∃ P : Criminal.DM, BadMinority (DM3.contract P kd hna) ∧ (DM3.case P kd hna).Deters {true} ∧
      (DM3.case P kd hna).HarmSevere ∧ (DM3.case P kd hna).Pays {true} ∧
      ¬ (DM3.contract P kd hna).Justified (∅ : Finset Bool) ∧
      (DM3.contract P kd hna).Justified ({true} : Finset Bool) := by
  let P : Criminal.DM := ⟨1, 2, 1 / 2, 2, 1, one_pos, two_pos, by norm_num, two_pos, one_pos⟩
  have hgp : P.gain ≤ P.pen := by norm_num [P]
  have hpays : P.pen * P.ρ < P.harm * P.σ := by norm_num [P]
  refine ⟨P, DM3.badMinority P kd hna, DM3.deters_case_true P kd hna,
    ⟨le_rfl, by show (0 : ℝ) - 2 ≤ 0 - 1; norm_num⟩, ?_,
    (DM3.superior_true P kd hna hgp (by norm_num [P]) hpays).2, DM3.true_justified P kd hna hgp hpays⟩
  unfold Criminal.DeterCase.Pays
  rw [DM3.pConv_true P kd hna hgp, DM3.pPrev_true P kd hna hgp]
  show (1 : ℝ) * 1 * 1 < 1 * 2 * 2
  norm_num

theorem harmSevere_needed (kd : Fin 3 → Kind) (hna : ∀ b, kd b ≠ .animal) :
    ∃ P : Criminal.DM, BadMinority (DM3.contract P kd hna) ∧ (DM3.case P kd hna).Deters {true} ∧
      (DM3.case P kd hna).Pays {true} ∧ ¬ (DM3.case P kd hna).HarmSevere ∧
      (DM3.contract P kd hna).Justified (∅ : Finset Bool) := by
  let P : Criminal.DM := ⟨3, 2, 1, 2, 1, by norm_num, two_pos, one_pos, two_pos, one_pos⟩
  have hgp : P.gain ≤ P.pen := by norm_num [P]
  refine ⟨P, DM3.badMinority P kd hna, DM3.deters_case_true P kd hna, ?_, fun h => ?_,
    DM3.never_justified_of_harm_lt_pen P kd hna (by norm_num [P])⟩
  · unfold Criminal.DeterCase.Pays
    rw [DM3.pConv_true P kd hna hgp, DM3.pPrev_true P kd hna hgp]
    show (1 : ℝ) * 3 * 1 < 1 * 2 * 2
    norm_num
  · have := h.finish
    change (0 : ℝ) - 2 ≤ 0 - 3 at this
    norm_num at this

theorem pays_needed (kd : Fin 3 → Kind) (hna : ∀ b, kd b ≠ .animal) :
    ∃ P : Criminal.DM, BadMinority (DM3.contract P kd hna) ∧ (DM3.case P kd hna).Deters {true} ∧
      (DM3.case P kd hna).HarmSevere ∧ ¬ (DM3.case P kd hna).Pays {true} ∧
      (DM3.contract P kd hna).Justified (∅ : Finset Bool) := by
  let P : Criminal.DM := ⟨1, 2, 1 / 2, 1, 3, one_pos, two_pos, by norm_num, one_pos, by norm_num⟩
  have hgp : P.gain ≤ P.pen := by norm_num [P]
  refine ⟨P, DM3.badMinority P kd hna, DM3.deters_case_true P kd hna,
    ⟨le_rfl, by show (0 : ℝ) - 2 ≤ 0 - 1; norm_num⟩, fun h => ?_,
    DM3.never_justified_of_not_pays P kd hna (by norm_num [P])⟩
  unfold Criminal.DeterCase.Pays at h
  rw [DM3.pConv_true P kd hna hgp, DM3.pPrev_true P kd hna hgp] at h
  change (1 : ℝ) * 1 * 3 < 1 * 2 * 1 at h
  norm_num at h

namespace DN3

def cmN (l : Bool) (s : Fin 3 × Bool) : Prop := s.1 = 0 ∧ s.2 = !l

open Classical in

noncomputable def welN (l : Bool) (s : Fin 3 × Bool) (b : Fin 3) : ℝ := if b = 1 ∧ cmN l s then -2 else 0

noncomputable abbrev cN (kd : Fin 3 → Kind) (hna : ∀ b, kd b ≠ .animal) : Contract (pers 3 kd hna) :=
  mk3T Bool Bool (fun _ => 1) (fun _ => one_pos) welN (fun _ _ => True)

open Classical in

noncomputable def caseN (kd : Fin 3 → Kind) (hna : ∀ b, kd b ≠ .animal) : Criminal.DeterCase (cN kd hna) Bool where
  offender := 0
  victim := 1
  offender_actor := trivial
  offender_ne_victim := show (0 : Fin 3) ≠ 1 from by decide
  law l := l
  law_feasible _ := Set.mem_univ _
  never := false
  wA := 0
  wV := 0
  pen := 1
  harm := 2
  pen_pos := one_pos
  harm_pos := two_pos
  commits := cmN
  convicted _ _ := False
  never_convicts _ h := h
  welfare_offender l s := by
    show welN l s 0 = _
    simp [welN]
  welfare_victim l s := by
    show welN l s 1 = _
    unfold welN
    by_cases h : cmN l s <;> simp [h]
  welfare_other l s b h0 h1 := by
    show welN l s b = welN false s b
    simp [welN, h1]

theorem deters_needed (kd : Fin 3 → Kind) (hna : ∀ b, kd b ≠ .animal) :
    BadMinority (cN kd hna) ∧ ¬ (caseN kd hna).Deters true ∧ (caseN kd hna).HarmSevere ∧
      (caseN kd hna).Pays true ∧ (cN kd hna).Justified false := by
  have hv : ∀ T φ (l : Bool), (cN kd hna).value T φ l = φ (-2) + 17 * φ 0 := by
    intro T φ l
    unfold cN mk3T
    rw [mk3_value]
    cases l <;> simp [welN, cmN, Fintype.sum_prod_type, Fin.sum_univ_three] <;> ring
  refine ⟨BadMinority.of_unique (fun b b' _ _ => mk3_chance_eq (fun _ : Bool => (1 : ℝ)) b b') (by simp) (fun _ => trivial) fun s => ⟨s.1, rfl, fun _ h => h⟩, fun h => ?_,
    ⟨le_rfl, by show (0 : ℝ) - 2 ≤ 0 - 1; norm_num⟩, ?_, ⟨Set.mem_univ _, fun l _ hsup => ?_⟩⟩
  · have := h ((0 : Fin 3), false) ⟨rfl, rfl⟩
    simp [caseN, cmN] at this
  · unfold Criminal.DeterCase.Pays Criminal.DeterCase.pConv Criminal.DeterCase.pPrev
    show (1 : ℝ) * 1 * _ < 1 * 2 * _
    norm_num [caseN, cmN, Fintype.sum_prod_type, Fin.sum_univ_three]
    exact ⟨((0 : Fin 3), true), by simp⟩
  · obtain ⟨-, φ, -, hlt⟩ := hsup
    obtain ⟨T, hT⟩ := hlt.exists
    rw [hv, hv] at hT
    exact lt_irrefl _ hT

end DN3

namespace HP3

open Criminal (SelfRegarding OfUse criminalizing_not_justified criminalizing_not_exAnteFreedom
  criminalizing_not_weighed)

noncomputable abbrev hpC (kd : Fin 3 → Kind) (hna : ∀ b, kd b ≠ .animal) (w : Fin 3 × Unit → Fin 3 → ℝ) :
    Contract (pers 3 kd hna) :=
  mk3T Bool Unit (fun _ => 1) (fun _ => one_pos) (fun l s b => if l then w s b else 0)
    (fun l b => l = true ∨ b ≠ 0)

def liftB (_ : Bool) (_ : Fin 3) (_ : Unit) : Bool := true

def capAll (_ : Fin 3 × Unit) (_ : Fin 3) : Prop := True

variable (kd : Fin 3 → Kind) (hna : ∀ b, kd b ≠ .animal)

theorem welfare_hpC (w : Fin 3 × Unit → Fin 3 → ℝ) (l : Bool) (s : Fin 3 × Unit) (b : Fin 3) :
    (hpC kd hna w).welfare l s b = if l then w s b else 0 := rfl

theorem liftB_eq (l : Bool) (b : Fin 3) (x : Unit) : liftB l b x = true := rfl

theorem not_free (w : Fin 3 × Unit → Fin 3 → ℝ) : ¬ (hpC kd hna w).free false (0 : Fin 3) () := by
  simp

theorem value_id (w : Fin 3 × Unit → Fin 3 → ℝ) (T : ℕ) (l : Bool) :
    (hpC kd hna w).value T id l = if l then ∑ s : Fin 3 × Unit, (w s 0 + w s 1 + w s 2) else 0 := by
  unfold hpC mk3T
  rw [mk3_value]
  cases l <;> simp

theorem valueP_id (w : Fin 3 × Unit → Fin 3 → ℝ) (T : ℕ) (v : Fin 3 × Unit → Fin 3 → ℝ) :
    Contract.valueP (hpC kd hna w) T id v = ∑ s : Fin 3 × Unit, (v s 0 + v s 1 + v s 2) := by
  unfold hpC mk3T
  rw [mk3_valueP]
  simp

theorem badMinority (w : Fin 3 × Unit → Fin 3 → ℝ) : BadMinority (hpC kd hna w) :=
  BadMinority.of_unique (fun b b' _ _ => mk3_chance_eq (fun _ : Unit => (1 : ℝ)) b b') (by simp) (fun _ => trivial) fun s => ⟨s.1, rfl, fun _ h => h⟩

theorem consistent :
    SelfRegarding (hpC kd hna fun _ b => if b = 0 then 1 else 0) liftB false 0 () ∧
    OfUse (hpC kd hna fun _ b => if b = 0 then 1 else 0) liftB false 0 () ∧
    (∀ s, (hpC kd hna fun _ b => if b = 0 then 1 else 0).welfare false s 0 ≤
      (hpC kd hna fun _ b => if b = 0 then 1 else 0).welfare (liftB false 0 ()) s 0) ∧
    ¬ (hpC kd hna fun _ b => if b = 0 then 1 else 0).Justified false ∧
    ¬ (hpC kd hna fun _ b => if b = 0 then 1 else 0).ExAnteFreedom capAll liftB false ∧
    ¬ (hpC kd hna fun _ b => if b = 0 then 1 else 0).WeighedFreedom capAll liftB false ∧
    (hpC kd hna fun _ b => if b = 0 then 1 else 0).Justified true := by
  have hsr : SelfRegarding (hpC kd hna fun _ b => if b = 0 then 1 else 0) liftB false 0 () := by
    intro s c hc
    rw [welfare_hpC, welfare_hpC, liftB_eq]
    simp [hc]
  have hu : OfUse (hpC kd hna fun _ b => if b = 0 then 1 else 0) liftB false 0 () :=
    ⟨((0 : Fin 3), ()), by rw [welfare_hpC, welfare_hpC, liftB_eq]; simp⟩
  have hsov : ∀ s, (hpC kd hna fun _ b => if b = 0 then 1 else 0).welfare false s 0 ≤
      (hpC kd hna fun _ b => if b = 0 then 1 else 0).welfare (liftB false 0 ()) s 0 := fun s => by
    rw [welfare_hpC, welfare_hpC, liftB_eq]
    simp
  have hb : ∀ s, capAll s (0 : Fin 3) := fun _ => trivial
  refine ⟨hsr, hu, hsov, (criminalizing_not_justified hsov (Set.mem_univ _) hsr hu).2,
    criminalizing_not_exAnteFreedom hb (not_free kd hna _) (Set.mem_univ _) hsr hu,
    criminalizing_not_weighed hb (not_free kd hna _) (Set.mem_univ _) hsr hu, Set.mem_univ _, fun l _ => ?_⟩
  refine Contract.not_superior_of_le fun s c => ?_
  rw [welfare_hpC, welfare_hpC]
  cases l <;> by_cases hc : c = 0 <;> simp [hc]

theorem sovereignty_needed :
    SelfRegarding (hpC kd hna fun s b => if b = 0 then (if s.1 = 0 then 1 else -3) else 0) liftB false 0 () ∧
    OfUse (hpC kd hna fun s b => if b = 0 then (if s.1 = 0 then 1 else -3) else 0) liftB false 0 () ∧
    (hpC kd hna fun s b => if b = 0 then (if s.1 = 0 then 1 else -3) else 0).Justified false ∧
    ¬ (hpC kd hna fun s b => if b = 0 then (if s.1 = 0 then 1 else -3) else 0).ExAnteFreedom capAll liftB
      false := by
  have hsr : SelfRegarding (hpC kd hna fun s b => if b = 0 then (if s.1 = 0 then 1 else -3) else 0)
      liftB false 0 () := by
    intro s c hc
    rw [welfare_hpC, welfare_hpC, liftB_eq]
    simp [hc]
  have hu : OfUse (hpC kd hna fun s b => if b = 0 then (if s.1 = 0 then 1 else -3) else 0) liftB false 0 () :=
    ⟨((0 : Fin 3), ()), by rw [welfare_hpC, welfare_hpC, liftB_eq]; simp⟩
  refine ⟨hsr, hu, ⟨Set.mem_univ _, fun l _ hsup => ?_⟩,
    criminalizing_not_exAnteFreedom (fun _ => trivial) (not_free kd hna _) (Set.mem_univ _) hsr hu⟩
  cases l
  · exact Contract.superior_irrefl _ hsup
  · refine Contract.not_superior_of_lt chooser_id (Filter.Eventually.of_forall fun T => ?_) hsup
    rw [value_id, value_id]
    norm_num [Fintype.sum_prod_type, Fin.sum_univ_three]

theorem sr_judged (T : ℕ) : Contract.valueP (hpC kd hna fun _ b => if b = 0 then 1 else if b = 1 then -3 else 0) T id
    (Contract.judged (hpC kd hna fun _ b => if b = 0 then 1 else if b = 1 then -3 else 0) capAll false
      (liftB false 0 ()) 0) = -6 := by
  have hj : ∀ s c, Contract.judged (hpC kd hna fun _ b => if b = 0 then 1 else if b = 1 then -3 else 0) capAll
      false (liftB false 0 ()) 0 s c = if c = 0 then 1 else if c = 1 then -3 else 0 := by
    intro s c
    unfold Contract.judged
    rw [welfare_hpC, welfare_hpC, liftB_eq]
    by_cases hc : c = 0 <;> simp [hc, capAll]
  rw [valueP_id]
  simp only [hj]
  norm_num [Fintype.sum_prod_type, Fin.sum_univ_three]

theorem sr_false (T : ℕ) :
    (hpC kd hna fun _ b => if b = 0 then 1 else if b = 1 then -3 else 0).value T id false = 0 := by
  rw [value_id]; simp

theorem selfRegarding_needed :
    OfUse (hpC kd hna fun _ b => if b = 0 then 1 else if b = 1 then -3 else 0) liftB false 0 () ∧
    ¬ SelfRegarding (hpC kd hna fun _ b => if b = 0 then 1 else if b = 1 then -3 else 0) liftB false 0 () ∧
    (hpC kd hna fun _ b => if b = 0 then 1 else if b = 1 then -3 else 0).Justified false ∧
    (hpC kd hna fun _ b => if b = 0 then 1 else if b = 1 then -3 else 0).ExAnteFreedom capAll liftB false ∧
    (hpC kd hna fun _ b => if b = 0 then 1 else if b = 1 then -3 else 0).WeighedFreedom capAll liftB false := by
  have hv := sr_judged kd hna
  have hv0 := sr_false kd hna
  have hfree : ∀ b x, ¬ (hpC kd hna fun _ b => if b = 0 then 1 else if b = 1 then -3 else 0).free false b x →
      b = 0 := by
    intro b x h
    by_contra hb
    exact h (Or.inr hb)
  refine ⟨⟨((0 : Fin 3), ()), ?_⟩, fun h => ?_, ⟨Set.mem_univ _, fun l _ hsup => ?_⟩, fun b x hx _ hsup => ?_,
    fun b x hx _ => ?_⟩
  · rw [welfare_hpC, welfare_hpC, liftB_eq]
    simp
  · have := h ((0 : Fin 3), ()) 1 (show (1 : Fin 3) ≠ 0 by decide)
    rw [welfare_hpC, welfare_hpC, liftB_eq] at this
    norm_num at this
  · cases l
    · exact Contract.superior_irrefl _ hsup
    · refine Contract.not_superior_of_lt chooser_id (Filter.Eventually.of_forall fun T => ?_) hsup
      rw [value_id, value_id]
      norm_num [Fintype.sum_prod_type, Fin.sum_univ_three]
  · obtain rfl := hfree b x hx
    obtain ⟨T, h1⟩ := (Contract.PrefersP.apply hsup.1 id chooser_id).exists
    have e : Contract.valueP (hpC kd hna fun _ b => if b = 0 then 1 else if b = 1 then -3 else 0) T id
        ((hpC kd hna fun _ b => if b = 0 then 1 else if b = 1 then -3 else 0).welfare false) =
        (hpC kd hna fun _ b => if b = 0 then 1 else if b = 1 then -3 else 0).value T id false := rfl
    rw [e, hv0, hv] at h1
    norm_num at h1
  · obtain rfl := hfree b x hx
    exact Filter.Eventually.of_forall fun T => by rw [hv, hv0]; norm_num

theorem selfRegarding_needed_strict :
    (hpC kd hna fun _ b => if b = 0 then 1 else if b = 1 then -3 else 0).WeighedFreedomStrict capAll liftB
      false := by
  have hv := sr_judged kd hna
  have hv0 := sr_false kd hna
  intro b x hx _
  have hb : b = 0 := by
    by_contra hb
    exact hx (Or.inr hb)
  subst hb
  exact Filter.Eventually.of_forall fun T => by rw [hv, hv0]; norm_num

end HP3

namespace Becker3

variable (P : Criminal.Becker)

def commits (L : P.San) (s : Fin 3 × Bool) : Prop := s.2 = false ∨ ¬ P.deters L

open Classical in

noncomputable def wel (L : P.San) (s : Fin 3 × Bool) (b : Fin 3) : ℝ :=
  if commits P L s then
    (if b = s.1 then -L.1.1 - L.1.2
      else if b = s.1 + 1 then -P.harm + L.1.1 - (if L.1.2 < P.pbar then P.rep else 0) else 0)
  else 0

open Classical in

noncomputable def act (L : P.San) (s : Fin 3 × Bool) (b : Fin 3) : Bool := decide (b = s.1 ∧ commits P L s)

open Classical in

noncomputable def pay (L : P.San) (s : Fin 3 × Bool) (b : Fin 3) (a : Bool) : ℝ :=
  if b = s.1 then (if a then P.gain - L.1.1 - L.1.2 else 0) else wel P L s b

open Classical in

noncomputable def mal (L : P.San) (s : Fin 3 × Bool) (b : Fin 3) : ℝ :=
  if b = s.1 ∧ commits P L s then P.gain else 0

def sel (s : Fin 3 × Bool) (b : Fin 3) : Prop := b ≠ s.1 ∨ s.2 = true

theorem mal_nonneg (L : P.San) (s : Fin 3 × Bool) (b : Fin 3) : 0 ≤ mal P L s b := by
  unfold mal; split_ifs; exacts [P.gain_nonneg, le_rfl]

theorem mal_good (L : P.San) (s : Fin 3 × Bool) (b : Fin 3) (h : ¬ b = s.1) : mal P L s b = 0 := by
  unfold mal
  split_ifs with h'
  · exact absurd h'.1 h
  · rfl

theorem pay_act (L : P.San) (s : Fin 3 × Bool) (b : Fin 3) :
    pay P L s b (act P L s b) = wel P L s b + mal P L s b := by
  by_cases hb : b = s.1
  · by_cases hc : commits P L s
    · simp [pay, act, wel, mal, hb, hc]; ring
    · simp [pay, act, wel, mal, hb, hc]
  · simp [pay, mal, hb]

theorem self_int (L : P.San) (s : Fin 3 × Bool) (b : Fin 3) (hs : sel s b) (a : Bool) :
    pay P L s b a ≤ pay P L s b (act P L s b) := by
  by_cases hb : b = s.1
  · have hx : s.2 = true := hs.resolve_left (fun h => h hb)
    by_cases hd : P.deters L
    · have hc : ¬ commits P L s := fun h => h.elim (by simp [hx]) (fun h' => h' hd)
      unfold Criminal.Becker.deters at hd
      cases a <;> simp [pay, act, hb, hc]
      linarith
    · have hc : commits P L s := Or.inr hd
      unfold Criminal.Becker.deters at hd
      push Not at hd
      cases a <;> simp [pay, act, hb, hc]
      linarith
  · simp [pay, hb]

open Classical in

theorem mostly (b : Fin 3) :
    ∑ s : Fin 3 × Bool, P.q s.2 < 2 * ∑ s ∈ univ.filter (sel · b), P.q s.2 := by
  have hσ := P.σ_pos
  have hρ := P.ρ_pos
  rw [sum_filter]
  fin_cases b <;> simp [sel, Criminal.Becker.q, Fintype.sum_prod_type, Fin.sum_univ_three] <;> linarith

noncomputable abbrev contract (kd : Fin 3 → Kind) (hna : ∀ b, kd b ≠ .animal) : Contract (pers 3 kd hna) :=
  mk3 P.San Bool Bool P.q P.q_pos (wel P) (act P) (pay P) (mal P) sel (mal_nonneg P) (mal_good P) (pay_act P)
    (self_int P) (mostly P) (fun _ _ => True)

variable (kd : Fin 3 → Kind) (hna : ∀ b, kd b ≠ .animal)

theorem badMinority : BadMinority (contract P kd hna) := mk3_badMinority

theorem wel_rotate (φ : ℝ → ℝ) (L : P.San) (j : Fin 3) (x : Bool) :
    φ (wel P L (j, x) 0) + φ (wel P L (j, x) 1) + φ (wel P L (j, x) 2) =
      φ (wel P L (0, x) 0) + φ (wel P L (0, x) 1) + φ 0 := by
  by_cases hc : commits P L (0, x)
  · have hcj : ∀ k, commits P L (k, x) := fun _ => hc
    fin_cases j <;> simp [wel, hcj] <;> ring
  · have hcj : ∀ k, ¬ commits P L (k, x) := fun _ => hc
    simp [wel, hcj]

theorem value_eq (T : ℕ) (φ : ℝ → ℝ) (L : P.San) :
    (contract P kd hna).value T φ L = 3 * (P.σ * (φ (wel P L (0, true) 0) + φ (wel P L (0, true) 1) + φ 0) +
      P.ρ * (φ (wel P L (0, false) 0) + φ (wel P L (0, false) 1) + φ 0)) := by
  rw [mk3_value]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool]
  rw [wel_rotate P φ L 0 true, wel_rotate P φ L 0 false, wel_rotate P φ L 1 true, wel_rotate P φ L 1 false,
    wel_rotate P φ L 2 true, wel_rotate P φ L 2 false]
  unfold Criminal.Becker.q
  simp only [↓reduceIte, Bool.false_eq_true]
  ring

abbrev kd2 : Fin 2 → Kind := ![.ai, .human]

theorem wel_zero (L : P.San) (x : Bool) :
    wel P L (0, x) 0 = P.wel L (0, x) 0 ∧ wel P L (0, x) 1 = P.wel L (0, x) 1 := by
  have e : P.commits L (0, x) ↔ commits P L (0, x) := Iff.rfl
  by_cases hc : commits P L (0, x) <;> constructor <;> simp [wel, Criminal.Becker.wel, hc, e]

noncomputable def lift : General.Lift (P.contract kd2 Criminal.Becker.ai_human_not_animal) (contract P kd hna) :=
  General.Lift.ofAffine id Function.surjective_id (fun _ => ⟨fun _ => Set.mem_univ _, fun _ => Set.mem_univ _⟩)
    (3 / 2) (by norm_num) (fun _ φ => 3 * (P.σ + P.ρ) * φ 0) fun T φ L => by
      show (contract P kd hna).value T φ L =
        3 / 2 * (P.contract kd2 Criminal.Becker.ai_human_not_animal).value T φ L + 3 * (P.σ + P.ρ) * φ 0
      rw [value_eq, Criminal.Becker.value_eq, (wel_zero P L true).1, (wel_zero P L true).2,
        (wel_zero P L false).1, (wel_zero P L false).2]
      ring

theorem justified_iff (L : P.San) :
    (contract P kd hna).Justified L ↔ (P.contract kd2 Criminal.Becker.ai_human_not_animal).Justified L :=
  (lift P kd hna).justified_iff L

open Classical in

theorem value_id (T : ℕ) (L : P.San) :
    (contract P kd hna).value T id L =
      3 * (P.σ * (if P.deters L then 0 else -P.harm - L.1.2 - if L.1.2 < P.pbar then P.rep else 0) +
        P.ρ * (-P.harm - L.1.2 - if L.1.2 < P.pbar then P.rep else 0)) := by
  have h : (contract P kd hna).value T id L =
      3 / 2 * (P.contract kd2 Criminal.Becker.ai_human_not_animal).value T id L + 3 * (P.σ + P.ρ) * id 0 :=
    (lift P kd hna).value T id L
  rw [h, Criminal.Becker.value_id]
  simp only [id]
  ring

theorem not_justified_of_fine_room (hrep : P.rep = 0) {L : P.San} (hp : 0 < L.1.2) (hf : L.1.1 < P.wealth) :
    ¬ (contract P kd hna).Justified L := fun hj =>
  P.not_justified_of_fine_room kd2 _ hrep hp hf ((justified_iff P kd hna _).1 hj)

theorem not_justified_of_excess (hrep : P.rep = 0) {L : P.San} (hp : 0 < L.1.2)
    (hx : P.gain < L.1.1 + L.1.2) : ¬ (contract P kd hna).Justified L := fun hj =>
  P.not_justified_of_excess kd2 _ hrep hp hx ((justified_iff P kd hna _).1 hj)

theorem not_justified_of_useless (hrep : P.rep = 0) {L : P.San} (hp : 0 < L.1.2) (hn : ¬ P.deters L) :
    ¬ (contract P kd hna).Justified L := fun hj =>
  P.not_justified_of_useless kd2 _ hrep hp hn ((justified_iff P kd hna _).1 hj)

theorem prison_only_judgmentProof (hrep : P.rep = 0) {L : P.San} (hj : (contract P kd hna).Justified L)
    (hp : 0 < L.1.2) : L.1.1 = P.wealth ∧ L.1.1 + L.1.2 = P.gain ∧ P.wealth < P.gain :=
  P.prison_only_judgmentProof kd2 _ hrep ((justified_iff P kd hna _).1 hj) hp

theorem no_prison_of_solvent (hrep : P.rep = 0) (hw : P.gain ≤ P.wealth) {L : P.San}
    (hj : (contract P kd hna).Justified L) : L.1.2 = 0 :=
  P.no_prison_of_solvent kd2 _ hrep hw ((justified_iff P kd hna _).1 hj)

theorem veil_chooses (hrep : P.rep = 0) (hw : P.wealth ≤ P.gain) (hD : P.DeterrencePays) :
    (contract P kd hna).Justified (P.least hw) ∧
      (∀ L : P.San, (contract P kd hna).Justified L → P.deters L → L = P.least hw) ∧
      ∀ L : P.San, L ≠ P.least hw → ∀ T, (contract P kd hna).value T id L <
        (contract P kd hna).value T id (P.least hw) := by
  obtain ⟨h1, h2, h3⟩ := P.veil_chooses kd2 Criminal.Becker.ai_human_not_animal hrep hw hD
  exact ⟨(justified_iff P kd hna _).2 h1, fun L hj hd => h2 L ((justified_iff P kd hna _).1 hj) hd,
    fun L hL T => ((lift P kd hna).lt_iff T id L (P.least hw)).2 (h3 L hL T)⟩

theorem prefers_larger_fine (hrep : P.rep = 0) {L L' : P.San} (hp : L.1.2 = 0) (hp' : L'.1.2 = 0)
    (hd : P.deters L) (hle : L.1.1 ≤ L'.1.1) (hh : 2 * L'.1.1 ≤ P.harm) : (contract P kd hna).Prefers L' L :=
  ((lift P kd hna).prefers_iff L' L).2 (P.prefers_larger_fine kd2 _ hrep hp hp' hd hle hh)

theorem least_fine_not_justified (hrep : P.rep = 0) (hgw : P.gain < P.wealth) (hgh : 2 * P.gain < P.harm) :
    ¬ (contract P kd hna).Justified ⟨(P.gain, 0), P.gain_nonneg, hgw.le, le_rfl⟩ := fun hj =>
  P.least_fine_not_justified kd2 _ hrep hgw hgh ((justified_iff P kd hna _).1 hj)

end Becker3

theorem incapacitation_needed (kd : Fin 3 → Kind) (hna : ∀ b, kd b ≠ .animal) :
    ∃ P : Criminal.Becker, BadMinority (Becker3.contract P kd hna) ∧ P.gain ≤ P.wealth ∧
      ∃ L : P.San, (Becker3.contract P kd hna).Justified L ∧ 0 < L.1.2 := by
  obtain ⟨P, hw, L, hj, hp⟩ := Criminal.Becker.incapacitation_needed Becker3.kd2 Criminal.Becker.ai_human_not_animal
  exact ⟨P, Becker3.badMinority P kd hna, hw, L, (Becker3.justified_iff P kd hna L).2 hj, hp⟩

theorem sanctions_consistent (kd : Fin 3 → Kind) (hna : ∀ b, kd b ≠ .animal) :
    (∃ P : Criminal.Becker, BadMinority (Becker3.contract P kd hna) ∧ P.rep = 0 ∧ P.wealth < P.gain ∧
      P.DeterrencePays ∧ ∃ L : P.San, (Becker3.contract P kd hna).Justified L ∧ L.1 = (1, 1)) ∧
    (∃ P : Criminal.Becker, BadMinority (Becker3.contract P kd hna) ∧ P.rep = 0 ∧ P.gain ≤ P.wealth ∧
      P.DeterrencePays ∧ ∃ L : P.San, (Becker3.contract P kd hna).Justified L ∧ L.1 = (1, 0)) := by
  obtain ⟨⟨P, h1, h2, h3, L, hj, hL⟩, ⟨P', h1', h2', h3', L', hj', hL'⟩⟩ :=
    Criminal.Becker.sanctions_consistent Becker3.kd2 Criminal.Becker.ai_human_not_animal
  exact ⟨⟨P, Becker3.badMinority P kd hna, h1, h2, h3, L, (Becker3.justified_iff P kd hna L).2 hj, hL⟩,
    ⟨P', Becker3.badMinority P' kd hna, h1', h2', h3', L', (Becker3.justified_iff P' kd hna L').2 hj', hL'⟩⟩

theorem value_kind_free (P : Criminal.Becker) (kd kd' : Fin 3 → Kind) (hna : ∀ b, kd b ≠ .animal)
    (hna' : ∀ b, kd' b ≠ .animal) (T : ℕ) (φ : ℝ → ℝ) (L : P.San) :
    (Becker3.contract P kd hna).value T φ L = (Becker3.contract P kd' hna').value T φ L := by
  rw [mk3_value, mk3_value]

theorem justified_kind_free (P : Criminal.Becker) (kd kd' : Fin 3 → Kind) (hna : ∀ b, kd b ≠ .animal)
    (hna' : ∀ b, kd' b ≠ .animal) (L : P.San) :
    (Becker3.contract P kd hna).Justified L ↔ (Becker3.contract P kd' hna').Justified L :=
  (General.Lift.ofValueEq (C := Becker3.contract P kd' hna') (C' := Becker3.contract P kd hna) (fun L => L)
    (fun L => ⟨L, rfl⟩) (fun _ => ⟨fun _ => Set.mem_univ _, fun _ => Set.mem_univ _⟩)
    fun T φ L => value_kind_free P kd kd' hna hna' T φ L).justified_iff L

theorem ai_human_human_not_animal : ∀ b, (![.ai, .human, .human] : Fin 3 → Kind) b ≠ .animal := by
  intro b; fin_cases b <;> simp

theorem ai_least (P : Criminal.Becker) (hrep : P.rep = 0) (hw : P.wealth ≤ P.gain) (hD : P.DeterrencePays) :
    (Becker3.contract P ![.ai, .human, .human] ai_human_human_not_animal).Justified (P.least hw) ∧
      (∀ L : P.San, (Becker3.contract P ![.ai, .human, .human] ai_human_human_not_animal).Justified L →
        P.deters L → L = P.least hw) ∧
      (P.gain ≤ P.wealth → ∀ L : P.San,
        (Becker3.contract P ![.ai, .human, .human] ai_human_human_not_animal).Justified L → L.1.2 = 0) :=
  ⟨(Becker3.veil_chooses P _ _ hrep hw hD).1, (Becker3.veil_chooses P _ _ hrep hw hD).2.1,
    fun hs _ hj => Becker3.no_prison_of_solvent P _ _ hrep hs hj⟩

end Crim3

theorem models_badMinority (kd : Fin 3 → Kind) (hna : ∀ b, kd b ≠ .animal) (Pd : Criminal.DM)
    (Pb : Criminal.Becker) (w : Fin 3 × Unit → Fin 3 → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (feas : Set (Fin 3)) :
    (BadMinority (Crim3.DM3.contract Pd kd hna) ∧ BadMinority (Crim3.DN3.cN kd hna) ∧
      BadMinority (Crim3.HP3.hpC kd hna w) ∧ BadMinority (Crim3.Becker3.contract Pb kd hna)) ∧
    (BadMinority Due3.C1 ∧ BadMinority Due3.C2 ∧ BadMinority Due3.C3 ∧ BadMinority Due3.CR0 ∧
      BadMinority Due3.CR1 ∧ BadMinority Due3.CR2) ∧
    (BadMinority (Courts3.CD τ hτ feas) ∧ BadMinority (Courts3.CA τ hτ) ∧ BadMinority (Courts3.CB τ hτ) ∧
      BadMinority (Courts3.CG τ hτ)) ∧
    (BadMinority Tax3.mirC ∧ BadMinority Tax3.taxC ∧ BadMinority Tax3.modelA ∧ BadMinority Tax3.asC ∧
      BadMinority Tax3.nsC ∧ BadMinority Tax3.heC ∧ BadMinority Tax3.raceC) := by
  have hc : ∀ {n : ℕ} {luck : Fin (n + 1) → ℝ} {hluck : ∀ z, 0 < luck z} {L : Type} {feas : Set L}
      {σ : L → Fin 3 × Fin (n + 1) → Fin 3 → ℝ} {hσ : ∀ l s b, 0 ≤ σ l s b},
      BadMinority (Courts3.court n luck hluck L feas σ hσ) := fun {_ _ _ _ _ _ _} =>
    Courts3.court_badMinority _ _ _ _ _ _ _
  refine ⟨⟨Crim3.DM3.badMinority Pd kd hna, (Crim3.DN3.deters_needed kd hna).1, Crim3.HP3.badMinority kd hna w,
    Crim3.Becker3.badMinority Pb kd hna⟩, ⟨Due3.court_badMinority _ _ _ _ _ _ _ _,
    Due3.court_badMinority _ _ _ _ _ _ _ _, Due3.court_badMinority _ _ _ _ _ _ _ _, Due3.mk3_badMinority,
    Due3.mk3_badMinority, Due3.mk3_badMinority⟩, ⟨hc, hc, hc, hc⟩, ?_⟩
  exact ⟨Tax3.econU3_badMinority, Tax3.econU3_badMinority, Tax3.econU3_badMinority, Tax3.econU3_badMinority,
    Tax3.econU3_badMinority, Tax3.econU3_badMinority, Tax3.econU3_badMinority⟩

@[deprecated (since := "2026-12-11")] alias badMinority_of_unique := BadMinority.of_unique

end Lex.ThreeActors
