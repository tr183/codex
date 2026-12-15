import Lex.CostBenefit

open Finset

namespace Lex.DoubleDistortion

open Contract

section Clean

variable {Θ : Type*} [Fintype Θ]

structure Regime (Θ : Type*) where
  T : ℝ → ℝ
  b : ℝ → ℝ
  y : Θ → ℝ
  g : ℝ

noncomputable def util (v : Θ → ℝ → ℝ) (R : Regime Θ) (θ : Θ) (y : ℝ) : ℝ := y - v θ y - R.T y - R.b y + R.g

def SelfSelects (v : Θ → ℝ → ℝ) (Y : Set ℝ) (R : Regime Θ) : Prop :=
  ∀ θ, R.y θ ∈ Y ∧ ∀ y ∈ Y, util v R θ y ≤ util v R θ (R.y θ)

def Budget (w : Θ → ℝ) (E : ℝ) (R : Regime Θ) : Prop :=
  E + (∑ θ, w θ) * R.g ≤ ∑ θ, w θ * R.T (R.y θ)

noncomputable def burden (w : Θ → ℝ) (b : ℝ → ℝ) (y : Θ → ℝ) : ℝ := ∑ θ, w θ * b (y θ)

noncomputable def ksReplace (w : Θ → ℝ) (R : Regime Θ) (bₑ : ℝ → ℝ) : Regime Θ where
  T y := R.T y + R.b y - bₑ y
  b := bₑ
  y := R.y
  g := R.g + (burden w R.b R.y - burden w bₑ R.y) / ∑ θ, w θ

omit [Fintype Θ] in

theorem rule_as_tax (v : Θ → ℝ → ℝ) (R : Regime Θ) (bₑ : ℝ → ℝ) (θ : Θ) (y : ℝ) :
    util v R θ y = util v ⟨fun y => R.T y + R.b y - bₑ y, bₑ, R.y, R.g⟩ θ y := by
  simp only [util]
  ring

theorem util_ksReplace (v : Θ → ℝ → ℝ) (w : Θ → ℝ) (R : Regime Θ) (bₑ : ℝ → ℝ) (θ : Θ) (y : ℝ) :
    util v (ksReplace w R bₑ) θ y = util v R θ y + (burden w R.b R.y - burden w bₑ R.y) / ∑ θ, w θ := by
  simp only [util, ksReplace]
  ring

theorem selfSelects_ksReplace {v : Θ → ℝ → ℝ} {Y : Set ℝ} {R : Regime Θ} (w : Θ → ℝ) (bₑ : ℝ → ℝ)
    (h : SelfSelects v Y R) : SelfSelects v Y (ksReplace w R bₑ) := by
  unfold SelfSelects at h ⊢
  intro θ
  have e : (ksReplace w R bₑ).y = R.y := rfl
  rw [e]
  refine ⟨(h θ).1, fun y hy => ?_⟩
  rw [util_ksReplace, util_ksReplace]
  linarith [(h θ).2 y hy]

theorem budget_ksReplace {w : Θ → ℝ} {E : ℝ} {R : Regime Θ} (bₑ : ℝ → ℝ) (hW : 0 < ∑ θ, w θ)
    (h : Budget w E R) : Budget w E (ksReplace w R bₑ) := by
  unfold Budget at h ⊢
  have e1 : ∑ θ, w θ * (ksReplace w R bₑ).T ((ksReplace w R bₑ).y θ) =
      ∑ θ, w θ * R.T (R.y θ) + (burden w R.b R.y - burden w bₑ R.y) := by
    unfold burden
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun θ _ => by simp only [ksReplace]; ring
  have e2 : (∑ θ, w θ) * (ksReplace w R bₑ).g =
      (∑ θ, w θ) * R.g + (burden w R.b R.y - burden w bₑ R.y) := by
    simp only [ksReplace]
    field_simp
  rw [e1, e2]
  linarith

theorem kaplow_shavell {v : Θ → ℝ → ℝ} {Y : Set ℝ} {w : Θ → ℝ} {E : ℝ} {R : Regime Θ} {bₑ : ℝ → ℝ}
    (hW : 0 < ∑ θ, w θ) (hS : SelfSelects v Y R) (hB : Budget w E R) (hΔ : burden w bₑ R.y < burden w R.b R.y) :
    SelfSelects v Y (ksReplace w R bₑ) ∧ Budget w E (ksReplace w R bₑ) ∧ (ksReplace w R bₑ).y = R.y ∧
      ∀ θ, util v R θ (R.y θ) < util v (ksReplace w R bₑ) θ ((ksReplace w R bₑ).y θ) := by
  refine ⟨selfSelects_ksReplace w bₑ hS, budget_ksReplace bₑ hW hB, rfl, fun θ => ?_⟩
  rw [util_ksReplace]
  have : 0 < (burden w R.b R.y - burden w bₑ R.y) / ∑ θ, w θ := div_pos (by linarith) hW
  show util v R θ (R.y θ) < util v R θ (R.y θ) + _
  linarith

end Clean

section Veil

variable {W : World} {C : Contract W} {Θ : Type*} [Fintype Θ]

structure TaxRule (C : Contract W) (G : Finset W.Being) (ty : W.Being → Θ) (v : Θ → ℝ → ℝ) (Y : Set ℝ)
    (w : Θ → ℝ) (E : ℝ) (Rules : Set (ℝ → ℝ)) where
  regime : C.Law → Regime Θ
  w_pos : 0 < ∑ θ, w θ
  inside : ∀ l s b, b ∈ G → C.welfare l s b = util v (regime l) (ty b) ((regime l).y (ty b))
  outside : ∀ l l' s b, b ∉ G → C.welfare l s b = C.welfare l' s b
  rich : ∀ R : Regime Θ, R.b ∈ Rules → SelfSelects v Y R → Budget w E R → ∃ l ∈ C.feasible, regime l = R

variable {G : Finset W.Being} {ty : W.Being → Θ} {v : Θ → ℝ → ℝ} {Y : Set ℝ} {w : Θ → ℝ} {E : ℝ}
  {Rules : Set (ℝ → ℝ)}

theorem TaxRule.toHidden (P : TaxRule C G ty v Y w E Rules) :
    HiddenAbility C G ty (fun θ R => util v R θ (R.y θ)) {R | R.b ∈ Rules ∧ SelfSelects v Y R ∧ Budget w E R}
      P.regime :=
  ⟨P.inside, P.outside, fun R hR => P.rich R hR.1 hR.2.1 hR.2.2⟩

theorem Justified.efficient_rule [Nonempty C.State] (P : TaxRule C G ty v Y w E Rules) (hG : G.Nonempty)
    {l : C.Law} (h : C.Justified l) (hS : SelfSelects v Y (P.regime l)) (hB : Budget w E (P.regime l))
    {bₑ : ℝ → ℝ} (hbₑ : bₑ ∈ Rules) :
    burden w (P.regime l).b (P.regime l).y ≤ burden w bₑ (P.regime l).y := by
  by_contra hlt
  push Not at hlt
  obtain ⟨hS', hB', -, hgain⟩ := kaplow_shavell P.w_pos hS hB hlt
  obtain ⟨b₀, hb₀⟩ := hG
  exact P.toHidden.not_justified (a := ksReplace w (P.regime l) bₑ) ⟨hbₑ, hS', hB'⟩
    (fun b _ => (hgain (ty b)).le) ⟨b₀, hb₀, hgain (ty b₀)⟩ h

theorem not_justified_of_costlier_rule [Nonempty C.State] (P : TaxRule C G ty v Y w E Rules) (hG : G.Nonempty)
    {l : C.Law} (hS : SelfSelects v Y (P.regime l)) (hB : Budget w E (P.regime l)) {bₑ : ℝ → ℝ}
    (hbₑ : bₑ ∈ Rules) (hΔ : burden w bₑ (P.regime l).y < burden w (P.regime l).b (P.regime l).y) :
    ¬ C.Justified l :=
  fun h => absurd (Justified.efficient_rule P hG h hS hB hbₑ) (not_le.2 hΔ)

end Veil

namespace Models

open Worlds.Gen3 (world B3 upto_univ econS econS_value econS_badMinority)

noncomputable def vM (θ : Bool) (y : ℝ) : ℝ := if θ then (y - 1) / 4 else y - 1

noncomputable def bR (y : ℝ) : ℝ := 3 / 4 * y - 1

noncomputable def bE (_ : ℝ) : ℝ := 0

noncomputable def R₀ : Regime Bool := ⟨fun _ => 0, bR, fun θ => if θ then 2 else 1, 0⟩

theorem R₀_selfSelects : SelfSelects vM {1, 2} R₀ := by
  intro θ
  cases θ
  · refine ⟨by simp [R₀], fun y hy => ?_⟩
    rcases hy with rfl | rfl <;> norm_num [util, vM, R₀, bR]
  · refine ⟨by simp [R₀], fun y hy => ?_⟩
    rcases hy with rfl | rfl <;> norm_num [util, vM, R₀, bR]

theorem R₀_budget : Budget (fun _ : Bool => (1 : ℝ)) 0 R₀ := by
  simp [Budget, R₀]

theorem R₀_burden : burden (fun _ : Bool => (1 : ℝ)) bE R₀.y < burden (fun _ : Bool => (1 : ℝ)) bR R₀.y := by
  norm_num [burden, bE, bR, R₀, Fintype.sum_bool]

theorem ks_instance :
    (∀ θ, util vM R₀ θ (R₀.y θ) = 5 / 4) ∧
      ∀ θ, util vM (ksReplace (fun _ => 1) R₀ bE) θ ((ksReplace (fun _ => 1) R₀ bE).y θ) = 5 / 4 + 1 / 8 := by
  refine ⟨fun θ => ?_, fun θ => ?_⟩
  · cases θ <;> norm_num [util, vM, R₀, bR]
  · rw [util_ksReplace]
    cases θ <;> norm_num [util, vM, R₀, bR, bE, burden, ksReplace, Fintype.sum_bool]

noncomputable def wR (R : Regime Bool) (_ : Fin 3) (b : B3) : ℝ :=
  if b = 0 then util vM R false (R.y false) else if b = 1 then util vM R true (R.y true) else 0

def tyM (b : B3) : Bool := decide (b = 1)

noncomputable abbrev ksC : Contract world :=
  econS (Regime Bool) {R | R.b ∈ ({bR, bE} : Set (ℝ → ℝ)) ∧ SelfSelects vM {1, 2} R ∧ Budget (fun _ => 1) 0 R} wR

noncomputable def ksP : TaxRule ksC {0, 1} tyM vM {1, 2} (fun _ => 1) 0 {bR, bE} where
  regime R := R
  w_pos := by norm_num [Fintype.sum_bool]
  inside l s b hb := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl <;> simp [wR, tyM]
  outside l l' s b hb := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
    simp [wR, hb.1, hb.2]
  rich R hb hS hB := ⟨R, ⟨hb, hS, hB⟩, rfl⟩

theorem ks_consistent : ¬ ksC.Justified R₀ ∧ BadMinority ksC := by
  have : Nonempty ksC.State := ⟨(0 : Fin 3)⟩
  exact ⟨not_justified_of_costlier_rule ksP ⟨0, by simp⟩ R₀_selfSelects R₀_budget
    (show bE ∈ ({bR, bE} : Set (ℝ → ℝ)) from Or.inr rfl) R₀_burden, econS_badMinority⟩

noncomputable def wX (l : Bool) (_ : Fin 3) (b : B3) : ℝ := if l then ![2, 1, 0] b else ![4, 0, 0] b

theorem exception_split :
    (econS Bool Set.univ wX).Justified false ∧ (econS Bool Set.univ wX).Justified true ∧
      BadMinority (econS Bool Set.univ wX) := by
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩, econS_badMinority⟩
  · cases l'
    · exact superior_irrefl _
    · refine not_superior_of_lt chooser_id (Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩)
      rw [econS_value hT, econS_value hT]
      norm_num [Fin.sum_univ_three, wX]
  · cases l'
    · refine not_superior_of_lt (chooser_min 1) (Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩)
      rw [econS_value hT, econS_value hT]
      norm_num [Fin.sum_univ_three, wX, min_def]
    · exact superior_irrefl _

end Models

end Lex.DoubleDistortion
