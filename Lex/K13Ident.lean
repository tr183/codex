import Mathlib
import Lex.Identify

namespace Lex

namespace K13Ident

open Finset

def A : Fin 10 → Bool := ![true, true, false, true, true, true, true, true, true, true]

def C : Fin 10 → Bool := ![false, false, true, true, true, true, true, true, true, true]

def P : Fin 10 → Bool := fun _ => true

def truth (loc : Option (Fin 10)) (i : Fin 10) : Bool := if loc = some i then !P i else P i

def errs (d t : Fin 10 → Bool) : ℕ := (univ.filter fun i => d i ≠ t i).card

def gain (loc : Option (Fin 10)) : ℚ := ((errs C (truth loc) : ℚ) - errs A (truth loc)) / 10

theorem disagree_A : errs A P = 1 := by decide
theorem disagree_C : errs C P = 2 := by decide

theorem errs_table : ∀ loc : Fin 10, (errs A (truth (some loc)), errs C (truth (some loc))) =
    if loc.val < 2 then (2, 1) else if loc.val = 2 then (0, 3) else (2, 3) := by decide

theorem errs_none : (errs A (truth none), errs C (truth none)) = (1, 2) := by decide

theorem gain_table (loc : Fin 10) :
    gain (some loc) = if loc.val < 2 then -1 / 10 else if loc.val = 2 then 3 / 10 else 1 / 10 := by
  have := errs_table loc
  split_ifs at this ⊢ <;> simp only [Prod.mk.injEq] at this <;> rw [gain, this.1, this.2] <;> norm_num

theorem gain_U {loc : Fin 10} (h : loc.val < 2) : gain (some loc) = -1 / 10 := by
  simp [gain_table, h]

theorem gain_V : gain (some 2) = 3 / 10 := by
  simp [gain_table]

theorem gain_W {loc : Fin 10} (h : 3 ≤ loc.val) : gain (some loc) = 1 / 10 := by
  simp only [gain_table, show ¬ loc.val < 2 by omega, show ¬ loc.val = 2 by omega, ite_false]

theorem gain_none : gain none = 1 / 10 := by
  have := errs_none
  rw [Prod.mk.injEq] at this
  rw [gain, this.1, this.2]; norm_num

theorem three_gains : gain (some 0) = -1 / 10 ∧ gain (some 2) = 3 / 10 ∧ gain (some 3) = 1 / 10 :=
  ⟨gain_U (by decide), gain_V, gain_W (by decide)⟩

def pay (useA : Bool) (loc : Option (Fin 10)) : ℚ :=
  20 - 2 * (errs (if useA then A else C) (truth loc) : ℚ) - if useA then 1 else 0

theorem pay_diff (loc : Option (Fin 10)) : pay true loc - pay false loc = 20 * gain loc - 1 := by
  simp only [pay, gain, ite_true, Bool.false_eq_true, ite_false]; ring

theorem prefers_iff (loc : Option (Fin 10)) : pay false loc < pay true loc ↔ 1 / 20 < gain loc := by
  have := pay_diff loc
  constructor <;> intro h <;> linarith

theorem prefers_U {loc : Fin 10} (h : loc.val < 2) : pay true (some loc) < pay false (some loc) := by
  have := pay_diff (some loc); rw [gain_U h] at this; linarith

theorem prefers_V : pay false (some 2) < pay true (some 2) := by
  rw [prefers_iff, gain_V]; norm_num

theorem prefers_W {loc : Fin 10} (h : 3 ≤ loc.val) : pay false (some loc) < pay true (some loc) := by
  rw [prefers_iff, gain_W h]; norm_num

theorem prefers_A_iff (loc : Fin 10) : pay false (some loc) < pay true (some loc) ↔ 2 ≤ loc.val := by
  rw [prefers_iff, gain_table]
  split_ifs <;> norm_num <;> omega

section Identity

variable {ι : Type*} [Fintype ι]

def dispute (a c p : Bool) : ℤ := if a = p ∧ c ≠ p then 1 else if c = p ∧ a ≠ p then -1 else 0

def mistake (p t : Bool) : ℤ := if p ≠ t then 1 else 0

theorem case_identity (a c p t : Bool) :
    ((if c ≠ t then 1 else 0 : ℤ) - if a ≠ t then 1 else 0) = (1 - 2 * mistake p t) * dispute a c p := by
  cases a <;> cases c <;> cases p <;> cases t <;> decide

theorem gain_identity (a c p t : ι → Bool) :
    ((univ.filter fun i => c i ≠ t i).card : ℤ) - (univ.filter fun i => a i ≠ t i).card =
      (univ.filter fun i => dispute (a i) (c i) (p i) = 1).card
        - (univ.filter fun i => dispute (a i) (c i) (p i) = -1).card
        - 2 * (univ.filter fun i => dispute (a i) (c i) (p i) = 1 ∧ p i ≠ t i).card
        + 2 * (univ.filter fun i => dispute (a i) (c i) (p i) = -1 ∧ p i ≠ t i).card := by
  simp only [Finset.card_filter]
  push_cast
  rw [← Finset.sum_sub_distrib]
  have key : ∀ i, ((if c i ≠ t i then 1 else 0 : ℤ) - if a i ≠ t i then 1 else 0) =
      (if dispute (a i) (c i) (p i) = 1 then 1 else 0) - (if dispute (a i) (c i) (p i) = -1 then 1 else 0)
      - 2 * (if dispute (a i) (c i) (p i) = 1 ∧ p i ≠ t i then 1 else 0)
      + 2 * (if dispute (a i) (c i) (p i) = -1 ∧ p i ≠ t i then 1 else 0) := by
    intro i
    generalize a i = x; generalize c i = y; generalize p i = z; generalize t i = w
    cases x <;> cases y <;> cases z <;> cases w <;> decide
  rw [Finset.sum_congr rfl fun i _ => key i]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]

def mean (f : ι → ℚ) : ℚ := (∑ i, f i) / Fintype.card ι

theorem covariance_identity (Z B : ι → ℚ) :
    mean (fun i => (1 - 2 * Z i) * B i) =
      (1 - 2 * mean Z) * mean B - 2 * (mean (fun i => Z i * B i) - mean Z * mean B) := by
  unfold mean
  have : ∑ i, (1 - 2 * Z i) * B i = ∑ i, B i - 2 * ∑ i, Z i * B i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [this]; ring

theorem ten_identity (loc : Fin 10) :
    (10 : ℚ) * gain (some loc) = 1 - 2 * (if loc.val < 2 then 1 else 0) + 2 * (if loc.val = 2 then 1 else 0) := by
  rw [gain_table]
  split_ifs <;> (try omega) <;> norm_num

theorem ten_identity_none : (10 : ℚ) * gain none = 1 := by rw [gain_none]; norm_num

end Identity

section Bounds

def Feasible (u v w l h ku kv kw : ℕ) : Prop :=
  ku ≤ u ∧ kv ≤ v ∧ kw ≤ w ∧ l ≤ ku + kv + kw ∧ ku + kv + kw ≤ h

def num (g : ℤ) (ku kv : ℕ) : ℤ := g - 2 * ku + 2 * kv

def lowest (g : ℤ) (u w l h : ℕ) : ℤ := g - 2 * (min u h : ℕ) + 2 * ((l - u - w : ℕ) : ℤ)

def highest (g : ℤ) (v w l h : ℕ) : ℤ := g + 2 * (min v h : ℕ) - 2 * ((l - v - w : ℕ) : ℤ)

theorem lower_le {g : ℤ} {u v w l h ku kv kw : ℕ} (hf : Feasible u v w l h ku kv kw) :
    lowest g u w l h ≤ num g ku kv := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hf
  unfold lowest num
  rcases le_total u h with hm | hm
  · rw [min_eq_left hm]; omega
  · rw [min_eq_right hm]; omega

theorem lower_attained (g : ℤ) {u v w l h : ℕ} (hlh : l ≤ h) (hcap : l ≤ u + v + w) :
    ∃ ku kv kw, Feasible u v w l h ku kv kw ∧ num g ku kv = lowest g u w l h := by
  refine ⟨min u h, l - u - w, min w (l - min u h), ?_, ?_⟩
  · unfold Feasible
    rcases le_total u h with hm | hm
    · rw [min_eq_left hm]
      rcases le_total w (l - u) with hw | hw
      · rw [min_eq_left hw]; omega
      · rw [min_eq_right hw]; omega
    · rw [min_eq_right hm]
      rcases le_total w (l - h) with hw | hw
      · rw [min_eq_left hw]; omega
      · rw [min_eq_right hw]; omega
  · unfold num lowest; ring

theorem le_upper {g : ℤ} {u v w l h ku kv kw : ℕ} (hf : Feasible u v w l h ku kv kw) :
    num g ku kv ≤ highest g v w l h := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hf
  unfold highest num
  rcases le_total v h with hm | hm
  · rw [min_eq_left hm]; omega
  · rw [min_eq_right hm]; omega

theorem upper_attained (g : ℤ) {u v w l h : ℕ} (hlh : l ≤ h) (hcap : l ≤ u + v + w) :
    ∃ ku kv kw, Feasible u v w l h ku kv kw ∧ num g ku kv = highest g v w l h := by
  refine ⟨l - v - w, min v h, min w (l - min v h), ?_, ?_⟩
  · unfold Feasible
    rcases le_total v h with hm | hm
    · rw [min_eq_left hm]
      rcases le_total w (l - v) with hw | hw
      · rw [min_eq_left hw]; omega
      · rw [min_eq_right hw]; omega
    · rw [min_eq_right hm]
      rcases le_total w (l - h) with hw | hw
      · rw [min_eq_left hw]; omega
      · rw [min_eq_right hw]; omega
  · unfold num highest; ring

theorem interior_gap {g : ℤ} {ku kv kw : ℕ} (hf : Feasible 1 1 0 1 1 ku kv kw) : num g ku kv ≠ g := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hf
  unfold num; omega

theorem ten_bounds : lowest 1 2 7 1 1 = -1 ∧ highest 1 1 7 1 1 = 3 := by decide

end Bounds

section Plans

open Identify

def ansOne (loc : Fin 10) : Bool := decide (2 ≤ loc.val)
def ansAtMost : Option (Fin 10) → Bool
  | none => true
  | some loc => ansOne loc

theorem ansOne_iff (loc : Fin 10) : ansOne loc = true ↔ 1 / 20 < gain (some loc) := by
  rw [ansOne, decide_eq_true_iff, ← prefers_iff, prefers_A_iff]

theorem ansAtMost_iff (loc : Option (Fin 10)) : ansAtMost loc = true ↔ 1 / 20 < gain loc := by
  rcases loc with _ | loc
  · simp only [ansAtMost, gain_none, true_iff]; norm_num
  · exact ansOne_iff loc

def obsOne {F : Type*} (acc : F → Fin 10) (f : F) (loc : Fin 10) : ℕ := if loc = acc f then 1 else 0
def obsAtMost {F : Type*} (acc : F → Fin 10) (f : F) (loc : Option (Fin 10)) : ℕ :=
  if loc = some (acc f) then 1 else 0

def AOne (loc : Fin 10) : Finset Bool := {ansOne loc}
def AAtMost (loc : Option (Fin 10)) : Finset Bool := {ansAtMost loc}

def unit {F : Type*} (_ : F) : ℕ := 1

def accAll : Fin 10 → Fin 10 := id
def accU : Fin 2 → Fin 10 := fun f => ⟨f.val, by omega⟩
def accNotU : Fin 8 → Fin 10 := fun f => ⟨f.val + 2, by omega⟩
def accW : Fin 7 → Fin 10 := fun f => ⟨f.val + 3, by omega⟩

variable {Ω F β : Type*} [DecidableEq Ω] [DecidableEq β] (obs : F → Ω → ℕ) (c : F → ℕ) (A' : Ω → Finset β)

omit [DecidableEq Ω] [DecidableEq β] in

theorem run_eq_of_same_obs {ω₁ ω₂ : Ω} (h : ∀ f, obs f ω₁ = obs f ω₂) :
    ∀ s : Strategy F β, run obs s ω₁ = run obs s ω₂
  | .stop _ => rfl
  | .ask f next => by simp only [run, h f]; exact run_eq_of_same_obs h (next (obs f ω₂))

theorem not_correct_of_same_obs {B : Finset Ω} {ω₁ ω₂ : Ω} (h₁ : ω₁ ∈ B) (h₂ : ω₂ ∈ B)
    (h : ∀ f, obs f ω₁ = obs f ω₂) (hd : Disjoint (A' ω₁) (A' ω₂)) (s : Strategy F β) :
    ¬ Correct obs A' s B := fun hc => by
  have a1 := run_mem obs A' s B hc ω₁ h₁
  have a2 := run_mem obs A' s B hc ω₂ h₂
  rw [run_eq_of_same_obs obs h s] at a1
  exact Finset.disjoint_left.1 hd a1 a2

variable [Fintype β]

omit [DecidableEq β] [Fintype β] in
theorem one_le_wcost [Nonempty β] (hc1 : ∀ f, 1 ≤ c f) {B : Finset Ω} (hS : ¬ Shared A' B) :
    ∀ s : Strategy F β, Correct obs A' s B → 1 ≤ wcost obs c s B
  | .stop a, h => absurd ⟨a, h⟩ hS
  | .ask f next, _ => by
      have hB : B ≠ ∅ := by rintro rfl; exact hS ⟨Classical.arbitrary β, by simp⟩
      simp only [wcost, hB, ite_false]; have := hc1 f; omega

omit [DecidableEq β] [Fintype β] in

theorem two_le_wcost [Nonempty β] (hc1 : ∀ f, 1 ≤ c f) {B : Finset Ω} (hS : ¬ Shared A' B)
    (hcell : ∀ f, ∃ ω ∈ B, ¬ Shared A' (cell obs B f (obs f ω))) :
    ∀ s : Strategy F β, Correct obs A' s B → 2 ≤ wcost obs c s B
  | .stop a, h => absurd ⟨a, h⟩ hS
  | .ask f next, h => by
      obtain ⟨ω, hω, hns⟩ := hcell f
      have hB : B ≠ ∅ := by rintro rfl; simp at hω
      have h1 := one_le_wcost obs c A' hc1 hns (next (obs f ω)) (h ω hω)
      have hle : wcost obs c (next (obs f ω)) (cell obs B f (obs f ω)) ≤
          B.sup (fun ω => wcost obs c (next (obs f ω)) (cell obs B f (obs f ω))) :=
        Finset.le_sup (f := fun ω => wcost obs c (next (obs f ω)) (cell obs B f (obs f ω))) hω
      simp only [wcost, hB, ite_false]; have := hc1 f; omega

omit [DecidableEq β] [Fintype β] in

theorem card_le_wcost (hc1 : ∀ f, 1 ≤ c f) {ω₀ : Ω} (h0 : ∀ f, obs f ω₀ = 0) :
    ∀ (s : Strategy F β) (B D : Finset Ω), ω₀ ∈ B → D ⊆ B → (∀ d ∈ D, Disjoint (A' ω₀) (A' d)) →
      (∀ f, (D.filter fun d => obs f d ≠ 0).card ≤ 1) → Correct obs A' s B → D.card ≤ wcost obs c s B
  | .stop a, B, D, h0B, hDB, hdis, _, hc => by
      have ha := hc ω₀ h0B
      rcases D.eq_empty_or_nonempty with rfl | ⟨d, hd⟩
      · simp
      · exact absurd (hc d (hDB hd)) (Finset.disjoint_left.1 (hdis d hd) ha)
  | .ask f next, B, D, h0B, hDB, hdis, hone, hc => by
      have hB : B ≠ ∅ := by rintro rfl; simp at h0B
      set D' := D.filter fun d => obs f d = 0
      have hsplit : D.card ≤ D'.card + 1 := by
        have hsub : D ⊆ D' ∪ D.filter fun d => obs f d ≠ 0 := by
          intro d hd
          by_cases h : obs f d = 0
          · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hd, h⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hd, h⟩)
        have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have h1 := hone f
        omega
      have hcell : ω₀ ∈ cell obs B f (obs f ω₀) := cell_mem obs h0B
      have hD' : D' ⊆ cell obs B f (obs f ω₀) := by
        intro d hd
        simp only [D', Finset.mem_filter] at hd
        exact Finset.mem_filter.2 ⟨hDB hd.1, by rw [hd.2, h0 f]⟩
      have ih := card_le_wcost hc1 h0 (next (obs f ω₀)) (cell obs B f (obs f ω₀)) D' hcell hD'
        (fun d hd => hdis d (Finset.mem_filter.1 hd).1)
        (fun f' => (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ D))).trans (hone f'))
        (hc ω₀ h0B)
      have hle : wcost obs c (next (obs f ω₀)) (cell obs B f (obs f ω₀)) ≤
          B.sup (fun ω => wcost obs c (next (obs f ω)) (cell obs B f (obs f ω))) :=
        Finset.le_sup (f := fun ω => wcost obs c (next (obs f ω)) (cell obs B f (obs f ω))) h0B
      simp only [wcost, hB, ite_false]; have := hc1 f; omega

omit [Fintype β] in

def correctV : Strategy F β → Finset Ω → Bool
  | .stop a, B => decide (∀ ω ∈ B, a ∈ A' ω)
  | .ask f next, B => decide (∀ v ∈ B.image (obs f), correctV (next v) (cell obs B f v) = true)

omit [DecidableEq Ω] [Fintype β] in
theorem correctV_iff : ∀ (s : Strategy F β) (B : Finset Ω), correctV obs A' s B = true ↔ Correct obs A' s B
  | .stop a, B => by simp [correctV, Correct]
  | .ask f next, B => by
      simp only [correctV, Correct, decide_eq_true_eq, Finset.forall_mem_image]
      exact forall₂_congr fun ω _ => correctV_iff (next (obs f ω)) _

omit [Fintype β] in

def wcostV : Strategy F β → Finset Ω → ℕ
  | .stop _, _ => 0
  | .ask f next, B => if B = ∅ then 0 else c f + (B.image (obs f)).sup (fun v => wcostV (next v) (cell obs B f v))

omit [DecidableEq β] [Fintype β] in
theorem wcostV_eq : ∀ (s : Strategy F β) (B : Finset Ω), wcostV obs c s B = wcost obs c s B
  | .stop _, _ => rfl
  | .ask f next, B => by
      simp only [wcostV, wcost, Finset.sup_image]
      congr 2
      exact Finset.sup_congr rfl fun ω _ => wcostV_eq (next (obs f ω)) _

def treeU {F : Type*} (u1 u2 : F) : Strategy F Bool :=
  .ask u1 fun v => if v = 1 then .stop false else .ask u2 fun v => if v = 1 then .stop false else .stop true

theorem plan_all_upper : Correct (obsOne accAll) AOne (treeU 0 1) univ ∧
    wcost (obsOne accAll) unit (treeU 0 1) univ = 2 := by
  rw [← correctV_iff, ← wcostV_eq]; decide +kernel

theorem plan_all : (∃ s, Correct (obsOne accAll) AOne s univ ∧ wcost (obsOne accAll) unit s univ = 2) ∧
    ∀ s, Correct (obsOne accAll) AOne s univ → 2 ≤ wcost (obsOne accAll) unit s univ :=
  ⟨⟨_, plan_all_upper⟩, two_le_wcost _ _ _ (fun _ => le_rfl) (by decide +kernel) (by decide +kernel)⟩

theorem plan_onlyU_upper : Correct (obsOne accU) AOne (treeU 0 1) univ ∧
    wcost (obsOne accU) unit (treeU 0 1) univ = 2 := by
  rw [← correctV_iff, ← wcostV_eq]; decide +kernel

theorem plan_onlyU : (∃ s, Correct (obsOne accU) AOne s univ ∧ wcost (obsOne accU) unit s univ = 2) ∧
    ∀ s, Correct (obsOne accU) AOne s univ → 2 ≤ wcost (obsOne accU) unit s univ :=
  ⟨⟨_, plan_onlyU_upper⟩, two_le_wcost _ _ _ (fun _ => le_rfl) (by decide +kernel) (by decide +kernel)⟩

def chain : ℕ → Strategy (Fin 8) Bool
  | 0 => .stop false
  | k + 1 => .ask ⟨(7 - k) % 8, Nat.mod_lt _ (by omega)⟩ fun v => if v = 1 then .stop true else chain k

theorem plan_allButU_upper : Correct (obsOne accNotU) AOne (chain 8) univ ∧
    wcost (obsOne accNotU) unit (chain 8) univ = 8 := by
  rw [← correctV_iff, ← wcostV_eq]; decide +kernel

theorem plan_allButU : (∃ s, Correct (obsOne accNotU) AOne s univ ∧ wcost (obsOne accNotU) unit s univ = 8) ∧
    ∀ s, Correct (obsOne accNotU) AOne s univ → 8 ≤ wcost (obsOne accNotU) unit s univ := by
  refine ⟨⟨_, plan_allButU_upper⟩, fun s hs => ?_⟩
  have := card_le_wcost (obsOne accNotU) unit AOne (fun _ => le_rfl) (ω₀ := 0) (by decide) s univ
    (univ.filter fun loc : Fin 10 => 2 ≤ loc.val) (mem_univ _) (subset_univ _) (by decide) (by decide) hs
  have hcard : (univ.filter fun loc : Fin 10 => 2 ≤ loc.val).card = 8 := by decide
  rwa [hcard] at this

theorem plan_onlyW (s : Strategy (Fin 7) Bool) : ¬ Correct (obsOne accW) AOne s univ :=
  not_correct_of_same_obs _ _ (ω₁ := 0) (ω₂ := 2) (mem_univ _) (mem_univ _) (by decide) (by decide) s

theorem plan_all_atMost_upper : Correct (obsAtMost accAll) AAtMost (treeU 0 1) univ ∧
    wcost (obsAtMost accAll) unit (treeU 0 1) univ = 2 := by
  rw [← correctV_iff, ← wcostV_eq]; decide +kernel

theorem plan_all_atMost :
    (∃ s, Correct (obsAtMost accAll) AAtMost s univ ∧ wcost (obsAtMost accAll) unit s univ = 2) ∧
    ∀ s, Correct (obsAtMost accAll) AAtMost s univ → 2 ≤ wcost (obsAtMost accAll) unit s univ :=
  ⟨⟨_, plan_all_atMost_upper⟩, two_le_wcost _ _ _ (fun _ => le_rfl) (by decide +kernel) (by decide +kernel)⟩

theorem plan_onlyU_atMost_upper : Correct (obsAtMost accU) AAtMost (treeU 0 1) univ ∧
    wcost (obsAtMost accU) unit (treeU 0 1) univ = 2 := by
  rw [← correctV_iff, ← wcostV_eq]; decide +kernel

theorem plan_onlyU_atMost :
    (∃ s, Correct (obsAtMost accU) AAtMost s univ ∧ wcost (obsAtMost accU) unit s univ = 2) ∧
    ∀ s, Correct (obsAtMost accU) AAtMost s univ → 2 ≤ wcost (obsAtMost accU) unit s univ :=
  ⟨⟨_, plan_onlyU_atMost_upper⟩, two_le_wcost _ _ _ (fun _ => le_rfl) (by decide +kernel) (by decide +kernel)⟩

theorem plan_allButU_atMost (s : Strategy (Fin 8) Bool) : ¬ Correct (obsAtMost accNotU) AAtMost s univ :=
  not_correct_of_same_obs _ _ (ω₁ := none) (ω₂ := some 0) (mem_univ _) (mem_univ _) (by decide) (by decide) s

theorem plan_onlyW_atMost (s : Strategy (Fin 7) Bool) : ¬ Correct (obsAtMost accW) AAtMost s univ :=
  not_correct_of_same_obs _ _ (ω₁ := some 0) (ω₂ := some 2) (mem_univ _) (mem_univ _) (by decide) (by decide) s

end Plans

namespace Lies

inductive Plan (n : ℕ) where
  | stop : Bool → Plan n
  | ask : Fin n → (Bool → Plan n) → Plan n

variable {n : ℕ}

def truth (h : Option (Fin n)) (j : Fin n) : Bool := decide (h = some j)

def step (L : Option (Fin n) → ℕ) (j : Fin n) (b : Bool) : Option (Fin n) → ℕ :=
  fun h => L h + if b = truth h j then 0 else 1

def Correct (r : ℕ) : Plan n → (Option (Fin n) → ℕ) → Prop
  | .stop a, L => ∀ h, L h ≤ r → a = h.isSome
  | .ask j k, L => ∀ b, Correct r (k b) (step L j b)

def depth : Plan n → ℕ
  | .stop _ => 0
  | .ask _ k => 1 + max (depth (k true)) (depth (k false))

def Long (r : ℕ) : Plan n → (Option (Fin n) → ℕ) → ℕ → Prop
  | _, _, 0 => True
  | .stop _, _, _ + 1 => False
  | .ask j k, L, m + 1 => ∃ b, (∃ h, step L j b h ≤ r) ∧ Long r (k b) (step L j b) m

theorem Long.mono {r : ℕ} : ∀ (p : Plan n) (L : Option (Fin n) → ℕ) {m m' : ℕ}, m' ≤ m → Long r p L m →
    Long r p L m'
  | _, _, _, 0, _, _ => by cases ‹Plan n› <;> simp [Long]
  | .stop _, _, 0, _ + 1, h, _ => absurd h (by omega)
  | .stop _, _, _ + 1, _ + 1, _, h => h.elim
  | .ask _ _, _, 0, _ + 1, h, _ => absurd h (by omega)
  | .ask j k, L, m + 1, m' + 1, h, ⟨b, hb, hl⟩ => ⟨b, hb, Long.mono (k b) (step L j b) (by omega) hl⟩

theorem Long.le_depth {r : ℕ} : ∀ (p : Plan n) (L : Option (Fin n) → ℕ) (m : ℕ), Long r p L m → m ≤ depth p
  | _, _, 0, _ => Nat.zero_le _
  | .stop _, _, _ + 1, h => h.elim
  | .ask j k, L, m + 1, ⟨b, _, hl⟩ => by
      have := Long.le_depth (k b) (step L j b) m hl
      cases b <;> simp only [depth] <;> omega

def loop (j : Fin n) (rest : ℕ → Plan n) : ℕ → Plan n
  | 0 => .ask j fun b => if b then .stop true else rest 0
  | e + 1 => .ask j fun b => if b then loop j rest e else rest (e + 1)

def chk (j : Fin n) (cont : ℕ → Plan n) : ℕ → ℕ → Plan n
  | 0, e => cont e
  | k + 1, e => loop j (fun e' => chk j cont k e') e

def all (r : ℕ) : List (Fin n) → ℕ → Plan n
  | [], _ => .stop false
  | j :: js, e => chk j (all r js) (r + 1) e

def inquiry (n r : ℕ) : Plan n := all r (List.finRange n) r

theorem loop_depth (j : Fin n) (rest : ℕ → Plan n) (D : ℕ) :
    ∀ e, (∀ e' ≤ e, depth (rest e') ≤ D + e') → depth (loop j rest e) ≤ D + 1 + e
  | 0, h => by have := h 0 le_rfl; simp only [loop, depth, ite_true, Bool.false_eq_true, ite_false]; omega
  | e + 1, h => by
      have h1 := loop_depth j rest D e fun e' he' => h e' (by omega)
      have h2 := h (e + 1) le_rfl
      simp only [loop, depth, ite_true, Bool.false_eq_true, ite_false]; omega

theorem chk_depth (j : Fin n) (cont : ℕ → Plan n) (M : ℕ) :
    ∀ k e, (∀ e' ≤ e, depth (cont e') ≤ M + e') → depth (chk j cont k e) ≤ M + k + e
  | 0, e, h => by simpa [chk] using h e le_rfl
  | k + 1, e, h => by
      have := loop_depth j (fun e' => chk j cont k e') (M + k) e fun e' he' =>
        chk_depth j cont M k e' fun e'' he'' => h e'' (by omega)
      simp only [chk]; omega

theorem all_depth (r : ℕ) : ∀ (js : List (Fin n)) e, depth (all r js e) ≤ js.length * (r + 1) + e
  | [], e => by simp [all, depth]
  | j :: js, e => by
      have := chk_depth j (all r js) (js.length * (r + 1)) (r + 1) e fun e' _ => all_depth r js e'
      simp only [all, List.length_cons]; nlinarith

theorem inquiry_depth (n r : ℕ) : depth (inquiry n r) ≤ n * (r + 1) + r := by
  have := all_depth r (List.finRange n) r
  simpa [inquiry, List.length_finRange] using this

theorem step_none (L : Option (Fin n) → ℕ) (j : Fin n) (b : Bool) :
    step L j b none = L none + if b then 1 else 0 := by
  cases b <;> simp [step, truth]

theorem step_self (L : Option (Fin n) → ℕ) (j : Fin n) (b : Bool) :
    step L j b (some j) = L (some j) + if b then 0 else 1 := by
  cases b <;> simp [step, truth]

theorem le_step (L : Option (Fin n) → ℕ) (j : Fin n) (b : Bool) (h : Option (Fin n)) : L h ≤ step L j b h :=
  Nat.le_add_right _ _

theorem loop_correct {r : ℕ} (j : Fin n) (rest : ℕ → Plan n) (k : ℕ)
    (Q : (Option (Fin n) → ℕ) → Prop) (hQ : ∀ L j b, Q L → Q (step L j b)) :
    ∀ e L, e ≤ r → r - e ≤ L none → Q L → r + 1 ≤ L (some j) + (k + 1) →
      (∀ e' L', e' ≤ e → r - e' ≤ L' none → Q L' → r + 1 ≤ L' (some j) + k → Correct r (rest e') L') →
      Correct r (loop j rest e) L
  | 0, L, _, hn, hq, hj, hrest => by
      intro b
      cases b
      · simp only [Bool.false_eq_true, ite_false]
        refine hrest 0 _ le_rfl ?_ (hQ _ _ _ hq) ?_
        · rw [step_none]; simpa using hn
        · rw [step_self]; simp; omega
      · simp only [ite_true]
        intro h hh
        rcases h with _ | h
        · rw [step_none] at hh; simp at hh; omega
        · rfl
  | e + 1, L, he, hn, hq, hj, hrest => by
      intro b
      cases b
      · simp only [Bool.false_eq_true, ite_false]
        refine hrest (e + 1) _ le_rfl ?_ (hQ _ _ _ hq) ?_
        · rw [step_none]; simpa using hn
        · rw [step_self]; simp; omega
      · simp only [ite_true]
        refine loop_correct j rest k Q hQ e _ (by omega) ?_ (hQ _ _ _ hq) ?_ ?_
        · rw [step_none]; simp; omega
        · rw [step_self]; simpa using hj
        · intro e' L' he' hn' hq' hj'
          exact hrest e' L' (by omega) hn' hq' hj'

theorem chk_correct {r : ℕ} (j : Fin n) (cont : ℕ → Plan n)
    (Q : (Option (Fin n) → ℕ) → Prop) (hQ : ∀ L j b, Q L → Q (step L j b))
    (hcont : ∀ e' L', e' ≤ r → r - e' ≤ L' none → Q L' → r + 1 ≤ L' (some j) → Correct r (cont e') L') :
    ∀ k e L, e ≤ r → r - e ≤ L none → Q L → r + 1 ≤ L (some j) + k → Correct r (chk j cont k e) L
  | 0, e, L, he, hn, hq, hj => by simpa [chk] using hcont e L he hn hq hj
  | k + 1, e, L, he, hn, hq, hj => by
      simp only [chk]
      exact loop_correct j _ k Q hQ e L he hn hq hj fun e' L' he' hn' hq' hj' =>
        chk_correct j cont Q hQ hcont k e' L' (by omega) hn' hq' hj'

theorem all_correct (r : ℕ) : ∀ (js : List (Fin n)) e L, e ≤ r → r - e ≤ L none →
    (∀ j, j ∈ js ∨ r + 1 ≤ L (some j)) → Correct r (all r js e) L
  | [], e, L, _, _, hall => by
      intro h hh
      rcases h with _ | j
      · rfl
      · rcases hall j with hj | hj
        · simp at hj
        · omega
  | j :: js, e, L, he, hn, hall => by
      simp only [all]
      refine chk_correct j (all r js) (fun L => ∀ j', j' ∈ j :: js ∨ r + 1 ≤ L (some j'))
        (fun L j0 b hq j' => (hq j').imp id fun h => h.trans (le_step L j0 b _)) ?_ (r + 1) e L he hn hall (by omega)
      intro e' L' he' hn' hq' hj'
      refine all_correct r js e' L' he' hn' fun j' => ?_
      rcases hq' j' with h | h
      · rcases List.mem_cons.1 h with rfl | h
        · exact Or.inr hj'
        · exact Or.inl h
      · exact Or.inr h

theorem inquiry_correct (n r : ℕ) : Correct r (inquiry n r) (fun _ => 0) :=
  all_correct r (List.finRange n) r _ le_rfl (by simp) fun j => Or.inl (List.mem_finRange j)

theorem upper (n r : ℕ) : ∃ p : Plan n, Correct r p (fun _ => 0) ∧ depth p ≤ n * (r + 1) + r :=
  ⟨inquiry n r, inquiry_correct n r, inquiry_depth n r⟩

theorem phase_two {r : ℕ} (i : Fin n) :
    ∀ (p : Plan n) (L : Option (Fin n) → ℕ), L none ≤ r → L (some i) ≤ r → Correct r p L →
      Long r p L (r + 1 - L none)
  | .stop a, L, hn, hi, hc => by
      have h1 := hc none hn
      have h2 := hc (some i) hi
      simp only [Option.isSome_none, Option.isSome_some] at h1 h2
      exact absurd (h1.symm.trans h2) (by decide)
  | .ask j k, L, hn, hi, hc => by
      obtain ⟨m, hm⟩ : ∃ m, r + 1 - L none = m + 1 := ⟨r - L none, by omega⟩
      rw [hm]
      refine ⟨truth (some i) j, ⟨some i, ?_⟩, ?_⟩
      · simp only [step, ite_true]; simpa using hi
      · have hsi : step L j (truth (some i) j) (some i) = L (some i) := by simp [step]
        by_cases hij : i = j
        · subst hij
          have hb : truth (some i) i = true := by simp [truth]
          rw [hb] at hsi ⊢
          rcases Nat.eq_zero_or_pos m with rfl | hm0
          · simp [Long]
          · have := phase_two i (k true) (step L i true) (by rw [step_none]; simp; omega) (by rw [hsi]; exact hi)
              (hc true)
            rw [step_none] at this; simp only [ite_true] at this
            exact Long.mono _ _ (by omega) this
        · have hb : truth (some i) j = false := by simp [truth, hij]
          rw [hb] at hsi ⊢
          have := phase_two i (k false) (step L j false) (by rw [step_none]; simpa using hn)
            (by rw [hsi]; exact hi) (hc false)
          rw [step_none] at this; simp only [Bool.false_eq_true, ite_false, add_zero] at this
          exact Long.mono _ _ (by omega) this

theorem exists_light {r s : ℕ} (L : Option (Fin n) → ℕ) (hs : ∑ j, L (some j) = s) (hlt : s < n * (r + 1)) :
    ∃ i, L (some i) ≤ r := by
  by_contra hne
  simp only [not_exists, not_le] at hne
  have : ∑ _j : Fin n, (r + 1) ≤ ∑ j, L (some j) := Finset.sum_le_sum fun j _ => hne j
  simp at this; omega

theorem step_sum_clean (L : Option (Fin n) → ℕ) (j : Fin n) :
    ∑ j', step L j false (some j') = ∑ j', L (some j') + 1 := by
  have : ∀ j', step L j false (some j') = L (some j') + if j' = j then 1 else 0 := by
    intro j'
    by_cases h : j' = j
    · subst h; simp [step, truth]
    · simp [step, truth, h]
  simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem phase_one {r : ℕ} :
    ∀ (p : Plan n) (L : Option (Fin n) → ℕ) (s : ℕ), L none = 0 → ∑ j, L (some j) = s → s < n * (r + 1) →
      Correct r p L → Long r p L (n * (r + 1) + r - s)
  | .stop a, L, s, hn, hs, hlt, hc => by
      obtain ⟨i, hi⟩ := exists_light L hs hlt
      have h1 := hc none (by omega)
      have h2 := hc (some i) hi
      simp only [Option.isSome_none, Option.isSome_some] at h1 h2
      exact absurd (h1.symm.trans h2) (by decide)
  | .ask j k, L, s, hn, hs, hlt, hc => by
      by_cases hlast : s + 1 < n * (r + 1)
      · obtain ⟨m, hm⟩ : ∃ m, n * (r + 1) + r - s = m + 1 := ⟨n * (r + 1) + r - s - 1, by omega⟩
        rw [hm]
        refine ⟨false, ⟨none, by rw [step_none]; simp; omega⟩, ?_⟩
        have := phase_one (k false) (step L j false) (s + 1) (by rw [step_none]; simpa using hn)
          (by rw [step_sum_clean, hs]) hlast (hc false)
        exact Long.mono _ _ (by omega) this
      · obtain ⟨i, hi⟩ := exists_light L hs hlt
        have := phase_two i (.ask j k) L (by omega) hi hc
        rw [hn] at this
        exact Long.mono _ _ (by omega) this

theorem lower {r : ℕ} (hn : 1 ≤ n) (p : Plan n) (hc : Correct r p (fun _ => 0)) :
    Long r p (fun _ => 0) (n * (r + 1) + r) := by
  have := phase_one p (fun _ => 0) 0 rfl (by simp) (by positivity) hc
  simpa using this

theorem exact {r : ℕ} (hn : 1 ≤ n) :
    (∃ p : Plan n, Correct r p (fun _ => 0) ∧ depth p = n * (r + 1) + r) ∧
    ∀ p : Plan n, Correct r p (fun _ => 0) → n * (r + 1) + r ≤ depth p :=
  ⟨⟨inquiry n r, inquiry_correct n r, le_antisymm (inquiry_depth n r)
      (Long.le_depth _ _ _ (lower hn _ (inquiry_correct n r)))⟩,
    fun p hc => Long.le_depth _ _ _ (lower hn p hc)⟩

theorem two_disputes : (2 * (0 + 1) + 0, 2 * (1 + 1) + 1, 2 * (2 + 1) + 2, 2 * (3 + 1) + 3) = (2, 5, 8, 11) := rfl

end Lies

section Sample

theorem n_formula : (49 / 25 : ℚ) ^ 2 * (1 / 5) * (4 / 5) / (1 / 10) ^ 2 = 384160 / 6250 ∧
    ⌈(49 / 25 : ℚ) ^ 2 * (1 / 5) * (4 / 5) / (1 / 10) ^ 2⌉ = 62 := by
  constructor
  · norm_num
  · rw [Int.ceil_eq_iff]; norm_num

theorem acceptable_iff (k : ℕ) : |(k : ℚ) / 62 - 1 / 5| ≤ 1 / 10 ↔ 7 ≤ k ∧ k ≤ 18 := by
  rw [abs_le]
  constructor
  · rintro ⟨h1, h2⟩
    have a : (6 : ℚ) < k := by linarith
    have b : (k : ℚ) < 19 := by linarith
    exact ⟨by exact_mod_cast a, by have := (show k < 19 by exact_mod_cast b); omega⟩
  · rintro ⟨h1, h2⟩
    have a : (7 : ℚ) ≤ k := by exact_mod_cast h1
    have b : (k : ℚ) ≤ 18 := by exact_mod_cast h2
    constructor <;> linarith

theorem coverage_nat : ∑ k ∈ Finset.Icc 7 18, Nat.choose 62 k * 4 ^ (62 - k) =
    20499148620146216422390098408635820543049728 := by
  rw [Finset.sum_congr rfl fun k _ => by rw [Nat.choose_eq_descFactorial_div_factorial]]
  decide +kernel

def coverage : ℚ := ∑ k ∈ Finset.Icc 7 18, (Nat.choose 62 k : ℚ) * (1 / 5) ^ k * (4 / 5) ^ (62 - k)

theorem coverage_eq : coverage =
    20499148620146216422390098408635820543049728 / 21684043449710088680149056017398834228515625 := by
  have h5 : (21684043449710088680149056017398834228515625 : ℚ) = 5 ^ 62 := by norm_num
  rw [h5, eq_div_iff (by positivity), coverage, Finset.sum_mul]
  have : ∀ k ∈ Finset.Icc 7 18, (Nat.choose 62 k : ℚ) * (1 / 5) ^ k * (4 / 5) ^ (62 - k) * 5 ^ 62 =
      ((Nat.choose 62 k * 4 ^ (62 - k) : ℕ) : ℚ) := by
    intro k hk
    have hk' : k ≤ 62 := by simp at hk; omega
    have : (5 : ℚ) ^ 62 = 5 ^ k * 5 ^ (62 - k) := by rw [← pow_add]; congr 1; omega
    have e1 : ((1 : ℚ) / 5) ^ k * 5 ^ k = 1 := by rw [← mul_pow]; norm_num
    have e2 : ((4 : ℚ) / 5) ^ (62 - k) * 5 ^ (62 - k) = 4 ^ (62 - k) := by rw [← mul_pow]; norm_num
    rw [this]; push_cast
    calc (Nat.choose 62 k : ℚ) * (1 / 5) ^ k * (4 / 5) ^ (62 - k) * (5 ^ k * 5 ^ (62 - k))
        = (Nat.choose 62 k : ℚ) * (((1 : ℚ) / 5) ^ k * 5 ^ k) * (((4 : ℚ) / 5) ^ (62 - k) * 5 ^ (62 - k)) := by ring
      _ = (Nat.choose 62 k : ℚ) * 4 ^ (62 - k) := by rw [e1, e2]; ring
  rw [Finset.sum_congr rfl this, ← Nat.cast_sum, coverage_nat]; norm_num

theorem coverage_lt : |coverage - 945356371 / 1000000000| < 1 / 2000000000 ∧ coverage < 95 / 100 := by
  rw [coverage_eq]; constructor
  · rw [abs_lt]; constructor <;> norm_num
  · norm_num

end Sample

namespace Provenance

abbrev World := Fin 3

abbrev Origin := Fin 3

abbrev Source := Fin 4

def origin (s : Source) : Origin := if s.val ≤ 1 then 0 else if s.val = 2 then 1 else 2

def honest (w : World) (u2 : Bool) : Bool := (w = 1 && !u2) || (w = 2 && u2)

def available (s : Source) (u2 : Bool) : Bool := !(s = 3 && u2)

def transcript (s : Source) (u2 : Bool) : Bool := u2 && decide (s.val ≤ 1)

def Fits (w : World) (bad : Origin) : Prop :=
  ∀ s u2, available s u2 = true → origin s ≠ bad → transcript s u2 = honest w u2

instance (w : World) (bad : Origin) : Decidable (Fits w bad) := by unfold Fits; infer_instance

theorem common_transcript : Fits 0 0 ∧ Fits 2 1 ∧ ∀ bad, ¬ Fits 1 bad := by decide

end Provenance

end K13Ident

end Lex
