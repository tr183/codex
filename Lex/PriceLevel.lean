import Lex.LevelRange

namespace Lex.PriceLevel

open AlikeReading (RightsTestR)
open Finset Contract FiniteLots

noncomputable def gain (k y : ℝ) : ℝ := k * (y + y ^ 2 / 2)

def loss (k y : ℝ) : ℝ := k * y ^ 2

theorem cap_curves {A B c y : ℝ} (hB : 0 < B) :
    IsMaxOn (fun p => (p - c) * (B * (A - p))) Set.univ ((A + c) / 2) ∧
      ((A + c) / 2 - c) * (B * (A - (A + c) / 2)) -
        ((A + c) / 2 - y * ((A - c) / 2) - c) * (B * (A - ((A + c) / 2 - y * ((A - c) / 2)))) =
          loss (B * ((A - c) / 2) ^ 2) y ∧
      B * (A - ((A + c) / 2 - y * ((A - c) / 2))) ^ 2 / 2 - B * (A - (A + c) / 2) ^ 2 / 2 =
        gain (B * ((A - c) / 2) ^ 2) y := by
  refine ⟨fun p _ => ?_, by unfold loss; ring, by unfold gain; ring⟩
  show (p - c) * (B * (A - p)) ≤ ((A + c) / 2 - c) * (B * (A - (A + c) / 2))
  nlinarith [mul_nonneg hB.le (sq_nonneg (p - (A + c) / 2))]

theorem wage_curves {V B r y : ℝ} (hB : 0 < B) :
    IsMaxOn (fun w => (V - w) * (B * (w - r))) Set.univ ((V + r) / 2) ∧
      (V - (V + r) / 2) * (B * ((V + r) / 2 - r)) -
        (V - ((V + r) / 2 + y * ((V - r) / 2))) * (B * ((V + r) / 2 + y * ((V - r) / 2) - r)) =
          loss (B * ((V - r) / 2) ^ 2) y ∧
      B * ((V + r) / 2 + y * ((V - r) / 2) - r) ^ 2 / 2 - B * ((V + r) / 2 - r) ^ 2 / 2 =
        gain (B * ((V - r) / 2) ^ 2) y := by
  refine ⟨fun w _ => ?_, by unfold loss; ring, by unfold gain; ring⟩
  show (V - w) * (B * (w - r)) ≤ (V - (V + r) / 2) * (B * ((V + r) / 2 - r))
  nlinarith [mul_nonneg hB.le (sq_nonneg (w - (V + r) / 2))]

theorem total_rises {k y y' : ℝ} (hk : 0 < k) (h : y < y') (h1 : y' ≤ 1) :
    gain k y - loss k y < gain k y' - loss k y' := by
  unfold gain loss
  nlinarith [mul_pos (mul_pos hk (sub_pos.2 h)) (by linarith : 0 < 1 - (y + y') / 2)]

section Levels

variable {n₁ n₂ u v k lam y y' s : ℝ}

noncomputable def up (n₁ u k y : ℝ) : ℝ := u + gain k y / n₁
noncomputable def dn (n₂ v k y : ℝ) : ℝ := v - loss k y / n₂

noncomputable def levU (n₁ u k lam y s : ℝ) : ℝ := up n₁ u k y + min s (lam * s) / n₁
noncomputable def levD (n₂ v k lam y s : ℝ) : ℝ := dn n₂ v k y - max (lam * s) s / n₂

noncomputable def E₁ (n₁ n₂ u v k lam y : ℝ) : ℝ :=
  (lam * n₁ * up n₁ u k y + n₂ * dn n₂ v k y) / (lam * n₁ + n₂)
noncomputable def E₂ (n₁ n₂ u v k lam y : ℝ) : ℝ :=
  (n₁ * up n₁ u k y + lam * n₂ * dn n₂ v k y) / (n₁ + lam * n₂)

noncomputable def reach (n₁ n₂ u v k lam y : ℝ) : ℝ := min (E₁ n₁ n₂ u v k lam y) (E₂ n₁ n₂ u v k lam y)

variable (h₁ : 0 < n₁) (h₂ : 0 < n₂) (hl : 1 < lam)
include h₁ h₂ hl

theorem e_le_iff : (E₁ n₁ n₂ u v k lam y ≤ E₂ n₁ n₂ u v k lam y ↔ up n₁ u k y ≤ dn n₂ v k y) ∧
    (E₂ n₁ n₂ u v k lam y ≤ E₁ n₁ n₂ u v k lam y ↔ dn n₂ v k y ≤ up n₁ u k y) := by
  have hl0 : 0 < lam := by linarith
  have d1 : 0 < lam * n₁ + n₂ := by positivity
  have d2 : 0 < n₁ + lam * n₂ := by positivity
  have hc : 0 < (lam ^ 2 - 1) * (n₁ * n₂) := by
    have : 0 < lam ^ 2 - 1 := by nlinarith
    positivity
  unfold E₁ E₂
  rw [div_le_div_iff₀ d1 d2, div_le_div_iff₀ d2 d1]
  constructor <;> constructor <;> intro h <;> nlinarith

theorem bounds (y s : ℝ) :
    lam * n₁ * levU n₁ u k lam y s + n₂ * levD n₂ v k lam y s ≤ (lam * n₁ + n₂) * E₁ n₁ n₂ u v k lam y ∧
      n₁ * levU n₁ u k lam y s + lam * n₂ * levD n₂ v k lam y s ≤ (n₁ + lam * n₂) * E₂ n₁ n₂ u v k lam y := by
  have hl0 : 0 < lam := by linarith
  have e1 : (lam * n₁ + n₂) * E₁ n₁ n₂ u v k lam y = lam * n₁ * up n₁ u k y + n₂ * dn n₂ v k y := by
    unfold E₁; field_simp
  have e2 : (n₁ + lam * n₂) * E₂ n₁ n₂ u v k lam y = n₁ * up n₁ u k y + lam * n₂ * dn n₂ v k y := by
    unfold E₂; field_simp
  have e3 : n₁ * levU n₁ u k lam y s = n₁ * up n₁ u k y + min s (lam * s) := by unfold levU; field_simp
  have e4 : n₂ * levD n₂ v k lam y s = n₂ * dn n₂ v k y - max (lam * s) s := by unfold levD; field_simp
  rw [e1, e2]
  rcases le_total 0 s with hs | hs
  · have hm : s ≤ lam * s := by nlinarith
    rw [min_eq_left hm] at e3; rw [max_eq_left hm] at e4
    constructor <;> nlinarith
  · have hm : lam * s ≤ s := by nlinarith
    rw [min_eq_right hm] at e3; rw [max_eq_right hm] at e4
    constructor <;> nlinarith

theorem lower_le_reach (y s : ℝ) : min (levU n₁ u k lam y s) (levD n₂ v k lam y s) ≤ reach n₁ n₂ u v k lam y := by
  have hl0 : 0 < lam := by linarith
  obtain ⟨b1, b2⟩ := bounds (u := u) (v := v) (k := k) h₁ h₂ hl y s
  have m1 := min_le_left (levU n₁ u k lam y s) (levD n₂ v k lam y s)
  have m2 := min_le_right (levU n₁ u k lam y s) (levD n₂ v k lam y s)
  refine le_min ?_ ?_
  · refine le_of_mul_le_mul_left (le_trans ?_ b1) (by positivity : 0 < lam * n₁ + n₂)
    nlinarith [mul_le_mul_of_nonneg_left m1 (by positivity : 0 ≤ lam * n₁), mul_le_mul_of_nonneg_left m2 h₂.le]
  · refine le_of_mul_le_mul_left (le_trans ?_ b2) (by positivity : 0 < n₁ + lam * n₂)
    nlinarith [mul_le_mul_of_nonneg_left m1 h₁.le, mul_le_mul_of_nonneg_left m2 (by positivity : 0 ≤ lam * n₂)]

theorem leveled (h : reach n₁ n₂ u v k lam y ≤ min (levU n₁ u k lam y s) (levD n₂ v k lam y s)) :
    levU n₁ u k lam y s = reach n₁ n₂ u v k lam y ∧ levD n₂ v k lam y s = reach n₁ n₂ u v k lam y := by
  have hl0 : 0 < lam := by linarith
  obtain ⟨b1, b2⟩ := bounds (u := u) (v := v) (k := k) h₁ h₂ hl y s
  obtain ⟨m1, m2⟩ := le_min_iff.1 h
  have p1 : 0 < lam * n₁ := by positivity
  have p2 : 0 < lam * n₂ := by positivity
  rcases min_cases (E₁ n₁ n₂ u v k lam y) (E₂ n₁ n₂ u v k lam y) with ⟨e, -⟩ | ⟨e, -⟩
  · have e' : reach n₁ n₂ u v k lam y = E₁ n₁ n₂ u v k lam y := e
    rw [← e'] at b1
    constructor <;> refine le_antisymm (not_lt.1 fun hc => ?_) (by assumption)
    · nlinarith [mul_pos p1 (sub_pos.2 hc), mul_nonneg h₂.le (sub_nonneg.2 m2)]
    · nlinarith [mul_pos h₂ (sub_pos.2 hc), mul_nonneg p1.le (sub_nonneg.2 m1)]
  · have e' : reach n₁ n₂ u v k lam y = E₂ n₁ n₂ u v k lam y := e
    rw [← e'] at b2
    constructor <;> refine le_antisymm (not_lt.1 fun hc => ?_) (by assumption)
    · nlinarith [mul_pos h₁ (sub_pos.2 hc), mul_nonneg p2.le (sub_nonneg.2 m2)]
    · nlinarith [mul_pos p2 (sub_pos.2 hc), mul_nonneg h₁.le (sub_nonneg.2 m1)]

omit h₂ in

theorem levU_inj {s s' : ℝ} (h : levU n₁ u k lam y s = levU n₁ u k lam y s') : s = s' := by
  have hl0 : 0 < lam := by linarith
  have h' : min s (lam * s) = min s' (lam * s') := by
    unfold levU at h
    have := add_left_cancel h
    rwa [div_left_inj₀ h₁.ne'] at this
  rcases le_total 0 s with a | a <;> rcases le_total 0 s' with b | b
  · rwa [min_eq_left (by nlinarith), min_eq_left (by nlinarith)] at h'
  · rw [min_eq_left (by nlinarith), min_eq_right (by nlinarith)] at h'; nlinarith
  · rw [min_eq_right (by nlinarith), min_eq_left (by nlinarith)] at h'; nlinarith
  · rw [min_eq_right (by nlinarith), min_eq_right (by nlinarith)] at h'; exact mul_left_cancel₀ hl0.ne' h'

theorem level_exists (y : ℝ) : ∃ s, levU n₁ u k lam y s = reach n₁ n₂ u v k lam y ∧
    levD n₂ v k lam y s = reach n₁ n₂ u v k lam y := by
  have hl0 : 0 < lam := by linarith
  obtain ⟨i1, i2⟩ := e_le_iff (u := u) (v := v) (k := k) (y := y) h₁ h₂ hl
  rcases le_total (up n₁ u k y) (dn n₂ v k y) with h | h
  · refine ⟨n₁ * n₂ * (dn n₂ v k y - up n₁ u k y) / (lam * n₁ + n₂), ?_⟩
    have hs : 0 ≤ n₁ * n₂ * (dn n₂ v k y - up n₁ u k y) / (lam * n₁ + n₂) :=
      div_nonneg (mul_nonneg (by positivity) (sub_nonneg.2 h)) (by positivity)
    have hm := le_mul_of_one_le_left hs hl.le
    unfold levU levD reach
    rw [min_eq_left (i1.2 h), min_eq_left hm, max_eq_left hm]; unfold E₁
    constructor <;> field_simp <;> ring
  · refine ⟨-(n₁ * n₂ * (up n₁ u k y - dn n₂ v k y) / (n₁ + lam * n₂)), ?_⟩
    have hs : 0 ≤ n₁ * n₂ * (up n₁ u k y - dn n₂ v k y) / (n₁ + lam * n₂) :=
      div_nonneg (mul_nonneg (by positivity) (sub_nonneg.2 h)) (by positivity)
    have hm : lam * -(n₁ * n₂ * (up n₁ u k y - dn n₂ v k y) / (n₁ + lam * n₂)) ≤
        -(n₁ * n₂ * (up n₁ u k y - dn n₂ v k y) / (n₁ + lam * n₂)) := by
      have := le_mul_of_one_le_left hs hl.le; linarith
    unfold levU levD reach
    rw [min_eq_right (i2.2 h), min_eq_right hm, max_eq_right hm]; unfold E₂
    constructor <;> field_simp <;> ring

theorem e₁_lt (hk : 0 < k) (h0 : 0 ≤ y) (h : y < y') (h1 : y' ≤ 1) :
    E₁ n₁ n₂ u v k lam y < E₁ n₁ n₂ u v k lam y' := by
  have hl0 : 0 < lam := by linarith
  have e : ∀ y, lam * n₁ * up n₁ u k y + n₂ * dn n₂ v k y = lam * n₁ * u + n₂ * v + k * (lam * (y + y ^ 2 / 2) - y ^ 2) := by
    intro y; unfold up dn gain loss; field_simp; ring
  unfold E₁
  rw [e, e]
  refine div_lt_div_of_pos_right ?_ (by positivity)
  have : 0 < lam * (1 + (y + y') / 2) - (y + y') := by nlinarith
  nlinarith [mul_pos (mul_pos hk (sub_pos.2 h)) this]

theorem e₂_lt (hk : 0 < k) (h : (y < y' ∧ y' ≤ 1 / (2 * lam - 1)) ∨ (y' < y ∧ 1 / (2 * lam - 1) ≤ y')) :
    E₂ n₁ n₂ u v k lam y < E₂ n₁ n₂ u v k lam y' := by
  have hl0 : 0 < lam := by linarith
  have hd : 0 < 2 * lam - 1 := by linarith
  have e : ∀ y, n₁ * up n₁ u k y + lam * n₂ * dn n₂ v k y = n₁ * u + lam * n₂ * v + k * (y + y ^ 2 / 2 - lam * y ^ 2) := by
    intro y; unfold up dn gain loss; field_simp; ring
  unfold E₂
  rw [e, e]
  refine div_lt_div_of_pos_right ?_ (by positivity)
  rw [le_div_iff₀ hd, div_le_iff₀ hd] at h
  rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
  · have : 0 < 1 - (lam - 1 / 2) * (y + y') := by nlinarith
    nlinarith [mul_pos (mul_pos hk (sub_pos.2 h)) this]
  · have : 0 < (lam - 1 / 2) * (y + y') - 1 := by nlinarith
    nlinarith [mul_pos (mul_pos hk (sub_pos.2 h)) this]

def Best (n₁ n₂ u v k lam y : ℝ) : Prop :=
  (y = 1 ∧ up n₁ u k 1 ≤ dn n₂ v k 1) ∨
    (y = 1 / (2 * lam - 1) ∧ dn n₂ v k (1 / (2 * lam - 1)) ≤ up n₁ u k (1 / (2 * lam - 1))) ∨
    (1 / (2 * lam - 1) ≤ y ∧ y ≤ 1 ∧ up n₁ u k y = dn n₂ v k y)

omit h₁ h₂ in
theorem half_lt : 0 < 1 / (2 * lam - 1) ∧ 1 / (2 * lam - 1) < 1 := by
  have hd : 0 < 2 * lam - 1 := by linarith
  exact ⟨by positivity, (div_lt_one hd).2 (by linarith)⟩

omit h₁ h₂ in
theorem best_mem (h : Best n₁ n₂ u v k lam y) : y ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨a, b⟩ := half_lt hl
  rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨h, h', -⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨a.le, b.le⟩
  · exact ⟨a.le.trans h, h'⟩

theorem reach_lt (hk : 0 < k) (h : Best n₁ n₂ u v k lam y) (hy' : y' ∈ Set.Icc (0 : ℝ) 1) (hne : y' ≠ y) :
    reach n₁ n₂ u v k lam y' < reach n₁ n₂ u v k lam y := by
  have hi := fun y => e_le_iff (u := u) (v := v) (k := k) (y := y) h₁ h₂ hl
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨h, h', he⟩
  · unfold reach; rw [min_eq_left ((hi 1).1.2 h)]
    exact (min_le_left _ _).trans_lt (e₁_lt h₁ h₂ hl hk hy'.1 (lt_of_le_of_ne hy'.2 hne) le_rfl)
  · unfold reach; rw [min_eq_right ((hi _).2.2 h)]
    refine (min_le_right _ _).trans_lt (e₂_lt h₁ h₂ hl hk ?_)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact Or.inl ⟨hlt, le_rfl⟩
    · exact Or.inr ⟨hlt, le_rfl⟩
  · have e : E₁ n₁ n₂ u v k lam y = E₂ n₁ n₂ u v k lam y := le_antisymm ((hi y).1.2 he.le) ((hi y).2.2 he.ge)
    unfold reach
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · rw [← e, min_self]; exact (min_le_left _ _).trans_lt (e₁_lt h₁ h₂ hl hk hy'.1 hlt h')
    · rw [e, min_self]; exact (min_le_right _ _).trans_lt (e₂_lt h₁ h₂ hl hk (Or.inr ⟨hlt, h⟩))

omit h₁ h₂ in

theorem best_exists : ∃ y, Best n₁ n₂ u v k lam y := by
  by_cases h1 : up n₁ u k 1 ≤ dn n₂ v k 1
  · exact ⟨1, Or.inl ⟨rfl, h1⟩⟩
  by_cases h2 : dn n₂ v k (1 / (2 * lam - 1)) ≤ up n₁ u k (1 / (2 * lam - 1))
  · exact ⟨_, Or.inr (Or.inl ⟨rfl, h2⟩)⟩
  have hc : Continuous fun y => up n₁ u k y - dn n₂ v k y := by unfold up dn gain loss; fun_prop
  obtain ⟨y, hy, he⟩ := intermediate_value_Icc (half_lt hl).2.le hc.continuousOn
    (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨by linarith, by linarith⟩)
  exact ⟨y, Or.inr (Or.inr ⟨hy.1, hy.2, by linarith [show up n₁ u k y - dn n₂ v k y = 0 from he]⟩)⟩

end Levels

section InContract

variable {W : World} {C : Contract W}

theorem only_one_meets {S : Set C.Law} {l₀ : C.Law} {t : ℝ} {compt : C.State → W.Being → Prop}
    {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ} (h₀ : l₀ ∈ S) (hf₀ : l₀ ∈ C.feasible) (ht : Floor C t l₀)
    (hu : ∀ l ∈ S, Floor C t l → l = l₀)
    (hs : ∀ a ∈ {l | C.JustifiedWithin S l}, ∀ b ∈ {l | C.JustifiedWithin S l},
      (SufferingTest C A {l | C.JustifiedWithin S l} a ↔ SufferingTest C A {l | C.JustifiedWithin S l} b))
    (hf : ∀ a ∈ {l | C.JustifiedWithin S l}, ∀ b ∈ {l | C.JustifiedWithin S l},
      (FreedomTest C compt a ↔ FreedomTest C compt b))
    (hr : ∀ a ∈ {l | C.JustifiedWithin S l}, ∀ b ∈ {l | C.JustifiedWithin S l},
      (RightsTestR C A a ↔ RightsTestR C A b)) :
    C.JustifiedWithin S l₀ ∧ OrderOfDecision C A {l | C.JustifiedWithin S l} compt t = {l₀} := by
  have hj : C.JustifiedWithin S l₀ := by
    refine ⟨hf₀, h₀, fun l' _ hl' hs' => ?_⟩
    by_cases hfl : Floor C t l'
    · rw [hu l' hl' hfl] at hs'; exact superior_irrefl _ hs'
    · unfold Floor at hfl; push Not at hfl
      obtain ⟨s, b, hb⟩ := hfl
      refine not_prefers_of_cap (l := l₀) (l' := l') t (fun s b => ?_) ⟨s, b, ?_⟩ hs'.1
      · rw [min_eq_right (ht s b)]; exact min_le_right _ _
      · rw [min_eq_right (ht s b)]; exact (min_le_left _ _).trans_lt hb
  refine ⟨hj, ?_⟩
  rw [MenuModels.menu_floor_only hs hf hr]
  ext l
  constructor
  · rintro ⟨h1, h2 | h2⟩
    · exact hu l h1.2.1 h2
    · exact absurd ht (h2 l₀ hj)
  · intro h; rw [Set.mem_singleton_iff.1 h]; exact ⟨hj, Or.inl ht⟩

variable {n₁ n₂ u v k lam y s M : ℝ} {law : ℝ × ℝ → C.Law} {S : Set (ℝ × ℝ)}

structure Market (C : Contract W) (law : ℝ × ℝ → C.Law) (S : Set (ℝ × ℝ)) (n₁ n₂ u v k lam M : ℝ) : Prop where
  h₁ : 0 < n₁
  h₂ : 0 < n₂
  hk : 0 < k
  hl : 1 < lam
  range : ∀ z ∈ S, z.1 ∈ Set.Icc (0 : ℝ) 1
  feasible : ∀ z ∈ S, law z ∈ C.feasible
  floor : ∀ z ∈ S, ∀ t, Floor C t (law z) ↔ t ≤ min (min (levU n₁ u k lam z.1 z.2) (levD n₂ v k lam z.1 z.2)) M

variable (K : Market C law S n₁ n₂ u v k lam M)
include K

theorem kept_alone {compt : C.State → W.Being → Prop} {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ}
    (hb : Best n₁ n₂ u v k lam y) (hs : levU n₁ u k lam y s = reach n₁ n₂ u v k lam y)
    (hs' : levD n₂ v k lam y s = reach n₁ n₂ u v k lam y) (hz : (y, s) ∈ S) (hM : reach n₁ n₂ u v k lam y ≤ M)
    (ts : ∀ a ∈ {l | C.JustifiedWithin (law '' S) l}, ∀ b ∈ {l | C.JustifiedWithin (law '' S) l},
      (SufferingTest C A {l | C.JustifiedWithin (law '' S) l} a ↔
        SufferingTest C A {l | C.JustifiedWithin (law '' S) l} b))
    (tf : ∀ a ∈ {l | C.JustifiedWithin (law '' S) l}, ∀ b ∈ {l | C.JustifiedWithin (law '' S) l},
      (FreedomTest C compt a ↔ FreedomTest C compt b))
    (tr : ∀ a ∈ {l | C.JustifiedWithin (law '' S) l}, ∀ b ∈ {l | C.JustifiedWithin (law '' S) l},
      (RightsTestR C A a ↔ RightsTestR C A b)) :
    C.JustifiedWithin (law '' S) (law (y, s)) ∧
      Sustainable.SustainableOn C (law '' S) (reach n₁ n₂ u v k lam y) ∧
      OrderOfDecision C A {l | C.JustifiedWithin (law '' S) l} compt (reach n₁ n₂ u v k lam y) = {law (y, s)} := by
  have h1 := K.h₁; have h2 := K.h₂; have hl := K.hl
  have top : ∀ z ∈ S, min (levU n₁ u k lam z.1 z.2) (levD n₂ v k lam z.1 z.2) ≤ reach n₁ n₂ u v k lam y := by
    intro z hz'
    refine (lower_le_reach h1 h2 hl z.1 z.2).trans ?_
    rcases eq_or_ne z.1 y with e | e
    · rw [e]
    · exact (reach_lt h1 h2 hl K.hk hb (K.range z hz') e).le
  have ht : Floor C (reach n₁ n₂ u v k lam y) (law (y, s)) := (K.floor _ hz _).2 (by
    show _ ≤ min (min (levU n₁ u k lam y s) (levD n₂ v k lam y s)) M
    rw [hs, hs', min_self]; exact le_min le_rfl hM)
  obtain ⟨j1, j2⟩ := only_one_meets (compt := compt) (A := A) (S := law '' S) (l₀ := law (y, s)) ⟨_, hz, rfl⟩
    (K.feasible _ hz) ht (by
    rintro _ ⟨z, hz', rfl⟩ h
    have h3 := ((K.floor z hz' _).1 h).trans (min_le_left _ _)
    have e : z.1 = y := by
      by_contra hne
      exact absurd (h3.trans (lower_le_reach h1 h2 hl z.1 z.2)) (not_le.2 (reach_lt h1 h2 hl K.hk hb (K.range z hz') hne))
    rw [← e] at h3 hs
    have h4 := levU_inj h1 hl ((leveled h1 h2 hl h3).1.trans hs.symm)
    exact congrArg law (Prod.ext e h4)) ts tf tr
  refine ⟨j1, ⟨⟨_, ⟨_, hz, rfl⟩, ht⟩, ?_⟩, j2⟩
  rintro _ ⟨z, hz', rfl⟩ t' h
  exact (((K.floor z hz' t').1 h).trans (min_le_left _ _)).trans (top z hz')

omit K

theorem no_transfer_shape {l : ℝ} (h₁ : 0 < n₁) (h₂ : 0 < n₂) (hk : 0 < k) (hlm : l ∈ Set.Icc (0 : ℝ) 1)
    (hr : ∀ y ∈ Set.Icc (0 : ℝ) 1, l < y → dn n₂ v k l ≤ up n₁ u k l)
    (hle : ∀ y ∈ Set.Icc (0 : ℝ) 1, y < l → up n₁ u k l ≤ dn n₂ v k l) :
    LevelRange.Shape (Set.Icc 0 1) n₂ n₁ (dn n₂ v k) (up n₁ u k) 1 l := by
  have tot : ∀ y, n₂ * dn n₂ v k y + n₁ * up n₁ u k y = n₂ * v + n₁ * u + (gain k y - loss k y) := by
    intro y; unfold up dn; field_simp; ring
  refine ⟨h₂, h₁, ⟨zero_le_one, le_rfl⟩, hlm, fun y hy y' _ h => ?_, fun y hy y' _ h => ?_, fun y _ y' hy' h _ => ?_,
    fun y _ y' hy' h h' => absurd (h'.trans_lt h) (not_lt.2 hy'.2), hr, hle⟩
  · unfold dn
    refine sub_lt_sub_left (div_lt_div_of_pos_right ?_ h₂) v
    unfold loss; nlinarith [mul_pos hk (by nlinarith [hy.1] : 0 < y' ^ 2 - y ^ 2)]
  · unfold up
    have hd : gain k y / n₁ < gain k y' / n₁ := by
      refine div_lt_div_of_pos_right ?_ h₁
      unfold gain
      nlinarith [mul_pos hk (by nlinarith [hy.1] : 0 < y' ^ 2 - y ^ 2), mul_pos hk (sub_pos.2 h)]
    linarith
  · rw [tot, tot]; linarith [total_rises hk h hy'.2]

theorem no_transfer_iff {law : ℝ → C.Law} {l : ℝ} (h₁ : 0 < n₁) (h₂ : 0 < n₂) (hk : 0 < k)
    (hf : ∀ y ∈ Set.Icc (0 : ℝ) 1, law y ∈ C.feasible)
    (hg : ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ y' ∈ Set.Icc (0 : ℝ) 1, OnLots C (C.welfare (law y)) (C.welfare (law y')) univ
      ![n₂, n₁] (LevelRange.lev (dn n₂ v k) (up n₁ u k) y) (LevelRange.lev (dn n₂ v k) (up n₁ u k) y'))
    (hlm : l ∈ Set.Icc (0 : ℝ) 1) (hr : ∀ y ∈ Set.Icc (0 : ℝ) 1, l < y → dn n₂ v k l ≤ up n₁ u k l)
    (hle : ∀ y ∈ Set.Icc (0 : ℝ) 1, y < l → up n₁ u k l ≤ dn n₂ v k l) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    C.JustifiedWithin (law '' Set.Icc 0 1) (law y) ↔ l ≤ y := by
  rw [LevelRange.justified_iff ⟨no_transfer_shape h₁ h₂ hk hlm hr hle, hf, hg⟩ hy, min_eq_right hlm.2,
    max_eq_left hlm.2]
  exact and_iff_left hy.2

theorem no_transfer_alone {law : ℝ → C.Law} (h₁ : 0 < n₁) (h₂ : 0 < n₂) (hk : 0 < k)
    (hf : ∀ y ∈ Set.Icc (0 : ℝ) 1, law y ∈ C.feasible)
    (hg : ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ y' ∈ Set.Icc (0 : ℝ) 1, OnLots C (C.welfare (law y)) (C.welfare (law y')) univ
      ![n₂, n₁] (LevelRange.lev (dn n₂ v k) (up n₁ u k) y) (LevelRange.lev (dn n₂ v k) (up n₁ u k) y'))
    (h : up n₁ u k 1 ≤ dn n₂ v k 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    C.JustifiedWithin (law '' Set.Icc 0 1) (law y) ↔ y = 1 := by
  rw [no_transfer_iff h₁ h₂ hk hf hg ⟨zero_le_one, le_rfl⟩ (fun _ hy' h' => absurd hy'.2 (not_le.2 h')) (fun _ _ _ => h) hy]
  exact ⟨fun h' => le_antisymm hy.2 h', fun h' => h'.ge⟩

end InContract

namespace Example

open Checks.TwoOffices (world)

noncomputable def wM (z : ℝ × ℝ) (_ : Fin 3) (b : Fin 5) : ℝ :=
  if b = 0 then levU 3 3 3 4 z.1 z.2 else if b = 1 then levD 3 2 3 4 z.1 z.2 else 3

noncomputable abbrev cM : Contract world := SmallTable.mk wM

def Sm : Set (ℝ × ℝ) := {z | z.1 ∈ Set.Icc (0 : ℝ) 1 ∧ 0 ≤ levU 3 3 3 4 z.1 z.2 ∧ 0 ≤ levD 3 2 3 4 z.1 z.2}

theorem best_seventh : Best 3 3 3 2 3 4 (1 / 7) := by
  refine Or.inr (Or.inl ⟨by norm_num, ?_⟩)
  unfold up dn gain loss; norm_num

theorem reach_seventh : reach 3 3 3 2 3 4 (1 / 7) = 31 / 14 := by
  unfold reach E₁ E₂ up dn gain loss; norm_num

theorem seventh_alone : ∃ s, cM.JustifiedWithin Sm ((1 / 7 : ℝ), s) ∧
    Sustainable.SustainableOn cM Sm (31 / 14) ∧
    OrderOfDecision cM id {l | cM.JustifiedWithin Sm l} (fun _ _ => True) (31 / 14) = {((1 / 7 : ℝ), s)} := by
  obtain ⟨s, h1, h2⟩ := level_exists (n₁ := 3) (n₂ := 3) (u := 3) (v := 2) (k := 3) (lam := 4) (by norm_num) (by norm_num)
    (by norm_num) (1 / 7)
  have hfl : ∀ z ∈ Sm, ∀ t, Floor cM t z ↔ t ≤ min (min (levU 3 3 3 4 z.1 z.2) (levD 3 2 3 4 z.1 z.2)) 3 := by
    intro z _ t
    constructor
    · intro h
      have a0 : t ≤ wM z 0 0 := h (0 : Fin 3) (0 : Fin 5)
      have a1 : t ≤ wM z 0 1 := h (0 : Fin 3) (1 : Fin 5)
      have a2 : t ≤ wM z 0 2 := h (0 : Fin 3) (2 : Fin 5)
      exact le_min (le_min (by simpa [wM] using a0) (by simpa [wM] using a1)) (by simpa [wM] using a2)
    · intro h s b
      obtain ⟨h', h3⟩ := le_min_iff.1 h
      obtain ⟨h4, h5⟩ := le_min_iff.1 h'
      show t ≤ wM z s b
      unfold wM; split_ifs <;> assumption
  have K : Market cM (fun z => z) Sm 3 3 3 2 3 4 3 :=
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, fun z h => h.1, fun _ _ => Set.mem_univ _, hfl⟩
  have hS : ((fun z => z : ℝ × ℝ → cM.Law) '' Sm) = Sm := Set.image_id' _
  have h0 : ∀ a ∈ {l | cM.JustifiedWithin Sm l}, ∀ b ∈ {l | cM.JustifiedWithin Sm l}, negS cM a = negS cM b := by
    have key : ∀ a ∈ {l | cM.JustifiedWithin Sm l}, negS cM a = fun _ _ => 0 := fun a ha =>
      SmallTable.negS_zero fun s b => by
        obtain ⟨-, h3, h4⟩ := ha.2.1
        unfold wM; split_ifs
        · exact h3
        · exact h4
        · norm_num
    intro a ha b hb; rw [key a ha, key b hb]
  have hz : ((1 / 7 : ℝ), s) ∈ Sm := by
    refine ⟨⟨by norm_num, by norm_num⟩, ?_, ?_⟩
    · show 0 ≤ levU 3 3 3 4 (1 / 7) s; rw [h1, reach_seventh]; norm_num
    · show 0 ≤ levD 3 2 3 4 (1 / 7) s; rw [h2, reach_seventh]; norm_num
  have := kept_alone (compt := fun _ _ => True) (A := id) K best_seventh h1 h2 hz (by rw [reach_seventh]; norm_num)
  rw [hS, reach_seventh] at this
  exact ⟨s, this (fun a ha b hb => iff_of_true (MenuModels.suff_const h0 ha) (MenuModels.suff_const h0 hb))
    (fun a _ b _ => iff_of_true (freedomTest_of_free _ fun _ _ => trivial) (freedomTest_of_free _ fun _ _ => trivial))
    (fun a _ b _ => iff_of_true (SmallTable.rights a) (SmallTable.rights b))⟩

end Example

end Lex.PriceLevel
