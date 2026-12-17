import Lex.VertexSearch

noncomputable section

open Finset

namespace Lex

namespace BurdenDraw

open VertexSearch

def draw (x : ℝ) : Fin 2 → ℝ := ![1 - x, x]

def two (w₁ w₂ α β : ℝ) : Data (Fin 2) Unit Empty (fun _ => Fin 2) where
  a := fun _ => ![w₁, w₂]
  X := fun _ => ![![-α, 0], ![0, -β]]
  R := fun r => r.elim

variable {w₁ w₂ α β : ℝ}

theorem mem_simplex {p : Fin 2 → ℝ} : p ∈ Simplex (Fin 2) ↔ 0 ≤ p 1 ∧ p 1 ≤ 1 ∧ p = draw (p 1) := by
  constructor
  · rintro ⟨h0, hs⟩
    simp only [Fin.sum_univ_two] at hs
    refine ⟨h0 1, by linarith [h0 0], ?_⟩
    funext j; fin_cases j <;> simp [draw]
    linarith
  · rintro ⟨h0, h1, hp⟩
    rw [hp]
    refine ⟨fun j => ?_, ?_⟩
    · fin_cases j <;> simp [draw] <;> linarith
    · simp [draw, Fin.sum_univ_two]

theorem draw_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : draw x ∈ Simplex (Fin 2) := by
  refine ⟨fun j => ?_, ?_⟩
  · fin_cases j <;> simp [draw] <;> linarith
  · simp [draw, Fin.sum_univ_two]

theorem x0 (p : Fin 2 → ℝ) : (two w₁ w₂ α β).x () 0 p = -α * p 0 := by
  simp [Data.x, two, Fin.sum_univ_two]; ring

theorem x1 (p : Fin 2 → ℝ) : (two w₁ w₂ α β).x () 1 p = -β * p 1 := by
  simp [Data.x, two, Fin.sum_univ_two]; ring

theorem cap_eq (p : Fin 2 → ℝ) (t : ℝ) :
    (two w₁ w₂ α β).cap () p t = w₁ * min (-α * p 0) t + w₂ * min (-β * p 1) t := by
  simp only [Data.cap, Fin.sum_univ_two, x0, x1]
  simp [two]

@[simp] theorem draw0 (x : ℝ) : draw x 0 = 1 - x := rfl
@[simp] theorem draw1 (x : ℝ) : draw x 1 = x := rfl

theorem cap_zero (hα : 0 ≤ α) (hβ : 0 ≤ β) {p : Fin 2 → ℝ} (hp : p ∈ Simplex (Fin 2)) :
    (two w₁ w₂ α β).cap () p 0 = -(w₁ * α) + (w₁ * α - w₂ * β) * p 1 := by
  obtain ⟨h0, h1, he⟩ := mem_simplex.1 hp
  rw [cap_eq, min_eq_left (by rw [he]; simp; nlinarith), min_eq_left (by nlinarith)]
  rw [he]; simp; ring

theorem draw_eq_of {p q : Fin 2 → ℝ} (hp : p ∈ Simplex (Fin 2)) (hq : q ∈ Simplex (Fin 2)) (h : q 1 = p 1) :
    q = p := by
  rw [(mem_simplex.1 hq).2.2, (mem_simplex.1 hp).2.2, h]

theorem not_strict_self (p : Fin 2 → ℝ) : ¬ (two w₁ w₂ α β).Strict () p p := by
  rintro ⟨t, ht⟩; exact lt_irrefl _ ht

theorem star_weak (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (_hα : 0 ≤ α) (_hβ : 0 ≤ β) (hab : 0 < α + β)
    {p : Fin 2 → ℝ} (hp : p ∈ Simplex (Fin 2))
    (htot : (w₁ * α - w₂ * β) * p 1 ≤ (w₁ * α - w₂ * β) * (α / (α + β))) :
    (two w₁ w₂ α β).Weak () (draw (α / (α + β))) p := by
  intro t
  set u := α / (α + β) with hu
  have hm1 : -α * (1 - u) = -(α * β / (α + β)) := by rw [hu]; field_simp; ring
  have hm2 : -β * u = -(α * β / (α + β)) := by rw [hu]; field_simp
  rw [cap_eq, cap_eq]
  simp only [draw0, draw1]
  rw [hm1, hm2]
  obtain ⟨h0, h1, he⟩ := mem_simplex.1 hp
  have e0 : p 0 = 1 - p 1 := by rw [he]; rfl
  rw [e0]
  set m := α * β / (α + β)

  have hT : w₁ * (-α * (1 - p 1)) + w₂ * (-β * p 1) ≤ (w₁ + w₂) * (-m) := by
    have : (w₁ + w₂) * (-m) = w₁ * (-α * (1 - u)) + w₂ * (-β * u) := by rw [hm1, hm2]; ring
    rw [this]; nlinarith
  have a1 := min_le_left (-α * (1 - p 1)) t
  have a2 := min_le_right (-α * (1 - p 1)) t
  have b1 := min_le_left (-β * p 1) t
  have b2 := min_le_right (-β * p 1) t
  rcases le_total (-m) t with h | h
  · rw [min_eq_left h]
    nlinarith [mul_le_mul_of_nonneg_left a1 hw₁.le, mul_le_mul_of_nonneg_left b1 hw₂.le]
  · rw [min_eq_right h]
    nlinarith [mul_le_mul_of_nonneg_left a2 hw₁.le, mul_le_mul_of_nonneg_left b2 hw₂.le]

theorem justified_iff_lt (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hs : w₁ * α < w₂ * β) (p : Fin 2 → ℝ) :
    (two w₁ w₂ α β).Justified {()} p ↔ p ∈ Simplex (Fin 2) ∧ p 1 ≤ α / (α + β) := by
  have hβp : 0 < β := by
    by_contra h; push Not at h
    have : β = 0 := le_antisymm h hβ
    subst this; nlinarith
  have hab : 0 < α + β := by linarith
  have hu0 : 0 ≤ α / (α + β) := div_nonneg hα hab.le
  have hu1 : α / (α + β) ≤ 1 := (div_le_one hab).2 (by linarith)
  constructor
  · rintro ⟨hp, hj⟩
    refine ⟨hp, ?_⟩
    by_contra hgt; push Not at hgt
    apply hj _ (draw_mem hu0 hu1)
    refine ⟨fun m _ => ?_, (), mem_singleton_self _, 0, ?_⟩
    · cases m
      exact star_weak hw₁ hw₂ hα hβ hab hp (by nlinarith)
    · rw [cap_zero hα hβ hp, cap_zero hα hβ (draw_mem hu0 hu1)]
      simp only [draw1]
      nlinarith
  · rintro ⟨hp, hle⟩
    refine ⟨hp, fun q hq ⟨hw, m, _, hstr⟩ => ?_⟩
    obtain ⟨q0, q1, qe⟩ := mem_simplex.1 hq
    obtain ⟨p0, p1, pe⟩ := mem_simplex.1 hp
    have hw0 := hw () (mem_singleton_self _) 0
    rw [cap_zero hα hβ hp, cap_zero hα hβ hq] at hw0
    have hqp : q 1 ≤ p 1 := by nlinarith
    rcases hqp.lt_or_eq with hlt | heq
    ·
      have hα' : 0 < α := by
        by_contra h; push Not at h
        have : α = 0 := le_antisymm h hα
        subst this; simp at hle; linarith
      have hord : -α * (1 - p 1) ≤ -β * p 1 := by
        have : p 1 * (α + β) ≤ α := by rwa [le_div_iff₀ hab] at hle
        nlinarith
      have hw1 := hw () (mem_singleton_self _) (-α * (1 - p 1))
      rw [cap_eq, cap_eq] at hw1
      have ep0 : p 0 = 1 - p 1 := by rw [pe]; rfl
      have eq0 : q 0 = 1 - q 1 := by rw [qe]; rfl
      rw [ep0, eq0, min_self, min_eq_right hord] at hw1
      have c1 : min (-α * (1 - q 1)) (-α * (1 - p 1)) = -α * (1 - q 1) :=
        min_eq_left (by nlinarith)
      have c2 := min_le_right (-β * q 1) (-α * (1 - p 1))
      rw [c1] at hw1
      have c3 : -α * (1 - q 1) < -α * (1 - p 1) := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left c2 hw₂.le, mul_lt_mul_of_pos_left c3 hw₁]
    · cases m
      have := draw_eq_of hp hq heq
      subst this
      exact not_strict_self _ hstr

theorem justified_iff_gt (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hs : w₂ * β < w₁ * α) (p : Fin 2 → ℝ) :
    (two w₁ w₂ α β).Justified {()} p ↔ p ∈ Simplex (Fin 2) ∧ α / (α + β) ≤ p 1 := by
  have hαp : 0 < α := by
    by_contra h; push Not at h
    have : α = 0 := le_antisymm h hα
    subst this; nlinarith
  have hab : 0 < α + β := by linarith
  have hu0 : 0 ≤ α / (α + β) := div_nonneg hα hab.le
  have hu1 : α / (α + β) ≤ 1 := (div_le_one hab).2 (by linarith)
  constructor
  · rintro ⟨hp, hj⟩
    refine ⟨hp, ?_⟩
    by_contra hgt; push Not at hgt
    apply hj _ (draw_mem hu0 hu1)
    refine ⟨fun m _ => ?_, (), mem_singleton_self _, 0, ?_⟩
    · cases m
      exact star_weak hw₁ hw₂ hα hβ hab hp (by nlinarith)
    · rw [cap_zero hα hβ hp, cap_zero hα hβ (draw_mem hu0 hu1)]
      simp only [draw1]
      nlinarith
  · rintro ⟨hp, hle⟩
    refine ⟨hp, fun q hq ⟨hw, m, _, hstr⟩ => ?_⟩
    obtain ⟨q0, q1, qe⟩ := mem_simplex.1 hq
    obtain ⟨p0, p1, pe⟩ := mem_simplex.1 hp
    have hw0 := hw () (mem_singleton_self _) 0
    rw [cap_zero hα hβ hp, cap_zero hα hβ hq] at hw0
    have hqp : p 1 ≤ q 1 := by nlinarith
    rcases hqp.lt_or_eq with hlt | heq
    · have hβ' : 0 < β := by
        by_contra h; push Not at h
        have : β = 0 := le_antisymm h hβ
        subst this
        simp at hle
        rw [div_self hαp.ne'] at hle
        linarith
      have hord : -β * p 1 ≤ -α * (1 - p 1) := by
        have : α ≤ p 1 * (α + β) := by rwa [div_le_iff₀ hab] at hle
        nlinarith
      have hw1 := hw () (mem_singleton_self _) (-β * p 1)
      rw [cap_eq, cap_eq] at hw1
      have ep0 : p 0 = 1 - p 1 := by rw [pe]; rfl
      have eq0 : q 0 = 1 - q 1 := by rw [qe]; rfl
      rw [ep0, eq0, min_self, min_eq_right hord] at hw1
      have c1 : min (-β * q 1) (-β * p 1) = -β * q 1 := min_eq_left (by nlinarith)
      have c2 := min_le_right (-α * (1 - q 1)) (-β * p 1)
      rw [c1] at hw1
      have c3 : -β * q 1 < -β * p 1 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left c2 hw₁.le, mul_lt_mul_of_pos_left c3 hw₂]
    · cases m
      have := draw_eq_of hp hq heq.symm
      subst this
      exact not_strict_self _ hstr

theorem justified_iff_eq (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hab : 0 < α + β)
    (hs : w₁ * α = w₂ * β) (p : Fin 2 → ℝ) :
    (two w₁ w₂ α β).Justified {()} p ↔ p = draw (α / (α + β)) := by
  have hαp : 0 < α := by
    by_contra h; push Not at h
    have : α = 0 := le_antisymm h hα
    subst this
    have : β = 0 := by nlinarith
    linarith
  have hβp : 0 < β := by
    by_contra h; push Not at h
    have : β = 0 := le_antisymm h hβ
    subst this
    nlinarith
  set u := α / (α + β) with hu
  have hu0 : 0 ≤ u := div_nonneg hα hab.le
  have hu1 : u ≤ 1 := (div_le_one hab).2 (by linarith)
  set m := α * β / (α + β) with hmdef
  have hm1 : -α * (1 - u) = -m := by rw [hu, hmdef]; field_simp; ring
  have hm2 : -β * u = -m := by rw [hu, hmdef]; field_simp

  have key : ∀ y : ℝ, -m ≤ -α * (1 - y) → -m ≤ -β * y → y = u := by
    intro y h1 h2
    have e1 : -α * (1 - y) = -m + α * (y - u) := by rw [← hm1]; ring
    have e2 : -β * y = -m - β * (y - u) := by rw [← hm2]; ring
    rw [e1] at h1; rw [e2] at h2
    have : 0 ≤ α * (y - u) := by linarith
    have : β * (y - u) ≤ 0 := by linarith
    have ha : 0 ≤ y - u := by
      by_contra h; push Not at h; nlinarith
    have hb : y - u ≤ 0 := by
      by_contra h; push Not at h; nlinarith
    linarith
  have capstar : (two w₁ w₂ α β).cap () (draw u) (-m) = (w₁ + w₂) * (-m) := by
    rw [cap_eq]; simp only [draw0, draw1]; rw [hm1, hm2, min_self]; ring
  constructor
  · rintro ⟨hp, hj⟩
    by_contra hne
    apply hj _ (draw_mem hu0 hu1)
    obtain ⟨p0, p1, pe⟩ := mem_simplex.1 hp
    have hy : p 1 ≠ u := fun h => hne (by rw [pe, h])
    refine ⟨fun k _ => ?_, (), mem_singleton_self _, -m, ?_⟩
    · cases k
      exact star_weak hw₁ hw₂ hα hβ hab hp (by rw [hs]; simp)
    · rw [capstar, cap_eq]
      have ep0 : p 0 = 1 - p 1 := by rw [pe]; rfl
      rw [ep0]
      have a2 := min_le_right (-α * (1 - p 1)) (-m)
      have b2 := min_le_right (-β * p 1) (-m)
      by_cases h1 : -m ≤ -α * (1 - p 1)
      · have h2 : -β * p 1 < -m := by
          by_contra h2; push Not at h2; exact hy (key _ h1 h2)
        rw [min_eq_left h2.le]
        nlinarith [mul_le_mul_of_nonneg_left a2 hw₁.le]
      · push Not at h1
        rw [min_eq_left h1.le]
        nlinarith [mul_le_mul_of_nonneg_left b2 hw₂.le]
  · intro hp
    have hpS : p ∈ Simplex (Fin 2) := hp ▸ draw_mem hu0 hu1
    refine ⟨hpS, fun q hq ⟨hw, k, _, hstr⟩ => ?_⟩
    cases k
    obtain ⟨q0, q1, qe⟩ := mem_simplex.1 hq
    by_cases hqu : q 1 = u
    · have : q = p := by rw [qe, hqu, hp]
      subst this; exact not_strict_self _ hstr
    · have hwm := hw () (mem_singleton_self _) (-m)
      rw [hp, capstar, cap_eq] at hwm
      have eq0 : q 0 = 1 - q 1 := by rw [qe]; rfl
      rw [eq0] at hwm
      have a2 := min_le_right (-α * (1 - q 1)) (-m)
      have b2 := min_le_right (-β * q 1) (-m)
      by_cases h1 : -m ≤ -α * (1 - q 1)
      · have h2 : -β * q 1 < -m := by
          by_contra h2; push Not at h2; exact hqu (key _ h1 h2)
        rw [min_eq_left h2.le] at hwm
        nlinarith [mul_le_mul_of_nonneg_left a2 hw₁.le]
      · push Not at h1
        rw [min_eq_left h1.le] at hwm
        nlinarith [mul_le_mul_of_nonneg_left b2 hw₂.le]

theorem k48_tie {k : ℝ} (hk : 0 < k) (p : Fin 2 → ℝ) :
    (two 1 1 (1 / 2 * k) ((1 - 1 / 2) * k)).Justified {()} p ↔ p = draw (1 / 2) := by
  rw [justified_iff_eq one_pos one_pos (by positivity) (by positivity) (by linarith) (by ring)]
  have : 1 / 2 * k / (1 / 2 * k + (1 - 1 / 2) * k) = 1 / 2 := by field_simp; ring
  rw [this]

theorem k48_tie_apart {k : ℝ} (hk : 0 < k) (p : Fin 2 → ℝ) :
    (two (1 / 2) (1 - 1 / 2) k k).Justified {()} p ↔ p = draw (1 / 2) := by
  rw [justified_iff_eq (by norm_num) (by norm_num) hk.le hk.le (by linarith) (by ring)]
  have : k / (k + k) = 1 / 2 := by field_simp; ring
  rw [this]

theorem k48_tie_fixed_beaten {k : ℝ} (hk : 0 < k) :
    ¬ (two 1 1 (1 / 2 * k) ((1 - 1 / 2) * k)).Justified {()} (draw 0) ∧
    ¬ (two 1 1 (1 / 2 * k) ((1 - 1 / 2) * k)).Justified {()} (draw 1) := by
  rw [k48_tie hk, k48_tie hk]
  constructor <;> intro h <;> have := congrFun h 1 <;> simp [draw] at this

theorem k48_band (p : Fin 2 → ℝ) :
    (two 1 1 (1 / 5 * 2) ((1 - 1 / 5) * 1)).Justified {()} p ↔ p ∈ Simplex (Fin 2) ∧ p 1 ≤ 1 / 3 := by
  rw [justified_iff_lt one_pos one_pos (by norm_num) (by norm_num) (by norm_num)]
  norm_num

theorem k48_band_apart (p : Fin 2 → ℝ) :
    (two (1 / 5) (1 - 1 / 5) 2 1).Justified {()} p ↔ p ∈ Simplex (Fin 2) ∧ p 1 ≤ 2 / 3 := by
  rw [justified_iff_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

theorem k48_band_fixed :
    (two 1 1 (1 / 5 * 2) ((1 - 1 / 5) * 1)).Justified {()} (draw 0) ∧
    ¬ (two 1 1 (1 / 5 * 2) ((1 - 1 / 5) * 1)).Justified {()} (draw 1) ∧
    (two (1 / 5) (1 - 1 / 5) 2 1).Justified {()} (draw 0) ∧
    ¬ (two (1 / 5) (1 - 1 / 5) 2 1).Justified {()} (draw 1) := by
  refine ⟨(k48_band _).2 ⟨draw_mem le_rfl zero_le_one, by norm_num⟩, fun h => ?_,
    (k48_band_apart _).2 ⟨draw_mem le_rfl zero_le_one, by norm_num⟩, fun h => ?_⟩
  · have := ((k48_band _).1 h).2; simp at this; norm_num at this
  · have := ((k48_band_apart _).1 h).2; simp at this; norm_num at this

section Groups

variable {G : Type*} [Fintype G]

def groups (w Z : G → ℝ) : Data (Fin 2) Unit Empty (fun _ => G × Fin 2) where
  a := fun _ i => w i.1
  X := fun _ i => if i.2 = 0 then ![-Z i.1, 0] else ![0, -(1 - Z i.1)]
  R := fun r => r.elim

theorem pair_lower {z t : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1) :
    min 0 t + min (-1 / 2) t ≤ min (-z / 2) t + min (-(1 - z) / 2) t := by
  rcases le_total 0 t with h | h <;> rcases le_total (-1 / 2) t with h' | h' <;>
    rcases le_total (-z / 2) t with ha | ha <;> rcases le_total (-(1 - z) / 2) t with hb | hb <;>
    simp only [min_eq_left, min_eq_right, ha, hb, h, h'] <;> linarith

theorem fixed_upper {w A : G → ℝ} (hw : ∀ g, 0 ≤ w g) (hA : ∑ g, w g * A g = (∑ g, w g) / 2) (t : ℝ) :
    ∑ g, w g * (min (-A g) t + min 0 t) ≤ (∑ g, w g) * (min (-1 / 2) t + min 0 t) := by
  have s1 : ∑ g, w g * min (-A g) t ≤ (∑ g, w g) * t := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun g _ => by nlinarith [min_le_right (-A g) t, hw g]
  have s2 : ∑ g, w g * min (-A g) t ≤ -((∑ g, w g) / 2) := by
    rw [← hA, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun g _ => by nlinarith [min_le_left (-A g) t, hw g]
  have split : ∑ g, w g * (min (-A g) t + min 0 t) = ∑ g, w g * min (-A g) t + (∑ g, w g) * min 0 t := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun g _ => by ring
  rw [split]
  rcases le_total (-1 / 2) t with h | h
  · rw [min_eq_left h]; linarith
  · rw [min_eq_right h]; linarith

theorem groups_cap (w Z : G → ℝ) (p : Fin 2 → ℝ) (t : ℝ) :
    (groups w Z).cap () p t =
      ∑ g, w g * (min (-Z g * p 0) t + min (-(1 - Z g) * p 1) t) := by
  simp only [Data.cap, Data.x, groups, Fintype.sum_prod_type, Fin.sum_univ_two]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp; ring_nf

variable {w Z : G → ℝ}

theorem half_weak (hw : ∀ g, 0 ≤ w g) (hZ0 : ∀ g, 0 ≤ Z g) (hZ1 : ∀ g, Z g ≤ 1)
    (hmean : ∑ g, w g * Z g = (∑ g, w g) / 2) (t : ℝ) :
    (groups w Z).cap () (draw 0) t ≤ (groups w Z).cap () (draw (1 / 2)) t ∧
    (groups w Z).cap () (draw 1) t ≤ (groups w Z).cap () (draw (1 / 2)) t := by
  have hmean' : ∑ g, w g * (1 - Z g) = (∑ g, w g) / 2 := by
    have : ∑ g, w g * (1 - Z g) = ∑ g, w g - ∑ g, w g * Z g := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun g _ => by ring
    rw [this, hmean]; ring
  have low : (∑ g, w g) * (min (-1 / 2) t + min 0 t) ≤ (groups w Z).cap () (draw (1 / 2)) t := by
    rw [groups_cap, Finset.sum_mul]
    refine Finset.sum_le_sum fun g _ => ?_
    simp only [draw0, draw1]
    have := pair_lower (t := t) (hZ0 g) (hZ1 g)
    have e1 : -Z g * (1 - 1 / 2) = -Z g / 2 := by ring
    have e2 : -(1 - Z g) * (1 / 2) = -(1 - Z g) / 2 := by ring
    rw [e1, e2]; nlinarith [hw g]
  constructor
  · rw [groups_cap]
    simp only [draw0, draw1, sub_zero, mul_one, mul_zero]
    exact (fixed_upper hw hmean t).trans low
  · rw [groups_cap]
    simp only [draw0, draw1, sub_self, mul_one, mul_zero]
    have := fixed_upper hw hmean' t
    have e : ∀ g, w g * (min 0 t + min (-(1 - Z g)) t) = w g * (min (-(1 - Z g)) t + min 0 t) :=
      fun g => by ring
    simp only [e]
    exact this.trans low

theorem fixed_strict {w A : G → ℝ} (hw : ∀ g, 0 < w g) (g₀ : G) (hg : 1 / 2 < A g₀) :
    ∑ g, w g * (min (-A g) (-1 / 2) + min 0 (-1 / 2)) < (∑ g, w g) * (min (-1 / 2) (-1 / 2) + min 0 (-1 / 2)) := by
  have e0 : min (0 : ℝ) (-1 / 2) = -1 / 2 := min_eq_right (by norm_num)
  rw [min_self, e0, Finset.sum_mul]
  refine Finset.sum_lt_sum (fun g _ => ?_) ⟨g₀, mem_univ _, ?_⟩
  · have := min_le_right (-A g) (-1 / 2)
    nlinarith [mul_le_mul_of_nonneg_left this (hw g).le]
  · rw [min_eq_left (by linarith : -A g₀ ≤ -1 / 2)]
    have h' : -A g₀ < -1 / 2 := by linarith
    nlinarith [mul_lt_mul_of_pos_left h' (hw g₀)]

theorem half_beats_C [Nonempty G] (hw : ∀ g, 0 < w g) (hZ0 : ∀ g, 0 ≤ Z g) (hZ1 : ∀ g, Z g ≤ 1)
    (hmean : ∑ g, w g * Z g = (∑ g, w g) / 2) :
    (groups w Z).Beats {()} (draw (1 / 2)) (draw 0) := by
  have hw0 : ∀ g, 0 ≤ w g := fun g => (hw g).le
  refine ⟨fun m _ => fun t => (half_weak hw0 hZ0 hZ1 hmean t).1, (), mem_singleton_self _, ?_⟩
  have low : ∀ t, (∑ g, w g) * (min (-1 / 2) t + min 0 t) ≤ (groups w Z).cap () (draw (1 / 2)) t := by
    intro t
    rw [groups_cap, Finset.sum_mul]
    refine Finset.sum_le_sum fun g _ => ?_
    simp only [draw0, draw1]
    have := pair_lower (t := t) (hZ0 g) (hZ1 g)
    have e1 : -Z g * (1 - 1 / 2) = -Z g / 2 := by ring
    have e2 : -(1 - Z g) * (1 / 2) = -(1 - Z g) / 2 := by ring
    rw [e1, e2]; nlinarith [hw g]
  have capC : ∀ t, (groups w Z).cap () (draw 0) t = ∑ g, w g * (min (-Z g) t + min 0 t) := by
    intro t; rw [groups_cap]; simp only [draw0, draw1, sub_zero, mul_one, mul_zero]
  by_cases hbig : ∃ g, 1 / 2 < Z g
  · obtain ⟨g₀, hg⟩ := hbig
    refine ⟨-1 / 2, ?_⟩
    rw [capC]
    exact (fixed_strict hw g₀ hg).trans_le (low _)
  · push Not at hbig

    have hall : ∀ g, Z g = 1 / 2 := by
      by_contra h; push Not at h
      obtain ⟨g₀, hg₀⟩ := h
      have hlt : Z g₀ < 1 / 2 := lt_of_le_of_ne (hbig g₀) hg₀
      have : ∑ g, w g * Z g < ∑ g, w g * (1 / 2) :=
        Finset.sum_lt_sum (fun g _ => by nlinarith [hbig g, hw g]) ⟨g₀, mem_univ _, by nlinarith [hw g₀]⟩
      rw [← Finset.sum_mul] at this; linarith
    refine ⟨-1 / 4, ?_⟩
    rw [capC, groups_cap]
    simp only [draw0, draw1, hall]
    have hW : 0 < ∑ g, w g := Finset.sum_pos (fun g _ => hw g) univ_nonempty
    have l : ∑ g : G, w g * (min (-(1 / 2 : ℝ)) (-1 / 4) + min 0 (-1 / 4)) = (∑ g, w g) * (-3 / 4) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun g _ => ?_; norm_num
    have r : ∑ g : G, w g * (min (-(1 / 2 : ℝ) * (1 - 1 / 2)) (-1 / 4) + min (-(1 - 1 / 2) * (1 / 2)) (-1 / 4)) =
        (∑ g, w g) * (-1 / 2) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun g _ => ?_; norm_num
    rw [l, r]; nlinarith

theorem half_beats_D [Nonempty G] (hw : ∀ g, 0 < w g) (hZ0 : ∀ g, 0 ≤ Z g) (hZ1 : ∀ g, Z g ≤ 1)
    (hmean : ∑ g, w g * Z g = (∑ g, w g) / 2) :
    (groups w Z).Beats {()} (draw (1 / 2)) (draw 1) := by
  have hw0 : ∀ g, 0 ≤ w g := fun g => (hw g).le
  have hmean' : ∑ g, w g * (1 - Z g) = (∑ g, w g) / 2 := by
    have : ∑ g, w g * (1 - Z g) = ∑ g, w g - ∑ g, w g * Z g := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun g _ => by ring
    rw [this, hmean]; ring

  have capD : ∀ t, (groups w Z).cap () (draw 1) t = (groups w (fun g => 1 - Z g)).cap () (draw 0) t := by
    intro t; rw [groups_cap, groups_cap]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [draw0, draw1]; ring_nf
  have capH : ∀ t, (groups w Z).cap () (draw (1 / 2)) t =
      (groups w (fun g => 1 - Z g)).cap () (draw (1 / 2)) t := by
    intro t; rw [groups_cap, groups_cap]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [draw0, draw1]; ring_nf
  obtain ⟨hW, _, _, ⟨t, ht⟩⟩ := half_beats_C (Z := fun g => 1 - Z g) hw (fun g => by linarith [hZ1 g])
    (fun g => by linarith [hZ0 g]) hmean'
  refine ⟨fun m hm => fun s => ?_, (), mem_singleton_self _, t, ?_⟩
  · rw [capD, capH]; exact hW m hm s
  · rw [capD, capH]; exact ht

end Groups

end BurdenDraw

end Lex
