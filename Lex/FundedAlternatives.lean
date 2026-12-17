import Lex.Synthesis

namespace Lex.FundedAlternatives

open Lex.Synthesis

noncomputable section

def wt (w : ℝ) : Fin 2 → ℝ := ![1, w]

def pr (a b : ℝ) : Fin 2 → ℝ := ![a, b]

theorem val_pr (w : ℝ) (u : ℝ → ℝ) (a b : ℝ) : val (wt w) u (pr a b) = u a + w * u b := by
  simp [val, wt, pr, Fin.sum_univ_two]

theorem wt_nonneg {w : ℝ} (hw : 0 ≤ w) : ∀ i, 0 ≤ wt w i := by
  intro i; fin_cases i <;> simp [wt, hw]

theorem unit_unbeaten {w P D A V x y : ℝ} (hw : 0 < w) (hA : 0 < A) (hV : 0 < V) (hVw : V < w * A)
    (hAV : A + V ≤ D) (hcone : A * x ≤ V * y) :
    ¬ Beats (wt w) (pr (P + x) (P + D - y)) (pr (P + V) (P + D - A)) := by
  rintro ⟨hW, u, -, hlt⟩
  have hcap := hW _ (chooser_min (P + V))
  have hid := hW _ chooser_id
  simp only [val_pr, id_eq] at hcap hid
  rw [min_self, min_eq_right (show P + V ≤ P + D - A by linarith)] at hcap
  have m2 : min (P + D - y) (P + V) ≤ P + V := min_le_right _ _
  have hm2 := mul_le_mul_of_nonneg_left m2 hw.le
  have hx1 : P + V ≤ min (P + x) (P + V) := by linarith
  have hx : V ≤ x := by have := hx1.trans (min_le_left _ _); linarith
  have hy : A ≤ y := by
    by_contra h
    push Not at h
    nlinarith [mul_pos hV (sub_pos.2 h), mul_nonneg hA.le (sub_nonneg.2 hx)]
  have hy' : y ≤ A := by
    by_contra h
    push Not at h
    have h1 : w * (y - A) ≤ x - V := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hA.le
    nlinarith [mul_pos (sub_pos.2 h) (sub_pos.2 hVw)]
  have hyA : y = A := le_antisymm hy' hy
  have hxV : x = V := by
    refine le_antisymm ?_ hx
    rw [hyA] at hcone
    nlinarith
  rw [hyA, hxV] at hlt
  exact lt_irrefl _ hlt

theorem return_beats {w P R A V x' : ℝ} (hw : 0 ≤ w) (h : V < x') :
    Beats (wt w) (pr (P + x') (R - A)) (pr (P + V) (R - A)) :=
  beats_of_le (wt_nonneg hw) (by intro i; fin_cases i <;> simp [pr]; linarith)
    (by simp only [val_pr, id_eq]; linarith)

theorem cross_point {D A V : ℝ} (hAV : 0 < A + V) (P : ℝ) :
    P + D - D / (A + V) * A = P + D / (A + V) * V := by
  field_simp
  ring

theorem cross_beats {w P D A V : ℝ} (hw : 0 < w) (hD : 0 < D) (hVw : V < w * A)
    (hc : D < A + V) :
    Beats (wt w) (pr (P + D / (A + V) * V) (P + D / (A + V) * V)) (pr (P + V) (P + D - A)) := by
  have hAV : 0 < A + V := by linarith
  have hl1 : D / (A + V) < 1 := (div_lt_one hAV).2 hc
  have hlA : D / (A + V) * (A + V) = D := div_mul_cancel₀ D hAV.ne'
  set l := D / (A + V) with hl
  have hwD : w * D = w * (l * A) + w * (l * V) := by rw [← hlA]; ring
  have key : P + V + w * (P + D - A) < (1 + w) * (P + l * V) := by
    nlinarith [mul_pos (sub_pos.2 hl1) (sub_pos.2 hVw)]
  have h1w : (0 : ℝ) < 1 + w := by linarith
  have h1w' : (1 + w) ≠ 0 := h1w.ne'
  refine ⟨fun u hu => ?_, id, chooser_id, ?_⟩
  · simp only [val_pr]
    have hab : 1 / (1 + w) + w / (1 + w) = 1 := by field_simp
    have hconc := hu.2.2 (Set.mem_univ (P + V)) (Set.mem_univ (P + D - A))
      (show (0 : ℝ) ≤ 1 / (1 + w) by positivity) (show (0 : ℝ) ≤ w / (1 + w) by positivity) hab
    simp only [smul_eq_mul] at hconc
    have hm : 1 / (1 + w) * (P + V) + w / (1 + w) * (P + D - A) ≤ P + l * V := by
      have e : 1 / (1 + w) * (P + V) + w / (1 + w) * (P + D - A) = (P + V + w * (P + D - A)) / (1 + w) := by
        field_simp
      rw [e, div_le_iff₀ h1w]
      linarith
    have h2 := hconc.trans (hu.1 hm)
    have h3 := mul_le_mul_of_nonneg_left h2 h1w.le
    have e2 : (1 + w) * (1 / (1 + w) * u (P + V) + w / (1 + w) * u (P + D - A)) =
        u (P + V) + w * u (P + D - A) := by
      field_simp
    rw [e2] at h3
    linarith
  · simp only [val_pr, id_eq]
    linarith

structure Mech where
  P : ℝ
  D : ℝ
  w : ℝ
  b : ℝ
  A : ℝ
  V : ℝ
  F : Set (ℝ × ℝ)

namespace Mech

variable (M : Mech)

def welf (q : ℝ × ℝ) : Fin 2 → ℝ := pr (M.P + q.1) (M.P + M.D - q.2)

def Justified (q : ℝ × ℝ) : Prop := ∀ q' ∈ M.F, ¬ Beats (wt M.w) (M.welf q') (M.welf q)

def Protects (q : ℝ × ℝ) : Prop := M.P + 1 ≤ M.P + q.1 ∧ M.P + 1 ≤ M.P + M.D - q.2

structure InClass : Prop where
  hw : 0 < M.w
  hA : 0 < M.A
  hD : 0 < M.D
  loss : M.V < M.w * M.A
  zero_mem : ((0 : ℝ), (0 : ℝ)) ∈ M.F
  unit_mem : (M.V, M.A) ∈ M.F
  convex : Convex ℝ M.F
  ret : ∀ q ∈ M.F, M.A * q.1 ≤ max (M.b * M.A) M.V * q.2
  comp : M.V < M.b * M.A → ∃ x', M.V < x' ∧ (x', M.A) ∈ M.F

theorem represent (h : M.InClass) :
    M.Justified (M.V, M.A) ∧ M.Protects (M.V, M.A) ↔ M.b * M.A ≤ M.V ∧ 1 ≤ M.V ∧ M.A + M.V ≤ M.D := by
  constructor
  · rintro ⟨hJ, hP1, hP2⟩
    simp only at hP1 hP2
    refine ⟨?_, by linarith, ?_⟩
    · by_contra hlt
      push Not at hlt
      obtain ⟨x', hx', hmem⟩ := h.comp hlt
      exact hJ _ hmem (return_beats (P := M.P) (R := M.P + M.D) h.hw.le hx')
    · by_contra hc
      push Not at hc
      have hAV : 0 < M.A + M.V := by linarith [h.hA, h.hD]
      set l := M.D / (M.A + M.V) with hl
      have hl0 : 0 ≤ l := div_nonneg h.hD.le hAV.le
      have hl1 : l ≤ 1 := ((div_lt_one hAV).2 hc).le
      have hmem : (l * M.V, l * M.A) ∈ M.F := by
        have := h.convex h.unit_mem h.zero_mem hl0 (sub_nonneg.2 hl1) (by ring)
        simpa using this
      have hb := cross_beats (P := M.P) h.hw h.hD h.loss hc
      have he : M.welf (l * M.V, l * M.A) = pr (M.P + l * M.V) (M.P + l * M.V) := by
        simp only [welf]
        rw [cross_point hAV M.P]
      exact hJ _ hmem (he ▸ hb)
  · rintro ⟨hb, h1, hAV⟩
    refine ⟨fun q hq hbeat => ?_, ?_⟩
    · have hc := h.ret q hq
      rw [max_eq_right hb] at hc
      exact unit_unbeaten h.hw h.hA (by linarith) h.loss hAV hc hbeat
    · simp only [Protects]
      constructor <;> linarith

end Mech

theorem cone_convex (A K : ℝ) : Convex ℝ {q : ℝ × ℝ | A * q.1 ≤ K * q.2} := by
  intro p hp q hq a b ha hb _
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at *
  nlinarith [mul_le_mul_of_nonneg_left hp ha, mul_le_mul_of_nonneg_left hq hb]

def i13 (k c B : ℝ) : Mech where
  P := 8
  D := 2
  w := 3
  b := 2
  A := B
  V := k * B - c
  F := convexHull ℝ {((0 : ℝ), (0 : ℝ)), (2, 1), (-c, 0), (k * B - c, B)}

theorem i13_inClass {k c B : ℝ} (hB : 0 < B) (hB1 : B ≤ 1) (hc : 0 ≤ c) (hk : k < 3) :
    (i13 k c B).InClass := by
  have gen : ∀ q ∈ ({((0 : ℝ), (0 : ℝ)), (2, 1), (-c, 0), (k * B - c, B)} : Set (ℝ × ℝ)),
      q ∈ convexHull ℝ ({((0 : ℝ), (0 : ℝ)), (2, 1), (-c, 0), (k * B - c, B)} : Set (ℝ × ℝ)) :=
    fun q hq => subset_convexHull ℝ _ hq
  refine ⟨by show (0 : ℝ) < 3; norm_num, by show (0 : ℝ) < B; exact hB, by show (0 : ℝ) < 2; norm_num,
    ?_, gen _ (by simp), ?_, convex_convexHull ℝ _, ?_, ?_⟩
  · show k * B - c < 3 * B
    nlinarith [mul_lt_mul_of_pos_right hk hB]
  · show (k * B - c, B) ∈ convexHull ℝ _
    exact gen _ (by simp)
  · intro q hq
    have hsub : ({((0 : ℝ), (0 : ℝ)), (2, 1), (-c, 0), (k * B - c, B)} : Set (ℝ × ℝ)) ⊆
        {q : ℝ × ℝ | B * q.1 ≤ max (2 * B) (k * B - c) * q.2} := by
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      have h1 := le_max_left (2 * B) (k * B - c)
      have h2 := le_max_right (2 * B) (k * B - c)
      rcases hp with rfl | rfl | rfl | rfl
      · show B * 0 ≤ max (2 * B) (k * B - c) * 0
        simp
      · show B * 2 ≤ max (2 * B) (k * B - c) * 1
        linarith
      · show B * -c ≤ max (2 * B) (k * B - c) * 0
        nlinarith
      · show B * (k * B - c) ≤ max (2 * B) (k * B - c) * B
        nlinarith [mul_le_mul_of_nonneg_right h2 hB.le]
    exact convexHull_min hsub (cone_convex _ _) hq
  · intro hlt
    change k * B - c < 2 * B at hlt
    show ∃ x', k * B - c < x' ∧ (x', B) ∈ convexHull ℝ _
    refine ⟨2 * B, hlt, ?_⟩
    have := (convex_convexHull ℝ ({((0 : ℝ), (0 : ℝ)), (2, 1), (-c, 0), (k * B - c, B)} : Set (ℝ × ℝ)))
      (gen (2, 1) (by simp)) (gen (0, 0) (by simp)) hB.le (sub_nonneg.2 hB1) (by ring)
    have e : B • ((2 : ℝ), (1 : ℝ)) + (1 - B) • ((0 : ℝ), (0 : ℝ)) = (2 * B, B) := by
      ext <;> simp; ring
    rw [e] at this
    exact this

theorem i13_settlement_iff {k c B : ℝ} (hB : 0 < B) (hB1 : B ≤ 1) (hc : 0 ≤ c) (hk : k < 3) :
    (i13 k c B).Justified (k * B - c, B) ∧ (i13 k c B).Protects (k * B - c, B) ↔
      2 * B ≤ k * B - c ∧ 1 ≤ k * B - c ∧ B + (k * B - c) ≤ 2 :=
  (i13 k c B).represent (i13_inClass hB hB1 hc hk)

theorem i13_interval_iff {k c B : ℝ} (hk : 2 < k) :
    (2 * B ≤ k * B - c ∧ 1 ≤ k * B - c ∧ B + (k * B - c) ≤ 2) ↔
      ((1 + c) / k ≤ B ∧ c / (k - 2) ≤ B ∧ B ≤ (2 + c) / (1 + k)) := by
  have hk0 : 0 < k := by linarith
  have hk2 : 0 < k - 2 := by linarith
  have hk1 : 0 < 1 + k := by linarith
  rw [div_le_iff₀ hk0, div_le_iff₀ hk2, le_div_iff₀ hk1]
  constructor
  · rintro ⟨h1, h2, h3⟩; refine ⟨?_, ?_, ?_⟩ <;> nlinarith
  · rintro ⟨h1, h2, h3⟩; refine ⟨?_, ?_, ?_⟩ <;> nlinarith

theorem i13_worked :
    (8 + ((5 : ℝ) / 2 * (1 / 2) - 1 / 10), 10 - (1 : ℝ) / 2) = (183 / 20, 19 / 2) ∧
    (8 + ((5 : ℝ) / 2 * (1 / 2) - 1 / 10)) + 3 * (10 - 1 / 2) = 753 / 20 ∧
    (1 + (1 : ℝ) / 10) / (5 / 2) = 11 / 25 ∧ (1 : ℝ) / 10 / (5 / 2 - 2) = 1 / 5 ∧
    (2 + (1 : ℝ) / 10) / (1 + 5 / 2) = 3 / 5 ∧
    ((i13 (5 / 2) (1 / 10) (1 / 2)).Justified (5 / 2 * (1 / 2) - 1 / 10, 1 / 2) ∧
      (i13 (5 / 2) (1 / 10) (1 / 2)).Protects (5 / 2 * (1 / 2) - 1 / 10, 1 / 2)) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  exact (i13_settlement_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
    ⟨by norm_num, by norm_num, by norm_num⟩

theorem i13_settlement_k_four :
    (i13 4 0 1).Justified (4 * 1 - 0, 1) ∧ (i13 4 0 1).Protects (4 * 1 - 0, 1) ∧
      ¬ ((1 : ℝ) + (4 * 1 - 0) ≤ 2) := by
  have hsub : ({((0 : ℝ), (0 : ℝ)), (2, 1), (-0, 0), (4 * 1 - 0, 1)} : Set (ℝ × ℝ)) ⊆
      {q : ℝ × ℝ | q.1 - 3 * q.2 ≤ 1 ∧ q.1 ≤ 4 * q.2 ∧ q.2 ≤ 1} := by
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> norm_num
  have hconv : Convex ℝ {q : ℝ × ℝ | q.1 - 3 * q.2 ≤ 1 ∧ q.1 ≤ 4 * q.2 ∧ q.2 ≤ 1} := by
    intro p hp q hq a b ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at *
    obtain ⟨p1, p2, p3⟩ := hp
    obtain ⟨q1, q2, q3⟩ := hq
    refine ⟨?_, ?_, ?_⟩
    · nlinarith [mul_le_mul_of_nonneg_left p1 ha, mul_le_mul_of_nonneg_left q1 hb]
    · nlinarith [mul_le_mul_of_nonneg_left p2 ha, mul_le_mul_of_nonneg_left q2 hb]
    · nlinarith [mul_le_mul_of_nonneg_left p3 ha, mul_le_mul_of_nonneg_left q3 hb]
  refine ⟨fun q hq hbeat => ?_, ⟨by simp only [i13]; norm_num, by simp only [i13]; norm_num⟩, by norm_num⟩
  have hin : q.1 - 3 * q.2 ≤ 1 ∧ q.1 ≤ 4 * q.2 ∧ q.2 ≤ 1 := convexHull_min hsub hconv hq
  obtain ⟨hW, u, -, hlt⟩ := hbeat
  have hid := hW _ chooser_id
  simp only [Mech.welf, i13, val_pr, id_eq] at hid hlt
  have hy : q.2 = 1 := by linarith [hin.1, hin.2.1, hin.2.2]
  have hx : q.1 = 4 := by linarith [hin.1, hin.2.1, hin.2.2]
  rw [hx, hy] at hlt
  norm_num at hlt

theorem i13_partial_beaten {k c B y : ℝ} (hB : 0 < B) (hc : 0 < c) (hyB : y < B) :
    Beats (wt 3) (pr (8 + y / B * (k * B - c)) (10 - y)) (pr (8 + (k * y - c)) (10 - y)) := by
  apply return_beats (by norm_num)
  have e : y / B * (k * B - c) = k * y - c * (y / B) := by field_simp
  rw [e]
  have : y / B < 1 := (div_lt_one hB).2 hyB
  nlinarith [mul_lt_mul_of_pos_left this hc]

def x29G (f s B : ℝ) : Set (ℝ × ℝ) :=
  {q | ∃ l h : ℝ, 0 ≤ l ∧ 0 ≤ h ∧ l ≤ 4 ∧ h ≤ 4 ∧ q = (l / 5 + 2 * h / 5, (l + h) / 2)} ∪
  {q | ∃ y l h : ℝ, 0 ≤ y ∧ y ≤ B ∧ 0 ≤ l ∧ 0 ≤ h ∧ f + y + l ≤ 4 ∧ f + y + h ≤ 4 ∧
    q = (s * y + l / 5 + 2 * h / 5, f + y + (l + h) / 2)}

def x29 (f s B : ℝ) : Mech where
  P := 0
  D := 4
  w := 1
  b := 4 / 5
  A := f + B
  V := s * B
  F := convexHull ℝ (x29G f s B)

theorem x29_inClass {f s B : ℝ} (hf : 0 < f) (hs : 0 ≤ s) (hs1 : s < 1) (hB : 0 ≤ B) (hfB : f + B < 4) :
    (x29 f s B).InClass := by
  have gen : ∀ q ∈ x29G f s B, q ∈ convexHull ℝ (x29G f s B) := fun q hq => subset_convexHull ℝ _ hq
  have h0 : ((0 : ℝ), (0 : ℝ)) ∈ x29G f s B := Or.inl ⟨0, 0, le_rfl, le_rfl, by norm_num, by norm_num, by norm_num⟩
  have hU : (s * B, f + B) ∈ x29G f s B :=
    Or.inr ⟨B, 0, 0, hB, le_rfl, le_rfl, le_rfl, by linarith, by linarith, by ext <;> simp⟩
  refine ⟨by norm_num [x29], by show 0 < f + B; linarith, by norm_num [x29], ?_, gen _ h0, gen _ hU,
    convex_convexHull ℝ _, ?_, ?_⟩
  · show s * B < 1 * (f + B)
    nlinarith
  · intro q hq
    have hsub : x29G f s B ⊆ {q : ℝ × ℝ | (f + B) * q.1 ≤ max (4 / 5 * (f + B)) (s * B) * q.2} := by
      have m1 := le_max_left (4 / 5 * (f + B)) (s * B)
      have m2 := le_max_right (4 / 5 * (f + B)) (s * B)
      have hA : 0 ≤ f + B := by linarith
      rintro p (⟨l, h, hl, hh, -, -, rfl⟩ | ⟨y, l, h, hy, hyB, hl, hh, -, -, rfl⟩)
      · show (f + B) * (l / 5 + 2 * h / 5) ≤ max (4 / 5 * (f + B)) (s * B) * ((l + h) / 2)
        have e1 : (f + B) * (l / 5 + 2 * h / 5) ≤ 4 / 5 * (f + B) * ((l + h) / 2) := by
          nlinarith [mul_nonneg hA hl]
        have e2 := mul_le_mul_of_nonneg_right m1 (show 0 ≤ (l + h) / 2 by positivity)
        linarith
      · show (f + B) * (s * y + l / 5 + 2 * h / 5) ≤ max (4 / 5 * (f + B)) (s * B) * (f + y + (l + h) / 2)
        have e1 : (f + B) * (s * y) ≤ s * B * (f + y) := by
          nlinarith [mul_nonneg (mul_nonneg hs hf.le) (sub_nonneg.2 hyB)]
        have e2 := mul_le_mul_of_nonneg_right m2 (show 0 ≤ f + y by linarith)
        have e3 : (f + B) * (l / 5 + 2 * h / 5) ≤ 4 / 5 * (f + B) * ((l + h) / 2) := by
          nlinarith [mul_nonneg hA hl]
        have e4 := mul_le_mul_of_nonneg_right m1 (show 0 ≤ (l + h) / 2 by positivity)
        linarith
    exact convexHull_min hsub (cone_convex _ _) hq
  · intro hlt
    change s * B < 4 / 5 * (f + B) at hlt
    show ∃ x', s * B < x' ∧ (x', f + B) ∈ convexHull ℝ (x29G f s B)
    set A := f + B with hAdef
    have hA4 : 0 < 4 - A := by linarith
    have hApos : 0 < A := by linarith
    have hq1 : (s * B + 2 * (4 - A) / 5, A + (4 - A) / 2) ∈ x29G f s B := by
      refine Or.inr ⟨B, 0, 4 - A, hB, le_rfl, le_rfl, hA4.le, by linarith, by linarith, ?_⟩
      ext <;> simp [hAdef]
    set lam := 2 * A / (A + 4) with hlam
    have hA4' : A + 4 ≠ 0 := by linarith
    have hl0 : 0 ≤ lam := div_nonneg (by linarith) (by linarith)
    have hl1 : lam ≤ 1 := by rw [hlam, div_le_one (by linarith)]; linarith
    have hmem := (convex_convexHull ℝ (x29G f s B)) (gen _ hq1) (gen _ h0) hl0 (sub_nonneg.2 hl1) (by ring)
    have e : lam • (s * B + 2 * (4 - A) / 5, A + (4 - A) / 2) + (1 - lam) • ((0 : ℝ), (0 : ℝ)) =
        (lam * (s * B + 2 * (4 - A) / 5), A) := by
      ext
      · simp
      · simp only [Prod.smul_mk, smul_eq_mul, Prod.snd_add, hlam]
        field_simp
        ring
    rw [e] at hmem
    refine ⟨lam * (s * B + 2 * (4 - A) / 5), ?_, hmem⟩
    rw [hlam, div_mul_eq_mul_div, lt_div_iff₀ (by linarith)]
    nlinarith [mul_pos hA4 (sub_pos.2 hlt)]

theorem x29_fee_iff {f s B : ℝ} (hf : 0 < f) (hs : 0 ≤ s) (hs1 : s < 1) (hB : 0 ≤ B) (hfB : f + B < 4) :
    (x29 f s B).Justified (s * B, f + B) ∧ (x29 f s B).Protects (s * B, f + B) ↔
      4 / 5 * (f + B) ≤ s * B ∧ 1 ≤ s * B ∧ f + B + s * B ≤ 4 :=
  (x29 f s B).represent (x29_inClass hf hs hs1 hB hfB)

theorem x29_interval_iff {f s B : ℝ} (hs : 4 / 5 < s) :
    (4 / 5 * (f + B) ≤ s * B ∧ 1 ≤ s * B ∧ f + B + s * B ≤ 4) ↔
      (1 / s ≤ B ∧ 4 * f / (5 * s - 4) ≤ B ∧ B ≤ (4 - f) / (1 + s)) := by
  have hs0 : 0 < s := by linarith
  have hs5 : 0 < 5 * s - 4 := by linarith
  have hs1 : 0 < 1 + s := by linarith
  rw [div_le_iff₀ hs0, div_le_iff₀ hs5, le_div_iff₀ hs1]
  constructor
  · rintro ⟨h1, h2, h3⟩; refine ⟨?_, ?_, ?_⟩ <;> nlinarith
  · rintro ⟨h1, h2, h3⟩; refine ⟨?_, ?_, ?_⟩ <;> nlinarith

theorem x29_case : max (1 / (9 / 10 : ℝ)) (4 * (1 / 5) / (5 * (9 / 10) - 4)) = 8 / 5 ∧
    (4 - (1 / 5 : ℝ)) / (1 + 9 / 10) = 2 := by
  constructor
  · rw [max_eq_right] <;> norm_num
  · norm_num

theorem x29_low : ¬ ((x29 (1 / 5) (9 / 10) (159 / 100)).Justified (9 / 10 * (159 / 100), 1 / 5 + 159 / 100) ∧
    (x29 (1 / 5) (9 / 10) (159 / 100)).Protects (9 / 10 * (159 / 100), 1 / 5 + 159 / 100)) := by
  rw [x29_fee_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

theorem x29_high : ¬ ((x29 (1 / 5) (9 / 10) (201 / 100)).Justified (9 / 10 * (201 / 100), 1 / 5 + 201 / 100) ∧
    (x29 (1 / 5) (9 / 10) (201 / 100)).Protects (9 / 10 * (201 / 100), 1 / 5 + 201 / 100)) := by
  rw [x29_fee_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

theorem x29_partial_beaten {f s B y : ℝ} (hf : 0 < f) (hs : 0 < s) (hy : 0 ≤ y) (hyB : y < B) :
    Beats (wt 1) (pr (0 + (f + y) / (f + B) * (s * B)) (0 + 4 - (f + y)))
      (pr (0 + s * y) (0 + 4 - (f + y))) := by
  apply return_beats (by norm_num)
  have hA : 0 < f + B := by linarith
  rw [div_mul_eq_mul_div, lt_div_iff₀ hA]
  nlinarith [mul_pos (mul_pos hs hf) (sub_pos.2 hyB)]

def lotP (t : ℝ) : Fin 2 → ℝ := ![10 - 2 * t, 9 + t]

theorem lot_beats_equal {c : ℝ} (hc : 0 ≤ c) : Beats I13.wI (lotP (3 / 8)) (I13.equal ((37 - c) / 4)) :=
  beats_of_le I13.wI_nonneg
    (by intro i; fin_cases i <;> simp [lotP, I13.equal] <;> linarith)
    (by simp [val, I13.wI, lotP, I13.equal, Fin.sum_univ_two]; linarith)

theorem lot_third : lotP (1 / 3) = ![28 / 3, 28 / 3] ∧ val I13.wI id (lotP (1 / 3)) = 112 / 3 := by
  refine ⟨by ext i; fin_cases i <;> simp [lotP] <;> norm_num, ?_⟩
  simp [val, I13.wI, lotP, Fin.sum_univ_two]
  norm_num

def wS (pa pb pe : ℝ) : Fin 4 → ℝ := ![1, 3 * pa, 3 * pb, 3 * pe]
def lotS (pa pb pe r : ℝ) : Fin 4 → ℝ := ![10 * pa + 8 * pb + r * pe, 9, 10, r]
def eqS (r : ℝ) : Fin 4 → ℝ := ![r, r, r, r]

theorem equal_unbeaten_incapable {pa pb pe r : ℝ} (ha : 0 ≤ pa) (hb : 0 ≤ pb) (he : 0 ≤ pe)
    (hsum : pa + pb + pe = 1) (hr : 9 < r) (hr10 : r ≤ 10) :
    ¬ Beats (wS pa pb pe) (lotS pa pb pe r) (eqS r) := by
  rintro ⟨hW, u, -, hlt⟩
  have hcap := hW _ (chooser_min r)
  have m9 : min (9 : ℝ) r = 9 := min_eq_left hr.le
  have m10 : min (10 : ℝ) r = r := min_eq_right hr10
  have hv : ∀ (φ : ℝ → ℝ) (x : Fin 4 → ℝ), val (wS pa pb pe) φ x =
      φ (x 0) + 3 * pa * φ (x 1) + 3 * pb * φ (x 2) + 3 * pe * φ (x 3) := by
    intro φ x; simp [val, wS, Fin.sum_univ_four]
  rw [hv, hv] at hcap hlt
  simp only [lotS, eqS, Matrix.cons_val_zero, Matrix.cons_val_one] at hcap hlt
  have e2 : ∀ (a b c d : ℝ), (![a, b, c, d] : Fin 4 → ℝ) 2 = c := fun _ _ _ _ => rfl
  have e3 : ∀ (a b c d : ℝ), (![a, b, c, d] : Fin 4 → ℝ) 3 = d := fun _ _ _ _ => rfl
  simp only [e2, e3, min_self, m9, m10] at hcap hlt
  by_cases hpa : pa = 0
  · subst hpa
    by_cases hpb : pb = 0
    · subst hpb
      have hpe : pe = 1 := by linarith
      subst hpe
      have e : (10 : ℝ) * 0 + 8 * 0 + r * 1 = r := by ring
      rw [e] at hlt
      linarith
    · have hpb' : 0 < pb := lt_of_le_of_ne hb (Ne.symm hpb)
      have hH : 10 * 0 + 8 * pb + r * pe < r := by
        nlinarith [mul_pos hpb' (show (0 : ℝ) < r - 8 by linarith)]
      have := min_le_left (10 * 0 + 8 * pb + r * pe) r
      linarith
  · have hpa' : 0 < pa := lt_of_le_of_ne ha (Ne.symm hpa)
    have := min_le_right (10 * pa + 8 * pb + r * pe) r
    nlinarith [mul_pos hpa' (sub_pos.2 hr)]

theorem pool_same_hull (G : Set (ℝ × ℝ)) (U : ℝ × ℝ) (h0 : (0 : ℝ × ℝ) ∈ G) (hU : U ∈ G) :
    convexHull ℝ (G ∪ {q | ∃ lam : ℝ, 0 ≤ lam ∧ lam ≤ 1 ∧ q = lam • U}) = convexHull ℝ G := by
  apply le_antisymm
  · apply convexHull_min _ (convex_convexHull ℝ G)
    rintro q (hq | ⟨lam, hl0, hl1, rfl⟩)
    · exact subset_convexHull ℝ G hq
    · have := (convex_convexHull ℝ G) (subset_convexHull ℝ G hU) (subset_convexHull ℝ G h0) hl0
        (sub_nonneg.2 hl1) (by ring)
      simpa using this
  · exact convexHull_mono Set.subset_union_left

theorem pool_realized {P D A V lam : ℝ} (hl : 0 < lam) (hV : 0 < V) (hAV : lam * A < D) :
    P < min (P + lam * V) (P + D - lam * A) := by
  apply lt_min <;> nlinarith

theorem split_means {A lam z : ℝ} (hA : 0 ≤ A) (hA4 : A < 4) (hl1 : lam ≤ 1)
    (hzb : z ≤ 4 - lam * A) :
    lam * (z * (4 - A) / (4 - lam * A)) + (1 - lam) * (4 * z / (4 - lam * A)) = z ∧
      z * (4 - A) / (4 - lam * A) ≤ 4 - A ∧ 4 * z / (4 - lam * A) ≤ 4 := by
  have hd : 0 < 4 - lam * A := by nlinarith [mul_le_mul_of_nonneg_right hl1 hA]
  have hd' : 4 - lam * A ≠ 0 := hd.ne'
  refine ⟨by field_simp; ring, ?_, ?_⟩
  · rw [div_le_iff₀ hd]; nlinarith [mul_nonneg (show (0 : ℝ) ≤ 4 - A by linarith) (sub_nonneg.2 hzb)]
  · rw [div_le_iff₀ hd]; nlinarith

theorem pool_table : ∀ n < 5, 0 < n → ∀ m ≤ n, (5 * n ≤ 14 * m ∧ 31 * m ≤ 20 * n) ↔ ((n, m) = (2, 1) ∨ (n, m) = (4, 2)) := by
  decide

theorem pool_share_iff {n m : ℕ} (hn : 0 < n) :
    (1 ≤ (m : ℝ) / n * (14 / 5) ∧ (m : ℝ) / n * (17 / 5 + 14 / 5) ≤ 4) ↔ (5 * n ≤ 14 * m ∧ 31 * m ≤ 20 * n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hn', div_le_iff₀ hn']
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · have : (5 * n : ℝ) ≤ 14 * m := by linarith
      exact_mod_cast this
    · have : (31 * m : ℝ) ≤ 20 * n := by linarith
      exact_mod_cast this
  · rintro ⟨h1, h2⟩
    have h1' : (5 * n : ℝ) ≤ 14 * m := by exact_mod_cast h1
    have h2' : (31 * m : ℝ) ≤ 20 * n := by exact_mod_cast h2
    constructor <;> linarith

theorem pool_three : (1 : ℝ) / 3 * (14 / 5) = 14 / 15 ∧ (2 : ℝ) / 3 * (17 / 5 + 14 / 5) > 4 := by
  constructor <;> norm_num

theorem pool_i13 : (1 : ℝ) / (5 / 2 * (4 / 5) - 1 / 10) = 10 / 19 ∧
    (2 : ℝ) / (4 / 5 + (5 / 2 * (4 / 5) - 1 / 10)) = 20 / 27 ∧
    ((10 : ℝ) / 19 ≤ 2 / 3 ∧ (2 : ℝ) / 3 ≤ 20 / 27) ∧
    ((2 : ℝ) / 4 < 10 / 19 ∧ (20 : ℝ) / 27 < 3 / 4) := by
  norm_num

end

end Lex.FundedAlternatives
