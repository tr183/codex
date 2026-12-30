import Lex.BareReform

namespace Lex.BareDuties

open Finset Contract Filter BareAnyTwo BareReform

section Level

variable {W : World} {C : Contract W} {l l' : C.Law} {S : Finset W.Being}

theorem level_prefers_iff (ho : ∀ s x, x ∉ S → C.welfare l' s x = C.welfare l s x) {w : ℝ}
    (hw : ∀ s, ∀ x ∈ S, C.welfare l' s x = w) : C.Prefers l' l ↔ 0 ≤ net C S (C.welfare l') (C.welfare l) :=
  prefers_iff_of_moves ho (le_refl w) fun x hx => Or.inl fun s => by
    rw [hw s x hx]; exact ⟨fun h => ⟨h.le, le_rfl⟩, fun h => ⟨le_rfl, h.le⟩⟩

theorem level_superior_iff (ho : ∀ s x, x ∉ S → C.welfare l' s x = C.welfare l s x) {w : ℝ}
    (hw : ∀ s, ∀ x ∈ S, C.welfare l' s x = w) :
    C.Superior l' l ↔ 0 ≤ net C S (C.welfare l') (C.welfare l) ∧ ∃ s, ∃ x ∈ S, C.welfare l s x < w := by
  constructor
  · refine fun hs => ⟨(level_prefers_iff ho hw).1 hs.1, ?_⟩
    by_contra hno
    push Not at hno
    obtain ⟨φ, hφ, hlt⟩ := hs.2
    obtain ⟨T, hT⟩ := hlt.exists
    refine absurd hT (not_lt.2 (sub_nonneg.1 ?_))
    have e : C.value T φ l - C.value T φ l' = _ := valueP_sub_eq (u := C.welfare l) (v := C.welfare l') T φ
    rw [e]
    refine Finset.sum_nonneg fun x _ => mul_nonneg (C.chance_pos x).le (Finset.sum_nonneg fun s _ =>
      mul_nonneg (C.prob_pos s).le (sub_nonneg.2 (hφ.1 ?_)))
    by_cases hx : x ∈ S
    · rw [hw s x hx]; exact hno s x hx
    · exact (ho s x hx).le
  · rintro ⟨hn, s, x, hx, hlt⟩
    refine ⟨(level_prefers_iff ho hw).2 hn, ?_⟩
    refine back_chooser (m := w) (fun y => Or.inl fun s' => ?_) ⟨x, Or.inl ⟨fun s' => ?_, s, ?_, hlt⟩⟩
    · by_cases hy : y ∈ S
      · exact Or.inr (hw s' y hy).ge
      · exact Or.inl (ho s' y hy).ge
    · exact Or.inr (hw s' x hx).ge
    · rw [hw s x hx]; exact hlt

end Level

def bench (m : Bool → Bool → Bool → ℝ) : ℝ :=
  m true true true + m true true false + m true false true + m false true true

def named (m : Bool → Bool → Bool → ℝ) : ℝ :=
  m true true true + m true true false + m true false true + m true false false

noncomputable def drawn (m : Bool → Bool → Bool → ℝ) : ℝ :=
  (named m + named (fun a b c => m b a c) + named fun a b c => m b c a) / 3

theorem bench_drawn (m : Bool → Bool → Bool → ℝ) : bench m - drawn m =
    ((m true true false + m true false true + m false true true) -
      (m true false false + m false true false + m false false true)) / 3 := by
  unfold bench drawn named; ring

theorem bench_named (m : Bool → Bool → Bool → ℝ) :
    bench m - named m = m false true true - m true false false := by
  unfold bench named; ring

example : ∃ m : Bool → Bool → Bool → ℝ, (∀ a b c, 0 ≤ m a b c) ∧
    m true true true + m true true false + m true false true + m true false false + m false true true +
      m false true false + m false false true + m false false false = 1 ∧ bench m = 2 / 5 ∧ named m = 3 / 5 ∧
      drawn m = 3 / 5 := by
  refine ⟨fun a b c => if a && b && c then 2 / 5 else if (a && !b && !c) || (!a && b && !c) || (!a && !b && c) then 1 / 5
    else 0, fun a b c => ?_, ?_, ?_, ?_, ?_⟩
  · cases a <;> cases b <;> cases c <;> norm_num
  · norm_num
  · norm_num [bench]
  · norm_num [named]
  · norm_num [drawn, named]

theorem pair_iff {a a' b b' : ℝ} :
    (∀ m, min b m + min b' m ≤ min a m + min a' m) ↔ min b b' ≤ min a a' ∧ b + b' ≤ a + a' := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · by_contra hc
      push Not at hc
      have h1 := h (min b b')
      rw [min_eq_right (min_le_left b b'), min_eq_right (min_le_right b b')] at h1
      rcases min_choice a a' with e | e <;> rw [e] at hc
      · rw [min_eq_left hc.le] at h1; linarith [min_le_right a' (min b b')]
      · rw [min_eq_left hc.le] at h1; linarith [min_le_right a (min b b')]
    · have h1 := h (max (max a a') (max b b'))
      rwa [min_eq_left ((le_max_left b b').trans (le_max_right _ _)),
        min_eq_left ((le_max_right b b').trans (le_max_right _ _)),
        min_eq_left ((le_max_left a a').trans (le_max_left _ _)),
        min_eq_left ((le_max_right a a').trans (le_max_left _ _))] at h1
  · rintro ⟨h1, h2⟩ m
    rcases le_total a a' with ha | ha <;> rcases le_total b b' with hb | hb <;>
      simp only [ha, hb, min_eq_left, min_eq_right] at h1 <;>
      rcases le_total a m with h3 | h3 <;> rcases le_total a' m with h4 | h4 <;>
      rcases le_total b m with h5 | h5 <;> rcases le_total b' m with h6 | h6 <;>
      simp only [h3, h4, h5, h6, min_eq_left, min_eq_right] <;> linarith

section Check

variable {p j g c : ℝ}

theorem check_iff (hj : j < p) (hc : 0 < c) :
    (∀ m, min (-p) m + min g m ≤ min (-j) m + min (g - c) m) ↔ c ≤ p - j ∧ -p ≤ g - c := by
  rw [pair_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by linarith, ?_⟩
    have h3 := h1.trans (min_le_right _ _)
    rcases min_choice (-p) g with e | e <;> rw [e] at h3 <;> linarith
  · rintro ⟨h1, h2⟩
    exact ⟨(min_le_left _ _).trans (le_min (by linarith) h2), by linarith⟩

theorem none_iff (hj : j < p) (hc : 0 < c) :
    (∀ m, min (-j) m + min (g - c) m ≤ min (-p) m + min g m) ↔ p - j ≤ c ∧ g - c ≤ -p := by
  rw [pair_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by linarith, ?_⟩
    have h3 := h1.trans (min_le_left _ _)
    rcases min_choice (-j) (g - c) with e | e <;> rw [e] at h3 <;> linarith
  · rintro ⟨h1, h2⟩
    exact ⟨(min_le_right _ _).trans (le_min h2 (by linarith)), by linarith⟩

theorem both_iff : (c ≤ p - j ∧ -p ≤ g - c) ∧ (p - j ≤ c ∧ g - c ≤ -p) ↔ g - c = -p ∧ -j = g := by
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩; constructor <;> linarith
  · rintro ⟨h1, h2⟩; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

theorem corners : (0 ≤ c → ∀ m, min (-p) m + min (g - c) m ≤ min (-p) m + min g m) ∧
    (j ≤ p → ∀ m, min (-p) m + min g m ≤ min (-j) m + min g m) :=
  ⟨fun hc m => by linarith [min_le_min_right m (by linarith : g - c ≤ g)],
    fun hj m => by linarith [min_le_min_right m (by linarith : -p ≤ -j)]⟩

end Check

theorem posterior_iff {p x y : ℝ} (h0 : 0 < p) (h1 : p < 1) (hD : 0 < p * x + (1 - p) * y) :
    p < p * x / (p * x + (1 - p) * y) ↔ y < x := by
  rw [lt_div_iff₀ hD]
  have h2 : 0 < p * (1 - p) := mul_pos h0 (by linarith)
  constructor
  · intro h; by_contra hc; push Not at hc; nlinarith [mul_nonneg h2.le (sub_nonneg.2 hc)]
  · intro h; nlinarith [mul_pos h2 (sub_pos.2 h)]

section Numbers

open SmallTable
open Checks.TwoOffices (world)

noncomputable def rec4 (k : Bool) (_ : Fin 3) (b : Fin 5) : ℝ :=
  if b = 0 then (if k then 0 else 1) else if b = 3 then (if k then 9 else 10) else if b = 4 then 9 else if k then 5 else 2

theorem rise_blocks : 0 < net (mk rec4) Finset.univ ((mk rec4).welfare true) ((mk rec4).welfare false) ∧
    ¬ (mk rec4).Prefers true false := by
  constructor
  · unfold net
    rw [Finset.sum_product]
    show 0 < ∑ s : Fin 3, ∑ b : Fin 5, (1 : ℝ) * 1 * (rec4 true s b - rec4 false s b)
    simp [Fin.sum_univ_five, rec4]
    norm_num
  · intro hp
    obtain ⟨s, x, h1, h2⟩ := payer_not_lowest (C := mk rec4) (S := (Finset.univ : Finset (Fin 5)))
      (fun s x hx => absurd (Finset.mem_univ x) hx) hp (s₀ := (0 : Fin 3)) (x₀ := (0 : Fin 5))
      (by show rec4 true 0 0 < rec4 false 0 0; norm_num [rec4])
    change rec4 false s x < rec4 true s x at h1
    change rec4 false s x ≤ rec4 true 0 0 at h2
    revert h1 h2
    fin_cases x <;> norm_num [rec4]

noncomputable def dated (k : Bool) (_ : Fin 3) (b : Fin 5) : ℝ :=
  if k then 5 else if b = 0 then 7 else if b = 1 then 2 else 5

example : (mk dated).Superior true false := by
  refine (level_superior_iff (C := mk dated) (S := (Finset.univ : Finset (Fin 5)))
    (fun s x hx => absurd (Finset.mem_univ x) hx) (w := 5) (fun s x _ => ?_)).2 ⟨?_, (0 : Fin 3), (1 : Fin 5), Finset.mem_univ _, ?_⟩
  · show dated true s x = 5; simp [dated]
  · unfold net
    rw [Finset.sum_product]
    show 0 ≤ ∑ s : Fin 3, ∑ b : Fin 5, (1 : ℝ) * 1 * (dated true s b - dated false s b)
    simp [Fin.sum_univ_five, dated]
    norm_num
  · show dated false 0 1 < 5; norm_num [dated]

end Numbers

end Lex.BareDuties
