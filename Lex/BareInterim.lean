import Lex.BareDoubt
import Lex.SmallTable

namespace Lex.BareInterim

open Finset Filter FiniteLots BareDoubt

variable {W : World} {C : Contract W} {Θ : Type*} {A : Finset Θ} {p : Θ → C.State → ℝ} {prot bare : C.Law} {J : Type*}
  {P : Finset J} {b₀ : W.Being} {pay : J → W.Being} {c : J → ℝ} {real : C.State → Bool} {a b H : ℝ}

structure Guard (C : Contract W) (prot bare : C.Law) (P : Finset J) (b₀ : W.Being) (pay : J → W.Being) (c : J → ℝ)
    (real : C.State → Bool) (a b H : ℝ) : Prop where
  inj : Set.InjOn pay P
  apart : ∀ j ∈ P, pay j ≠ b₀
  guarded : ∀ s, C.welfare prot s b₀ = a
  exposed : ∀ s, C.welfare bare s b₀ = if real s then a - H else a
  paid : ∀ s, ∀ j ∈ P, C.welfare prot s (pay j) = b - c j
  unpaid : ∀ s, ∀ j ∈ P, C.welfare bare s (pay j) = b
  same : ∀ s x, x ≠ b₀ → (∀ j ∈ P, x ≠ pay j) → C.welfare prot s x = C.welfare bare s x

noncomputable def chanceOf (C : Contract W) (q : C.State → ℝ) (real : C.State → Bool) : ℝ :=
  ∑ s ∈ C.states, if real s then q s else 0

theorem chanceOf_nonneg {q : C.State → ℝ} (hq : ∀ s, 0 ≤ q s) : 0 ≤ chanceOf C q real :=
  sum_nonneg fun s _ => by split_ifs; exacts [hq s, le_rfl]

theorem once_guard [DecidableEq W.Being] (h : Guard C prot bare P b₀ pay c real a b H) {q : C.State → ℝ}
    (h1 : ∑ s ∈ C.states, q s = 1) (t : ℝ) : once C prot bare (insert b₀ (P.image pay)) q (fun z => min z t) =
      C.chance b₀ * chanceOf C q real * (min a t - min (a - H) t) -
        ∑ j ∈ P, C.chance (pay j) * (min b t - min (b - c j) t) := by
  have hb : b₀ ∉ P.image pay := fun hb => by
    obtain ⟨j, hj, he⟩ := mem_image.1 hb
    exact h.apart j hj he
  unfold once gain
  rw [sum_product]
  have e1 : ∀ s ∈ C.states, ∑ x ∈ insert b₀ (P.image pay), q s * C.chance x *
      (min (C.welfare prot s x) t - min (C.welfare bare s x) t) =
        C.chance b₀ * (if real s then q s else 0) * (min a t - min (a - H) t) -
          q s * ∑ j ∈ P, C.chance (pay j) * (min b t - min (b - c j) t) := fun s _ => by
    rw [sum_insert hb, sum_image h.inj, h.guarded, h.exposed, mul_sum, sub_eq_add_neg _ (∑ i ∈ P, _), ← sum_neg_distrib]
    congr 1
    · split_ifs <;> ring
    · refine sum_congr rfl fun j hj => ?_
      rw [h.paid s j hj, h.unpaid s j hj]
      ring
  refine (sum_congr rfl e1).trans ?_
  rw [sum_sub_distrib, ← sum_mul, ← sum_mul, h1, one_mul, ← mul_sum]
  rfl

theorem exists_level (hP : P.Nonempty) (hH : 0 < H) (hup : ∀ j ∈ P, a - H < b - c j) :
    ∃ t, a - H < t ∧ t ≤ a ∧ ∀ j ∈ P, t ≤ b - c j := by
  refine ⟨min a (P.inf' hP fun j => b - c j), lt_min (by linarith) ((lt_inf'_iff hP).2 hup), min_le_left _ _, fun j hj => ?_⟩
  exact (min_le_right _ _).trans (inf'_le _ hj)

section Main

variable (h : Guard C prot bare P b₀ pay c real a b H) (hp : ∀ θ ∈ A, ∀ s, 0 ≤ p θ s)
  (hp1 : ∀ θ ∈ A, ∑ s ∈ C.states, p θ s = 1) (hP : P.Nonempty) (hc : ∀ j ∈ P, 0 < c j) (hH : 0 < H)
include h hp hp1 hP hc hH

omit h hp1 in

theorem weak_iff {θ : Θ} (hθ : θ ∈ A) : (∀ t, 0 ≤ C.chance b₀ * chanceOf C (p θ) real * (min a t - min (a - H) t) -
      ∑ j ∈ P, C.chance (pay j) * (min b t - min (b - c j) t)) ↔
    (∀ j ∈ P, a - H ≤ b - c j) ∧ 0 < chanceOf C (p θ) real ∧
      ∑ j ∈ P, C.chance (pay j) * c j ≤ C.chance b₀ * chanceOf C (p θ) real * min H (b - (a - H)) := by
  rcases (chanceOf_nonneg (real := real) (hp θ hθ)).eq_or_lt with h0 | h0
  · refine ⟨fun h1 => absurd (h1 b) (not_le.2 ?_), fun h1 => absurd h1.2.1 (by rw [← h0]; exact lt_irrefl _)⟩
    rw [← h0, mul_zero, zero_mul, zero_sub, neg_lt_zero]
    refine sum_pos (fun j hj => mul_pos (C.chance_pos _) ?_) hP
    rw [min_self, min_eq_left (by linarith [hc j hj])]
    linarith [hc j hj]
  · have h1 := many_losers_iff (y := b) (z := a) (w := C.chance b₀ * chanceOf C (p θ) real) (m := H) hP
      (fun j _ => C.chance_pos (pay j)) (mul_pos (C.chance_pos b₀) h0) hc hH
    simp only [sub_nonneg, h1, h0, true_and]

theorem protect_beats_iff (hA : A.Nonempty) (hup : ∀ j ∈ P, a - H < b - c j) : AdmittedPriors.Beats C A p prot bare ↔
    ∀ θ ∈ A, ∑ j ∈ P, C.chance (pay j) * c j ≤ C.chance b₀ * chanceOf C (p θ) real * min H (b - (a - H)) := by
  classical
  have hs : ∀ s x, x ∉ insert b₀ (P.image pay) → C.welfare prot s x = C.welfare bare s x := fun s x hx => by
    rw [mem_insert, not_or] at hx
    exact h.same s x hx.1 fun j hj he => hx.2 (mem_image.2 ⟨j, hj, he.symm⟩)
  have hpos : 0 < ∑ j ∈ P, C.chance (pay j) * c j := sum_pos (fun j hj => mul_pos (C.chance_pos _) (hc j hj)) hP
  have hq : ∀ θ ∈ A, ∑ j ∈ P, C.chance (pay j) * c j ≤ C.chance b₀ * chanceOf C (p θ) real * min H (b - (a - H)) →
      0 < chanceOf C (p θ) real := fun θ hθ h1 => by
    rcases (chanceOf_nonneg (real := real) (hp θ hθ)).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero, zero_mul] at h1
      exact absurd h1 (not_le.2 hpos)
    · exact h0
  rw [beats_finite_iff hs]
  constructor
  · rintro ⟨h1, -⟩ θ hθ
    exact ((weak_iff hp hP hc hH hθ).1 fun t => by rw [← once_guard h (hp1 θ hθ)]; exact h1 θ hθ t).2.2
  · intro h1
    refine ⟨fun θ hθ t => ?_, ?_⟩
    · rw [once_guard h (hp1 θ hθ)]
      exact (weak_iff hp hP hc hH hθ).2 ⟨fun j hj => (hup j hj).le, hq θ hθ (h1 θ hθ), h1 θ hθ⟩ t
    · obtain ⟨θ, hθ⟩ := hA
      obtain ⟨t, h2, h3, h4⟩ := exists_level hP hH hup
      refine ⟨θ, hθ, t, ?_⟩
      rw [once_guard h (hp1 θ hθ), sum_eq_zero fun j hj => by rw [min_eq_right (h4 j hj), min_eq_right ((h4 j hj).trans
        (by linarith [hc j hj])), sub_self, mul_zero], sub_zero, min_eq_right h3, min_eq_left h2.le]
      exact mul_pos (mul_pos (C.chance_pos _) (hq θ hθ (h1 θ hθ))) (sub_pos.2 h2)

theorem protect_plain_iff (hA : A.Nonempty) (hup : ∀ j ∈ P, a - H < b - c j) (hab : a ≤ b) :
    AdmittedPriors.Beats C A p prot bare ↔
      ∀ θ ∈ A, ∑ j ∈ P, C.chance (pay j) * c j ≤ C.chance b₀ * chanceOf C (p θ) real * H := by
  rw [protect_beats_iff h hp hp1 hP hc hH hA hup, min_eq_left (by linarith)]

omit hc hp in

theorem bare_never_beats (hup : ∀ j ∈ P, a - H < b - c j) (hc : ∀ j ∈ P, 0 < c j)
    (hq : ∃ θ ∈ A, 0 < chanceOf C (p θ) real) : ¬ AdmittedPriors.Beats C A p bare prot := by
  classical
  intro hB
  obtain ⟨θ, hθ, h0⟩ := hq
  obtain ⟨t, h2, h3, h4⟩ := exists_level hP hH hup
  have h5 := ((beats_finite_iff (Q := insert b₀ (P.image pay)) fun s x hx => by
    rw [mem_insert, not_or] at hx
    exact (h.same s x hx.1 fun j hj he => hx.2 (mem_image.2 ⟨j, hj, he.symm⟩)).symm).1 hB).1 θ hθ t
  have h6 : once C bare prot (insert b₀ (P.image pay)) (p θ) (fun z => min z t) =
      -once C prot bare (insert b₀ (P.image pay)) (p θ) (fun z => min z t) := gain_swap _
  rw [h6, once_guard h (hp1 θ hθ), sum_eq_zero fun j hj => by rw [min_eq_right (h4 j hj), min_eq_right ((h4 j hj).trans
    (by linarith [hc j hj])), sub_self, mul_zero], sub_zero, min_eq_right h3, min_eq_left h2.le] at h5
  exact absurd (mul_pos (mul_pos (C.chance_pos b₀) h0) (sub_pos.2 h2)) (not_lt.2 (by linarith))

theorem split_iff (hA : A.Nonempty) (hup : ∀ j ∈ P, a - H < b - c j) (hq : ∃ θ ∈ A, 0 < chanceOf C (p θ) real) :
    AdmittedPriors.Split C A p prot bare ↔
      ∃ θ ∈ A, C.chance b₀ * chanceOf C (p θ) real * min H (b - (a - H)) < ∑ j ∈ P, C.chance (pay j) * c j := by
  have h1 := protect_beats_iff h hp hp1 hP hc hH hA hup
  have h2 := bare_never_beats h hp1 hP hH hup hc hq
  constructor
  · rintro ⟨h3, -⟩
    by_contra hno
    push Not at hno
    exact h3 (h1.2 hno)
  · rintro ⟨θ, hθ, h3⟩
    exact ⟨fun h4 => absurd (h1.1 h4 θ hθ) (not_le.2 h3), h2⟩

theorem wait_split (hup : ∀ j ∈ P, a - H < b - c j) (hq : ∃ θ ∈ A, 0 < chanceOf C (p θ) real)
    (h0 : ∃ θ ∈ A, chanceOf C (p θ) real = 0) : AdmittedPriors.Split C A p prot bare := by
  obtain ⟨θ, hθ, h1⟩ := h0
  refine (split_iff h hp hp1 hP hc hH ⟨θ, hθ⟩ hup hq).2 ⟨θ, hθ, ?_⟩
  rw [h1, mul_zero, zero_mul]
  exact sum_pos (fun j hj => mul_pos (C.chance_pos _) (hc j hj)) hP

theorem ban_until_iff (hA : A.Nonempty) {v f : ℝ} (hv : ∀ j ∈ P, C.chance (pay j) = v) (hf : ∀ j ∈ P, c j = f)
    (hup : a - H < b - f) : AdmittedPriors.Beats C A p prot bare ↔
      ∀ θ ∈ A, (#P : ℝ) * (v * f) ≤ C.chance b₀ * chanceOf C (p θ) real * min H (b - (a - H)) := by
  rw [protect_beats_iff h hp hp1 hP hc hH hA fun j hj => by rw [hf j hj]; exact hup]
  rw [show ∑ j ∈ P, C.chance (pay j) * c j = (#P : ℝ) * (v * f) from by
    rw [sum_congr rfl fun j hj => by rw [hv j hj, hf j hj], sum_const, nsmul_eq_mul]]

end Main

theorem numbers (q : ℝ) (hq : 0 < q) : (∀ t, (1 : ℝ) * (min 9 t - min (9 - 1) t) ≤ q * (min 5 t - min (5 - 4) t)) ↔ 1 / 4 ≤ q := by
  rw [two_losers_iff one_pos hq one_pos (by norm_num)]
  norm_num
  constructor <;> intro h <;> linarith

theorem lowest_not_unanimous : (5 : ℝ) - 4 < 9 - 1 ∧ (1 / 20 : ℝ) * (5 - (5 - 4)) < 1 * (9 - (9 - 1)) ∧
    (1 : ℝ) * (min 9 8 - min (9 - 1) 8) < 1 / 20 * (min 5 8 - min (5 - 4) 8) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [min_eq_right (by norm_num), min_eq_right (by norm_num), min_eq_left (by norm_num), min_eq_left (by norm_num)]
  norm_num

theorem flat_iff {φ : ℝ → ℝ} (hφ : Chooser φ) {u : ℝ} (hu : 0 < u) {v : J → ℝ} (hv : ∀ j ∈ P, 0 < v j) (hc : ∀ j ∈ P, 0 < c j)
    (hH : 0 < H) : (∀ q, 0 < q → q ≤ 1 → ∑ j ∈ P, v j * (φ b - φ (b - c j)) ≤ u * q * (φ a - φ (a - H))) ↔
      ∀ j ∈ P, φ (b - c j) = φ b := by
  have hG : 0 ≤ φ a - φ (a - H) := sub_nonneg.2 (hφ.1 (by linarith))
  have hj : ∀ j ∈ P, 0 ≤ v j * (φ b - φ (b - c j)) := fun j hj =>
    mul_nonneg (hv j hj).le (sub_nonneg.2 (hφ.1 (by linarith [hc j hj])))
  constructor
  · intro h
    have h0 : ∑ j ∈ P, v j * (φ b - φ (b - c j)) ≤ 0 := by
      by_contra hS
      push Not at hS
      set S := ∑ j ∈ P, v j * (φ b - φ (b - c j)) with hSd
      set G := u * (φ a - φ (a - H)) with hGd
      have hG0 : 0 ≤ G := mul_nonneg hu.le hG
      have h1 := h (min 1 (S / (2 * (G + 1)))) (lt_min one_pos (by positivity)) (min_le_left _ _)
      have h2 : min 1 (S / (2 * (G + 1))) * G ≤ S / (2 * (G + 1)) * G := mul_le_mul_of_nonneg_right (min_le_right _ _) hG0
      have h3 : S / (2 * (G + 1)) * G < S := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith
      have h4 : u * min 1 (S / (2 * (G + 1))) * (φ a - φ (a - H)) = min 1 (S / (2 * (G + 1))) * G := by rw [hGd]; ring
      linarith
    intro j hjP
    have h1 := (sum_eq_zero_iff_of_nonneg hj).1 (le_antisymm h0 (sum_nonneg hj)) j hjP
    have := (mul_eq_zero.1 h1).resolve_left (hv j hjP).ne'
    linarith
  · intro h q hq _
    rw [sum_eq_zero fun j hj => by rw [h j hj, sub_self, mul_zero]]
    exact mul_nonneg (mul_nonneg hu.le hq.le) hG

theorem bound_needs_level : (1 : ℝ) < 1 / 5 * 9 ∧ (10 : ℝ) - 9 < 3 - 1 ∧
    ¬ ∀ t, (1 : ℝ) * (min 3 t - min (3 - 1) t) ≤ 1 / 5 * (min 10 t - min (10 - 9) t) := by
  refine ⟨by norm_num, by norm_num, fun h => ?_⟩
  have := ((two_losers_iff one_pos (by norm_num) one_pos (by norm_num)).1 h).2
  rw [min_eq_right (by norm_num)] at this
  norm_num at this

theorem level_payer : (∀ t, (1 / 2 : ℝ) * (min 5 t - min (5 - 2) t) ≤ 1 * (min 4 t - min (4 - 1) t)) ∧
    (1 / 2 : ℝ) * (min 5 4 - min (5 - 2) 4) < 1 * (min 4 4 - min (4 - 1) 4) := by
  refine ⟨(two_losers_iff (by norm_num) one_pos (by norm_num) one_pos).2 ⟨by norm_num, ?_⟩, by norm_num⟩
  rw [min_eq_left (by norm_num)]; norm_num

theorem equal_depth_iff {u v : ℝ} (hH : 0 < H) :
    (∀ t, v * (min a t - min (a - H) t) ≤ u * (min a t - min (a - H) t)) ↔ v ≤ u := by
  constructor
  · intro h
    have := h a
    rw [min_self, min_eq_left (by linarith)] at this
    exact le_of_mul_le_mul_right this (by linarith)
  · intro h t
    exact mul_le_mul_of_nonneg_right h (sub_nonneg.2 (min_le_min_right t (by linarith)))

theorem lot_beats {l₁ l₂ mid : C.Law} {κ : ℝ} (h1 : κ < 1)
    (hm : ∀ θ ∈ A, ∀ T φ, AdmittedPriors.valueP C (p θ) T φ mid =
      κ * AdmittedPriors.valueP C (p θ) T φ l₁ + (1 - κ) * AdmittedPriors.valueP C (p θ) T φ l₂)
    (hB : AdmittedPriors.Beats C A p mid l₁) : AdmittedPriors.Beats C A p l₂ l₁ := by
  have h2 : 0 < 1 - κ := by linarith
  refine ⟨hB.1.mono fun T hT θ hθ φ hφ => ?_, ?_⟩
  · have := hT θ hθ φ hφ
    rw [hm θ hθ] at this
    have h3 : 0 ≤ (1 - κ) * (AdmittedPriors.valueP C (p θ) T φ l₂ - AdmittedPriors.valueP C (p θ) T φ l₁) := by linarith
    have := nonneg_of_mul_nonneg_right h3 h2
    linarith
  · obtain ⟨θ, hθ, φ, hφ, hT⟩ := hB.2
    refine ⟨θ, hθ, φ, hφ, hT.mono fun T hT => ?_⟩
    rw [hm θ hθ] at hT
    have h3 : 0 < (1 - κ) * (AdmittedPriors.valueP C (p θ) T φ l₂ - AdmittedPriors.valueP C (p θ) T φ l₁) := by linarith
    have := (mul_pos_iff_of_pos_left h2).1 h3
    linarith

theorem not_beats_of_total {m l : C.Law} {θ : Θ} (hθ : θ ∈ A)
    (h : ∃ᶠ T in atTop, AdmittedPriors.valueP C (p θ) T id m < AdmittedPriors.valueP C (p θ) T id l) :
    ¬ AdmittedPriors.Beats C A p m l := fun hB => by
  obtain ⟨T, h1, h2⟩ := (h.and_eventually hB.1).exists
  exact absurd (h2 θ hθ id chooser_id) (not_le.2 h1)

theorem share_iff {S : Finset ℝ} (hS : S.Nonempty) {K B : ℝ} (hB : 0 ≤ B) :
    ((∀ s ∈ S, K ≤ s * B) ↔ K ≤ S.min' hS * B) ∧ ((∀ s ∈ S, s * B ≤ K) ↔ S.max' hS * B ≤ K) :=
  ⟨⟨fun h => h _ (S.min'_mem hS), fun h s hs => h.trans (mul_le_mul_of_nonneg_right (S.min'_le s hs) hB)⟩,
   ⟨fun h => h _ (S.max'_mem hS), fun h s hs => (mul_le_mul_of_nonneg_right (S.le_max' s hs) hB).trans h⟩⟩

theorem one_case {k m : ℕ} (hk : 0 < k) : (0 : ℝ) ^ k * (1 - 0) ^ m = 0 ∧
    ∀ s : ℝ, 0 < s → s < 1 → 0 < s ^ k * (1 - s) ^ m :=
  ⟨by rw [zero_pow hk.ne', zero_mul], fun s h0 h1 => mul_pos (pow_pos h0 k) (pow_pos (by linarith) m)⟩

namespace Example

open Lex.Checks.TwoOffices (world)

def w (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ :=
  if b = 0 then (if l = false ∧ s = 0 then 1 else 5) else if b = 1 then (if l then 8 else 9) else 9

noncomputable abbrev con : Contract world := SmallTable.mk w

theorem guard : Guard con true false ({()} : Finset Unit) (0 : Fin 5) (fun _ => (1 : Fin 5)) (fun _ => 1)
    (fun s : Fin 3 => decide (s = 0)) 5 9 4 where
  inj := fun _ _ _ _ _ => rfl
  apart := fun _ _ => by decide
  guarded s := by show w true s 0 = 5; simp [w]
  exposed s := by show w false s 0 = _; by_cases h : s = 0 <;> simp [w, h]; norm_num
  paid s _ _ := by show w true s 1 = _; simp [w]; norm_num
  unpaid s _ _ := by show w false s 1 = 9; simp [w]
  same s x h0 h1 := by
    have h2 : x ≠ (1 : Fin 5) := h1 () (mem_singleton_self _)
    show w true s x = w false s x
    unfold w
    rw [ite_eq_right h0, ite_eq_right h2, ite_eq_right h0, ite_eq_right h2]

noncomputable def model (q : ℝ) (s : Fin 3) : ℝ := if s = 0 then q else if s = 1 then 1 - q else 0

theorem chance_eq (q : ℝ) : chanceOf con (model q) (fun s : Fin 3 => decide (s = 0)) = q := by
  show ∑ s : Fin 3, _ = q
  simp [model]

theorem verdicts : AdmittedPriors.Beats con ({1 / 4, 3 / 4} : Finset ℝ) model true false ∧
    AdmittedPriors.Split con ({0, 1 / 4, 3 / 4} : Finset ℝ) model true false := by
  have hp : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → ∀ s : Fin 3, 0 ≤ model θ s := fun θ h0 h1 s => by unfold model; split_ifs <;> linarith
  have hp1 : ∀ θ : ℝ, ∑ s ∈ con.states, model θ s = 1 := fun θ => by
    show ∑ s : Fin 3, model θ s = 1
    simp [Fin.sum_univ_three, model]
  constructor
  · refine (protect_beats_iff guard (fun θ hθ => ?_) (fun θ _ => hp1 θ) (singleton_nonempty _) (fun _ _ => one_pos) (by norm_num)
      ⟨1 / 4, by simp⟩ fun _ _ => by norm_num).2 fun θ hθ => ?_
    · rcases mem_insert.1 hθ with rfl | hθ
      · exact hp _ (by norm_num) (by norm_num)
      · rw [mem_singleton.1 hθ]; exact hp _ (by norm_num) (by norm_num)
    · rw [chance_eq, sum_singleton]
      show (1 : ℝ) * 1 ≤ 1 * θ * _
      rcases mem_insert.1 hθ with rfl | hθ
      · norm_num
      · rw [mem_singleton.1 hθ]; norm_num
  · refine wait_split guard (fun θ hθ => ?_) (fun θ _ => hp1 θ) (singleton_nonempty _) (fun _ _ => one_pos) (by norm_num)
      (fun _ _ => by norm_num) ⟨1 / 4, by simp, by rw [chance_eq]; norm_num⟩ ⟨0, by simp, chance_eq 0⟩
    simp only [mem_insert, mem_singleton] at hθ
    rcases hθ with rfl | rfl | rfl <;> exact hp _ (by norm_num) (by norm_num)

end Example

end Lex.BareInterim
