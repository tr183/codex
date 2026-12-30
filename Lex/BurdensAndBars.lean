import Lex.LinesOfForceAndSearch
import Lex.HigherMinimum

namespace Lex.BurdensAndBars

open Finset Contract FiniteLots LinesOfForceAndSearch

section Burden

variable {M : Set ℝ} {S Q H P : ℝ → ℝ} {n x : ℝ}

def minus (S Q : ℝ → ℝ) (x : ℝ) : Fin 2 → ℝ := ![-S x, -Q x]

def Fails (M : Set ℝ) (S Q : ℝ → ℝ) (n x : ℝ) : Prop := ∃ x' ∈ M, Sup univ ![1, n] (minus S Q x') (minus S Q x)

variable (hn : 0 < n) (hS : StrictMonoOn S M) (hQ : AntitoneOn Q M) (low : ∀ x ∈ M, Q x ≤ S x)
include hn hS hQ low

theorem fails_iff (hx : x ∈ M) : Fails M S Q n x ↔ ∃ x' ∈ M, x' < x ∧ S x' + n * Q x' ≤ S x + n * Q x := by
  have hw : ∀ i ∈ (univ : Finset (Fin 2)), 0 ≤ (![1, n] : Fin 2 → ℝ) i := fun i _ => by
    fin_cases i
    · exact zero_le_one
    · exact hn.le
  constructor
  · rintro ⟨x', hx', hs⟩
    refine ⟨x', hx', ?_, ?_⟩
    · rcases lt_trichotomy x' x with h | rfl | h
      · exact h
      · exact absurd hs not_sup_self
      · exfalso
        have h1 := hS hx hx' h
        have h2 := weak_iff_caps.1 hs.1 (-S x)
        simp only [minus, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, min_self] at h2
        rw [min_eq_right (neg_le_neg (low x hx)), min_eq_left (neg_le_neg h1.le)] at h2
        nlinarith [min_le_right (-Q x') (-S x)]
    · have h2 := hs.1.mean
      simp only [minus, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h2
      linarith
  · rintro ⟨x', hx', hlt, hle⟩
    have h1 := hS hx' hx hlt
    have h2 := hQ hx' hx hlt.le
    refine ⟨x', hx', weak_of_pivot (z := -S x') hw (fun i _ => ?_) ?_, fun z => min z (-S x'), chooser_min _, ?_⟩
    · fin_cases i
      · left; exact ⟨neg_le_neg h1.le, le_rfl⟩
      · right; exact ⟨neg_le_neg h2, neg_le_neg (low x' hx')⟩
    · simp only [minus, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
    · simp only [minus, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, min_self]
      rw [min_eq_left (neg_le_neg h1.le), min_eq_right (neg_le_neg (low x' hx')),
        min_eq_right (neg_le_neg (h2.trans (low x' hx')))]
      linarith

theorem payers_unhurt (h0 : ∀ x ∈ M, Q x = 0) (hx : x ∈ M) : Fails M S Q n x ↔ ∃ x' ∈ M, x' < x := by
  rw [fails_iff hn hS hQ low hx]
  refine ⟨fun ⟨x', h1, h2, _⟩ => ⟨x', h1, h2⟩, fun ⟨x', h1, h2⟩ => ⟨x', h1, h2, ?_⟩⟩
  rw [h0 x hx, h0 x' h1]; linarith [hS h1 hx h2]

theorem least_passes (hx : x ∈ M) (least : ∀ x' ∈ M, x ≤ x') : ¬ Fails M S Q n x := fun h => by
  obtain ⟨x', h1, h2, -⟩ := (fails_iff hn hS hQ low hx).1 h
  exact absurd h2 (not_lt.2 (least x' h1))

omit hS hQ low in

theorem no_excuse (hH : StrictAntiOn H M) (hlow : ∀ x ∈ M, H x ≤ P x) {x' : ℝ} (hx : x ∈ M) (hx' : x' ∈ M) (h : x' < x) :
    ¬ Weak univ ![1, n] ![H x, P x] ![H x', P x'] := by
  have h1 := hH hx' hx h
  refine HigherMinimum.Higher.not_weak ⟨fun i _ => ?_, 0, mem_univ _, fun j _ => ?_⟩
  · fin_cases i
    · exact one_pos
    · exact hn
  · fin_cases j
    · exact h1
    · exact h1.trans_le (hlow x' hx')

end Burden

section Bar

variable {ι : Type*} [Fintype ι] {m J g o h : ι → ℝ}

theorem loss_outweighs {φ : ℝ → ℝ} (hφ : Chooser φ) {j g o h : ℝ} (h0 : 0 ≤ h) (hg : h ≤ g) (ho : j - g ≤ o) :
    φ (j - g) + φ (o + h) ≤ φ j + φ o := by
  have h1 := Chooser.secant_le' hφ (x₁ := j - g) (y₁ := j - g + h) (x₂ := o) (y₂ := o + h) (by linarith) (by linarith) ho (by linarith)
  have h2 : φ (j - g + h) ≤ φ j := hφ.1 (by linarith)
  rcases h0.eq_or_lt with e | hp
  · subst e; rw [add_zero]; linarith [hφ.1 (show j - g ≤ j by linarith)]
  · have h3 : (φ (o + h) - φ o) * h ≤ (φ (j - g + h) - φ (j - g)) * h := by
      calc _ = (φ (o + h) - φ o) * (j - g + h - (j - g)) := by ring
        _ ≤ _ := h1
        _ = _ := by ring
    have h4 := le_of_mul_le_mul_right h3 hp
    linarith

theorem shorter_superior (hm : ∀ i, 0 ≤ m i) (h0 : ∀ i, 0 ≤ h i) (hg : ∀ i, h i ≤ g i) (ho : ∀ i, J i - g i ≤ o i)
    (hs : ∃ i, 0 < m i ∧ h i < g i) :
    Sup univ (Sum.elim m m) (Sum.elim J o) (Sum.elim (fun i => J i - g i) fun i => o i + h i) := by
  refine ⟨fun φ hφ => ?_, id, chooser_id, ?_⟩
  · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← sum_add_distrib]
    exact sum_le_sum fun i _ => by nlinarith [mul_le_mul_of_nonneg_left (loss_outweighs hφ (h0 i) (hg i) (ho i)) (hm i)]
  · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← sum_add_distrib, id]
    obtain ⟨i, h1, h2⟩ := hs
    exact sum_lt_sum (fun i _ => by nlinarith [mul_le_mul_of_nonneg_left (hg i) (hm i)]) ⟨i, mem_univ _, by nlinarith [mul_lt_mul_of_pos_left h2 h1]⟩

theorem longer_not_justified {W : World} {C : Contract W} {short long : C.Law} (hf : short ∈ C.feasible)
    (hL : OnLots C (C.welfare short) (C.welfare long) univ (Sum.elim m m) (Sum.elim J o) (Sum.elim (fun i => J i - g i) fun i => o i + h i))
    (hm : ∀ i, 0 ≤ m i) (h0 : ∀ i, 0 ≤ h i) (hg : ∀ i, h i ≤ g i) (ho : ∀ i, J i - g i ≤ o i) (hs : ∃ i, 0 < m i ∧ h i < g i) :
    ¬ C.Justified long :=
  fun hj => hj.2 short hf ((FiniteLots.superior_iff hL).2 (shorter_superior hm h0 hg ho hs))

end Bar

section Sides

variable {a b L v : ℝ}

def sideWeights (v : ℝ) : Fin 4 → ℝ := ![v, v, 1 - v, 1 - v]

def stays (a b L : ℝ) : Fin 4 → ℝ := ![a - L, b, a, b - L]

def moved (a b L : ℝ) : Fin 4 → ℝ := ![a, b - L, a - L, b]

theorem difference (φ : ℝ → ℝ) : ∑ i, sideWeights v i * φ (moved a b L i) - ∑ i, sideWeights v i * φ (stays a b L i) =
    (2 * v - 1) * ((φ a - φ (a - L)) - (φ b - φ (b - L))) := by
  simp [sideWeights, stays, moved, Fin.sum_univ_four]
  ring

theorem lower_loses_more {φ : ℝ → ℝ} (hφ : Chooser φ) (hL : 0 < L) (hab : a ≤ b) : φ b - φ (b - L) ≤ φ a - φ (a - L) := by
  have h := Chooser.secant_le' hφ (x₁ := a - L) (y₁ := a) (x₂ := b - L) (y₂ := b) (by linarith) (by linarith) (by linarith) hab
  have h1 : (φ b - φ (b - L)) * L ≤ (φ a - φ (a - L)) * L := by
    calc _ = (φ b - φ (b - L)) * (a - (a - L)) := by ring
      _ ≤ _ := h
      _ = _ := by ring
  exact le_of_mul_le_mul_right h1 hL

theorem capped_strict (hL : 0 < L) (hab : a < b) : min b a - min (b - L) a < min a a - min (a - L) a := by
  rw [min_eq_right hab.le, min_self, min_eq_left (by linarith : a - L ≤ a)]
  have : a - L < min (b - L) a := lt_min (by linarith) (by linarith)
  linarith

theorem moved_superior (hL : 0 < L) (hab : a < b) (hv : 1 / 2 < v) : Sup univ (sideWeights v) (moved a b L) (stays a b L) := by
  refine ⟨fun φ hφ => ?_, fun z => min z a, chooser_min a, ?_⟩
  · have := difference (a := a) (b := b) (L := L) (v := v) φ
    nlinarith [mul_nonneg (by linarith : 0 ≤ 2 * v - 1) (sub_nonneg.2 (lower_loses_more hφ hL hab.le))]
  · have := difference (a := a) (b := b) (L := L) (v := v) fun z => min z a
    have h2 := mul_pos (by linarith : 0 < 2 * v - 1) (sub_pos.2 (capped_strict hL hab))
    simp only at this h2 ⊢
    linarith

theorem left_superior (hL : 0 < L) (hab : a < b) (hv : v < 1 / 2) : Sup univ (sideWeights v) (stays a b L) (moved a b L) := by
  refine ⟨fun φ hφ => ?_, fun z => min z a, chooser_min a, ?_⟩
  · have := difference (a := a) (b := b) (L := L) (v := v) φ
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - 2 * v) (sub_nonneg.2 (lower_loses_more hφ hL hab.le))]
  · have := difference (a := a) (b := b) (L := L) (v := v) fun z => min z a
    have h2 := mul_pos (by linarith : 0 < 1 - 2 * v) (sub_pos.2 (capped_strict hL hab))
    simp only at this h2 ⊢
    linarith

theorem same_line (h : v = 1 / 2 ∨ a = b) (φ : ℝ → ℝ) :
    ∑ i, sideWeights v i * φ (moved a b L i) = ∑ i, sideWeights v i * φ (stays a b L i) := by
  have := difference (a := a) (b := b) (L := L) (v := v) φ
  rcases h with rfl | rfl
  · linarith [this, show (2 * (1 / 2 : ℝ) - 1) * ((φ a - φ (a - L)) - (φ b - φ (b - L))) = 0 by ring]
  · linarith [this, show (2 * v - 1) * ((φ a - φ (a - L)) - (φ a - φ (a - L))) = 0 by ring]

theorem move_iff {W : World} {C : Contract W} {move leave : C.Law} (hL : 0 < L) (hab : a < b)
    (h : OnLots C (C.welfare move) (C.welfare leave) univ (sideWeights v) (moved a b L) (stays a b L)) :
    C.Superior move leave ↔ 1 / 2 < v := by
  rw [FiniteLots.superior_iff h]
  refine ⟨fun hs => ?_, moved_superior hL hab⟩
  by_contra hc
  rcases (not_lt.1 hc).lt_or_eq with h1 | h1
  · exact hs.not_symm (left_superior hL hab h1)
  · obtain ⟨-, φ, -, hlt⟩ := hs
    exact absurd (same_line (a := a) (b := b) (L := L) (Or.inl h1) φ) (ne_of_gt hlt)

end Sides

end Lex.BurdensAndBars
