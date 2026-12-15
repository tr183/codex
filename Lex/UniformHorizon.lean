import Lex.Axioms

namespace Lex.UniformHorizon

open Filter Finset

variable {W : World} (C : Contract W)

def OldPrefers (l l' : C.Law) : Prop :=
  ∀ φ, Chooser φ → ∀ᶠ T in atTop, C.value T φ l' ≤ C.value T φ l

def OldSuperior (l l' : C.Law) : Prop :=
  OldPrefers C l l' ∧ ∃ φ, Chooser φ ∧ ∀ᶠ T in atTop, C.value T φ l' < C.value T φ l

def UPrefers (l l' : C.Law) : Prop :=
  ∀ᶠ T in atTop, ∀ φ, Chooser φ → C.value T φ l' ≤ C.value T φ l

def USuperior (l l' : C.Law) : Prop :=
  UPrefers C l l' ∧ ∃ φ, Chooser φ ∧ ∀ᶠ T in atTop, C.value T φ l' < C.value T φ l

noncomputable def wl (t : ℕ) : ℝ := if t = 0 then 0 else 1
noncomputable def wl' (t : ℕ) : ℝ := 1 / ((t : ℝ) + 1)

theorem chooser_le_chord {φ : ℝ → ℝ} (hφ : Chooser φ) {x : ℝ} (hx : 0 ≤ x) :
    φ x ≤ φ 0 + x * (φ 0 - φ (-1)) := by
  have := Chooser.secant_le' hφ (x₁ := -1) (y₁ := 0) (x₂ := 0) (y₂ := x) (by norm_num) hx (by norm_num) hx
  linarith

noncomputable def gap (φ : ℝ → ℝ) (T : ℕ) : ℝ := ∑ t ∈ range (T + 1), (φ (wl t) - φ (wl' t))

theorem wl'_mem {t : ℕ} : 0 ≤ wl' t ∧ wl' t ≤ 1 := by
  unfold wl'
  have : (1 : ℝ) ≤ (t : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) t; linarith
  exact ⟨by positivity, by rw [div_le_one (by linarith)]; exact this⟩

theorem gap_succ (φ : ℝ → ℝ) (T : ℕ) : gap φ (T + 1) = gap φ T + (φ 1 - φ (wl' (T + 1))) := by
  simp [gap, Finset.sum_range_succ _ (T + 1), wl]

theorem gap_zero (φ : ℝ → ℝ) : gap φ 0 = φ 0 - φ 1 := by
  simp [gap, wl, wl']

theorem gap_mono {φ : ℝ → ℝ} (hφ : Chooser φ) : Monotone (gap φ) := by
  refine monotone_nat_of_le_succ fun T => ?_
  rw [gap_succ]
  have := hφ.1 (wl'_mem (t := T + 1)).2
  linarith

theorem gap_eventually {φ : ℝ → ℝ} (hφ : Chooser φ) :
    (∀ᶠ T in atTop, 0 ≤ gap φ T) ∧ (φ 0 < φ 1 → ∀ᶠ T in atTop, 0 < gap φ T) := by
  have hmono := gap_mono hφ
  have h01 : φ 0 ≤ φ 1 := hφ.1 zero_le_one
  set K := φ 0 - φ (-1) with hK
  have hK0 : 0 ≤ K := by have := hφ.1 (show (-1 : ℝ) ≤ 0 by norm_num); linarith

  suffices hs : φ 0 < φ 1 → ∀ᶠ T in atTop, 0 < gap φ T by
    refine ⟨?_, hs⟩
    rcases h01.lt_or_eq with h | h
    · exact (hs h).mono fun _ h => h.le
    · exact Eventually.of_forall fun T => by
        have := hmono (Nat.zero_le T); rw [gap_zero, h, sub_self] at this; exact this
  intro hlt
  set δ := φ 1 - φ 0 with hδ
  have hδ0 : 0 < δ := by linarith

  obtain ⟨N, hN⟩ := exists_nat_gt (2 * K / δ)
  have step : ∀ T, N ≤ T → gap φ T + δ / 2 ≤ gap φ (T + 1) := by
    intro T hT
    rw [gap_succ]
    have hx := (wl'_mem (t := T + 1)).1
    have hc := chooser_le_chord hφ hx
    have hT' : (N : ℝ) ≤ T := by exact_mod_cast hT
    have hpos : (0 : ℝ) < (T : ℝ) + 1 + 1 := by positivity
    have : wl' (T + 1) * K ≤ δ / 2 := by
      unfold wl'
      push_cast
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hpos]
      have : 2 * K / δ < (T : ℝ) + 1 + 1 := by linarith
      rw [div_lt_iff₀ hδ0] at this
      nlinarith
    nlinarith
  have big : ∀ k, gap φ N + k * (δ / 2) ≤ gap φ (N + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have := step (N + k) (Nat.le_add_right _ _)
      push_cast
      rw [← add_assoc]
      linarith
  refine eventually_atTop.2 ⟨N + 3, fun T hT => ?_⟩
  have h3 := big 3
  have h0 := hmono (Nat.zero_le N)
  rw [gap_zero] at h0
  have := hmono hT
  push_cast at h3
  linarith

structure Realises (l l' : C.Law) (s₀ : C.State) (e : ℕ ↪ W.Being) : Prop where
  hst : C.states = {s₀}
  hup : ∀ T, W.upto T = (range (T + 1)).map e
  hch : ∀ t, C.chance (e t) = 1
  hl : ∀ t, C.welfare l s₀ (e t) = wl t
  hl' : ∀ t, C.welfare l' s₀ (e t) = wl' t

variable {C}

theorem value_eq {l l' : C.Law} {s₀ : C.State} {e : ℕ ↪ W.Being} (R : Realises C l l' s₀ e) (T : ℕ)
    (φ : ℝ → ℝ) : C.value T φ l - C.value T φ l' = C.prob s₀ * gap φ T := by
  simp only [Contract.value, R.hst, Finset.sum_singleton, R.hup, Finset.sum_map, R.hch, R.hl, R.hl', mul_one,
    gap, Finset.mul_sum, ← Finset.sum_sub_distrib, mul_sub]

theorem oldSuperior {l l' : C.Law} {s₀ : C.State} {e : ℕ ↪ W.Being} (R : Realises C l l' s₀ e) :
    OldSuperior C l l' := by
  have hp := C.prob_pos s₀
  refine ⟨fun φ hφ => (gap_eventually hφ).1.mono fun T hT => ?_, id, chooser_id,
    ((gap_eventually chooser_id).2 (by norm_num)).mono fun T hT => ?_⟩
  · have := value_eq R T φ; nlinarith
  · have := value_eq R T id; nlinarith

theorem capped_prefers_l' {l l' : C.Law} {s₀ : C.State} {e : ℕ ↪ W.Being} (R : Realises C l l' s₀ e) (T : ℕ) :
    C.value T (fun x => min x (wl' T)) l < C.value T (fun x => min x (wl' T)) l' := by
  have hp := C.prob_pos s₀
  have hv := value_eq R T (fun x => min x (wl' T))
  have hc : 0 < wl' T := by unfold wl'; positivity
  have hc1 : wl' T ≤ 1 := wl'_mem.2
  have hg : gap (fun x => min x (wl' T)) T = - wl' T := by
    unfold gap
    rw [Finset.sum_range_succ']
    have : ∀ t ∈ range T, min (wl (t + 1)) (wl' T) - min (wl' (t + 1)) (wl' T) = 0 := by
      intro t ht
      have htT : t + 1 ≤ T := Finset.mem_range.1 ht
      have h1 : wl' T ≤ wl' (t + 1) := by
        unfold wl'
        apply one_div_le_one_div_of_le (by positivity)
        have : ((t + 1 : ℕ) : ℝ) ≤ T := by exact_mod_cast htT
        push_cast at this ⊢; linarith
      simp [wl, min_eq_right hc1, min_eq_right h1]
    rw [Finset.sum_congr rfl this, Finset.sum_const_zero, zero_add]
    have h0 : wl' 0 = 1 := by simp [wl']
    simp [wl, h0, min_eq_left hc.le, min_eq_right hc1]
  rw [hg] at hv
  nlinarith

theorem not_uPrefers {l l' : C.Law} {s₀ : C.State} {e : ℕ ↪ W.Being} (R : Realises C l l' s₀ e) :
    ¬ UPrefers C l l' := fun h => by
  obtain ⟨T, hT⟩ := h.exists
  exact absurd (hT _ (chooser_min (wl' T))) (not_le.2 (capped_prefers_l' R T))

theorem not_uSuperior {l l' : C.Law} {s₀ : C.State} {e : ℕ ↪ W.Being} (R : Realises C l l' s₀ e) :
    ¬ USuperior C l l' := fun h => not_uPrefers R h.1

theorem core_prefers_is (l l' : C.Law) : C.Prefers l l' ↔ UPrefers C l l' := Iff.rfl

theorem core_superior_is (l l' : C.Law) : C.Superior l l' ↔ USuperior C l l' := Iff.rfl

theorem prefers_old {l l' : C.Law} (h : C.Prefers l l') : OldPrefers C l l' :=
  fun φ hφ => h.apply φ hφ

theorem superior_old {l l' : C.Law} (h : C.Superior l l') : OldSuperior C l l' :=
  ⟨prefers_old h.1, h.2⟩

theorem not_superior {l l' : C.Law} {s₀ : C.State} {e : ℕ ↪ W.Being} (R : Realises C l l' s₀ e) :
    ¬ C.Superior l l' := not_uSuperior R

end Lex.UniformHorizon
