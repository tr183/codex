import Lex.LinesOfForceAndSearch
import Lex.HigherMinimum

namespace Lex.VotesAndSeats

open Finset Contract FiniteLots

section Amendment

variable {ι : Type*} [Fintype ι] {π F r r' : ι → ℝ} {W a b w : ℝ}

noncomputable def gain (π F : ι → ℝ) (W a b w : ℝ) (r r' : ι → ℝ) (φ : ℝ → ℝ) : ℝ :=
  ∑ c, π c * (r' c - r c) * (F c * (φ w - φ (w - b)) - (W - F c) * (φ w - φ (w - a)))

def Beats (π F : ι → ℝ) (W a b w : ℝ) (r' r : ι → ℝ) : Prop :=
  (∀ φ, Chooser φ → 0 ≤ gain π F W a b w r r' φ) ∧ ∃ φ, Chooser φ ∧ 0 < gain π F W a b w r r' φ

def Left (π F : ι → ℝ) (W a b w : ℝ) (r : ι → ℝ) : Prop :=
  ∀ r' : ι → ℝ, (∀ c, r' c ∈ Set.Icc (0 : ℝ) 1) → ¬ Beats π F W a b w r' r

noncomputable def meanPart (π F : ι → ℝ) (W a b : ℝ) (r r' : ι → ℝ) : ℝ := ∑ c, π c * (r' c - r c) * (F c * b - (W - F c) * a)

noncomputable def lowPart (π F : ι → ℝ) (W : ℝ) (r r' : ι → ℝ) : ℝ := ∑ c, π c * (r' c - r c) * (-(W - F c))

theorem gain_eq (hb : 0 < b) (φ : ℝ → ℝ) : gain π F W a b w r r' φ = (φ w - φ (w - b)) / b * meanPart π F W a b r r' +
    ((φ w - φ (w - a)) - a * ((φ w - φ (w - b)) / b)) * lowPart π F W r r' := by
  unfold gain meanPart lowPart
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun c _ => ?_
  have : φ w - φ (w - b) = (φ w - φ (w - b)) / b * b := by field_simp
  set B := (φ w - φ (w - b)) / b
  rw [this]; ring

theorem beats_iff (hb : 0 < b) (hba : b < a) : Beats π F W a b w r' r ↔
    0 ≤ meanPart π F W a b r r' ∧ 0 ≤ lowPart π F W r r' ∧ (0 < meanPart π F W a b r r' ∨ 0 < lowPart π F W r r') := by
  have e1 : gain π F W a b w r r' id = meanPart π F W a b r r' := by
    rw [gain_eq hb]; simp only [id, sub_sub_cancel]; field_simp; ring
  have e2 : gain π F W a b w r r' (fun z => min z (w - b)) = (a - b) * lowPart π F W r r' := by
    rw [gain_eq hb]
    simp only [min_self]
    rw [min_eq_right (by linarith : w - b ≤ w), min_eq_left (by linarith : w - a ≤ w - b)]; simp
  have hab : 0 < a - b := by linarith
  have pos : ∀ φ, Chooser φ → 0 ≤ (φ w - φ (w - b)) / b ∧ 0 ≤ (φ w - φ (w - a)) - a * ((φ w - φ (w - b)) / b) := fun φ hφ => by
    have h1 : 0 ≤ φ w - φ (w - b) := sub_nonneg.2 (hφ.1 (by linarith))
    refine ⟨div_nonneg h1 hb.le, ?_⟩
    have h2 := LinesOfForceAndSearch.smaller_loss (w := w) hφ hb hba.le
    have : a * ((φ w - φ (w - b)) / b) = a * (φ w - φ (w - b)) / b := by ring
    rw [this, sub_nonneg, div_le_iff₀ hb]; linarith
  constructor
  · rintro ⟨h, φ, hφ, hs⟩
    have h1 := h id chooser_id
    have h2 := h _ (chooser_min (w - b))
    rw [e1] at h1; rw [e2] at h2
    have h3 : 0 ≤ lowPart π F W r r' := nonneg_of_mul_nonneg_right h2 hab
    refine ⟨h1, h3, ?_⟩
    by_contra hc
    push Not at hc
    rw [gain_eq hb, le_antisymm hc.1 h1, le_antisymm hc.2 h3] at hs
    simp at hs
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun φ hφ => ?_, ?_⟩
    · obtain ⟨p1, p2⟩ := pos φ hφ
      rw [gain_eq hb]; exact add_nonneg (mul_nonneg p1 h1) (mul_nonneg p2 h2)
    · rcases h3 with h3 | h3
      · exact ⟨id, chooser_id, by rw [e1]; exact h3⟩
      · exact ⟨_, chooser_min (w - b), by rw [e2]; exact mul_pos hab h3⟩

variable [DecidableEq ι]

theorem sum_update (x : ι → ℝ) (c : ι) (d : ℝ) :
    ∑ i, π i * (Function.update r c d i - r i) * x i = π c * (d - r c) * x c := by
  rw [sum_eq_single c (fun i _ hi => by rw [Function.update_of_ne hi]; ring) fun h => absurd (mem_univ _) h, Function.update_self]

theorem sum_update_two (x : ι → ℝ) {c c' : ι} (hc : c ≠ c') (d d' : ℝ) :
    ∑ i, π i * (Function.update (Function.update r c d) c' d' i - r i) * x i = π c * (d - r c) * x c + π c' * (d' - r c') * x c' := by
  have h1 : ∀ i, π i * (Function.update (Function.update r c d) c' d' i - r i) * x i =
      (if i = c then π c * (d - r c) * x c else 0) + if i = c' then π c' * (d' - r c') * x c' else 0 := fun i => by
    by_cases h : i = c'
    · subst h; simp [hc.symm]
    · by_cases h' : i = c
      · subst h'; simp [h]
      · simp [h, h']
  rw [sum_congr rfl fun i _ => h1 i, sum_add_distrib]
  simp

theorem justified_iff (hπ : ∀ c, 0 < π c) (hF : ∀ c, F c ≤ W) (hF0 : ∀ c, 0 ≤ F c) (hW : 0 < W) (hb : 0 < b) (hba : b < a)
    (hr : ∀ c, r c ∈ Set.Icc (0 : ℝ) 1) : Left π F W a b w r ↔
      (∀ c, 0 < r c → a / (a + b) * W < F c) ∧ (∀ c, F c = W → r c = 1) ∧ ∀ c c', 0 < r c → F c < F c' → r c' = 1 := by
  have hab : 0 < a + b := by linarith
  constructor
  · intro h
    refine ⟨fun c h0 => ?_, fun c hc => ?_, fun c c' h0 hlt => ?_⟩
    · by_contra hn
      have hn : F c ≤ a / (a + b) * W := not_lt.1 hn
      have h1 : F c * (a + b) ≤ a * W := by
        have := mul_le_mul_of_nonneg_right hn hab.le
        rwa [show a / (a + b) * W * (a + b) = a * W by field_simp] at this
      refine h (Function.update r c 0) (fun i => ?_) ((beats_iff hb hba).2 ⟨?_, ?_, Or.inr ?_⟩)
      · by_cases e : i = c
        · subst e; rw [Function.update_self]; exact ⟨le_rfl, zero_le_one⟩
        · rw [Function.update_of_ne e]; exact hr i
      · unfold meanPart; rw [sum_update]
        nlinarith [mul_pos (hπ c) h0]
      · unfold lowPart; rw [sum_update]
        nlinarith [mul_pos (hπ c) h0, hF c]
      · unfold lowPart; rw [sum_update]
        have : F c < W := by nlinarith
        nlinarith [mul_pos (mul_pos (hπ c) h0) (sub_pos.2 this)]
    · by_contra hn
      have hlt : r c < 1 := lt_of_le_of_ne (hr c).2 hn
      refine h (Function.update r c 1) (fun i => ?_) ((beats_iff hb hba).2 ⟨?_, ?_, Or.inl ?_⟩)
      · by_cases e : i = c
        · subst e; rw [Function.update_self]; exact ⟨zero_le_one, le_rfl⟩
        · rw [Function.update_of_ne e]; exact hr i
      · unfold meanPart; rw [sum_update, hc]
        nlinarith [mul_pos (mul_pos (hπ c) (sub_pos.2 hlt)) (mul_pos hW hb)]
      · unfold lowPart; rw [sum_update, hc]; simp
      · unfold meanPart; rw [sum_update, hc]
        nlinarith [mul_pos (mul_pos (hπ c) (sub_pos.2 hlt)) (mul_pos hW hb)]
    · by_contra hn
      have h1 : r c' < 1 := lt_of_le_of_ne (hr c').2 hn
      have hne : c ≠ c' := fun e => by subst e; exact lt_irrefl _ hlt

      set ε := min (π c * r c) (π c' * (1 - r c')) with hε
      have hε0 : 0 < ε := lt_min (mul_pos (hπ c) h0) (mul_pos (hπ c') (by linarith))
      have e1 : ε / π c ≤ r c := (div_le_iff₀ (hπ c)).2 (by rw [mul_comm]; exact min_le_left _ _)
      have e2 : ε / π c' ≤ 1 - r c' := (div_le_iff₀ (hπ c')).2 (by rw [mul_comm]; exact min_le_right _ _)
      have e3 : 0 < ε / π c := div_pos hε0 (hπ c)
      have e4 : 0 < ε / π c' := div_pos hε0 (hπ c')
      have m1 : π c * (r c - ε / π c - r c) = -ε := by have := (hπ c).ne'; field_simp; ring
      have m2 : π c' * (r c' + ε / π c' - r c') = ε := by have := (hπ c').ne'; field_simp; ring
      refine h (Function.update (Function.update r c (r c - ε / π c)) c' (r c' + ε / π c')) (fun i => ?_)
        ((beats_iff hb hba).2 ⟨?_, ?_, Or.inr ?_⟩)
      · by_cases e : i = c'
        · subst e; rw [Function.update_self]; exact ⟨by linarith [(hr i).1], by linarith⟩
        · rw [Function.update_of_ne e]
          by_cases e' : i = c
          · subst e'; rw [Function.update_self]; exact ⟨by linarith, by linarith [(hr i).2]⟩
          · rw [Function.update_of_ne e']; exact hr i
      · unfold meanPart; rw [sum_update_two _ hne, m1, m2]
        nlinarith [mul_pos (mul_pos hε0 hab) (sub_pos.2 hlt)]
      · unfold lowPart; rw [sum_update_two _ hne, m1, m2]
        nlinarith [mul_pos hε0 (sub_pos.2 hlt)]
      · unfold lowPart; rw [sum_update_two _ hne, m1, m2]
        nlinarith [mul_pos hε0 (sub_pos.2 hlt)]
  · rintro ⟨h1, h2, h3⟩ r' hr' hB
    obtain ⟨b1, b2, b3⟩ := (beats_iff hb hba).1 hB

    obtain ⟨m, hm, key⟩ : ∃ m : ℝ, 0 < m ∧ ∀ c, (r' c - r c) * (F c * b - (W - F c) * (a + m)) ≤ 0 := by
      by_cases hex : ∃ c, 0 < r c ∧ F c < W
      · obtain ⟨c0, hc0, hmin⟩ := (univ.filter fun c => 0 < r c).exists_min_image F
          (by obtain ⟨c, hc, -⟩ := hex; exact ⟨c, by simp [hc]⟩)
        have hr0 : 0 < r c0 := (mem_filter.1 hc0).2
        have hF1 : F c0 < W := by
          obtain ⟨c, hc, hcW⟩ := hex
          exact (hmin c (by simp [hc])).trans_lt hcW
        have hd : 0 < W - F c0 := by linarith
        have hthr := h1 c0 hr0
        have hthr' : a * W < F c0 * (a + b) := by
          have := mul_lt_mul_of_pos_right hthr hab
          rwa [show a / (a + b) * W * (a + b) = a * W by field_simp] at this
        refine ⟨F c0 * b / (W - F c0) - a, ?_, fun c => ?_⟩
        · rw [sub_pos, lt_div_iff₀ hd]; nlinarith
        · have e : (W - F c0) * (F c0 * b / (W - F c0)) = F c0 * b := by field_simp
          set k := F c0 * b / (W - F c0) with hk
          have hk0 : 0 ≤ k := div_nonneg (mul_nonneg (hF0 c0) hb.le) hd.le
          rw [show a + (k - a) = k by ring]
          have e' : F c * b - (W - F c) * k = (F c - F c0) * (b + k) := by linarith
          rw [e']
          have hbk : 0 < b + k := by linarith
          rcases lt_trichotomy (F c) (F c0) with h | h | h
          · have hz : r c = 0 := by
              by_contra hn
              have : 0 < r c := lt_of_le_of_ne (hr c).1 (Ne.symm hn)
              exact absurd (hmin c (by simp [this])) (not_le.2 h)
            rw [hz, sub_zero]
            exact mul_nonpos_of_nonneg_of_nonpos (hr' c).1 (by nlinarith)
          · rw [h]; simp
          · rw [h3 c0 c hr0 h]
            exact mul_nonpos_of_nonpos_of_nonneg (by linarith [(hr' c).2]) (by nlinarith)
      · push Not at hex

        have hz : ∀ c, F c < W → r c = 0 := fun c hc => by
          by_contra hn
          exact absurd (hex c (lt_of_le_of_ne (hr c).1 (Ne.symm hn))) (not_le.2 hc)
        set m := ∑ c, (if F c < W then W * b / (W - F c) else 0) + 1 with hm
        have hnn : ∀ c ∈ (univ : Finset ι), 0 ≤ (if F c < W then W * b / (W - F c) else 0) := fun c _ => by
          split_ifs with h
          · exact div_nonneg (by positivity) (by linarith)
          · exact le_rfl
        refine ⟨m, by linarith [sum_nonneg hnn], fun c => ?_⟩
        rcases (hF c).lt_or_eq with h | h
        · rw [hz c h, sub_zero]
          refine mul_nonpos_of_nonneg_of_nonpos (hr' c).1 ?_
          have h4 := single_le_sum hnn (mem_univ c)
          rw [ite_eq_left h] at h4
          have hd : 0 < W - F c := by linarith
          have h5 : W * b / (W - F c) ≤ a + m := by linarith
          rw [div_le_iff₀ hd] at h5
          nlinarith [mul_le_mul_of_nonneg_right (hF c) hb.le]
        · rw [h2 c h, h]
          have := (hr' c).2
          have hWb : 0 < W * b := mul_pos hW hb
          nlinarith
    have hsum : meanPart π F W a b r r' + m * lowPart π F W r r' ≤ 0 := by
      unfold meanPart lowPart
      rw [mul_sum, ← sum_add_distrib]
      refine sum_nonpos fun c _ => ?_
      have := mul_nonpos_of_nonneg_of_nonpos (hπ c).le (key c)
      linarith
    rcases b3 with h | h
    · nlinarith [mul_nonneg hm.le b2]
    · nlinarith [mul_pos hm h]

end Amendment

section Seats

variable {ι : Type*} [Fintype ι] {n : ι → ℝ} {s t : ι → ℕ} {x : ℝ}

theorem adams_best (hn : ∀ i, 0 < n i) (hx : 0 < x) (hs : ∀ i, n i ≤ x * s i) (hs' : ∀ i, x * ((s i : ℝ) - 1) ≤ n i)
    (hsum : ∑ i, t i = ∑ i, s i) (hne : t ≠ s) : ∃ i, ∀ j, (t i : ℝ) / n i ≤ s j / n j := by
  obtain ⟨i, hi⟩ : ∃ i, t i < s i := by
    by_contra hc
    push Not at hc
    exact hne (funext fun i => ((sum_eq_sum_iff_of_le fun i _ => hc i).1 hsum.symm i (mem_univ _)).symm)
  refine ⟨i, fun j => ?_⟩
  have h1 : (t i : ℝ) ≤ s i - 1 := by
    have : t i + 1 ≤ s i := hi
    have : ((t i + 1 : ℕ) : ℝ) ≤ s i := by exact_mod_cast this
    push_cast at this; linarith
  have h2 : (t i : ℝ) / n i ≤ 1 / x := by
    rw [div_le_div_iff₀ (hn i) hx]; nlinarith [hs' i, mul_le_mul_of_nonneg_left h1 hx.le]
  have h3 : 1 / x ≤ s j / n j := by
    rw [div_le_div_iff₀ hx (hn j)]; linarith [hs j]
  exact h2.trans h3

theorem adams_strict (hn : ∀ i, 0 < n i) (hx : 0 < x) (hs : ∀ i, n i ≤ x * s i) (hs' : ∀ i, x * ((s i : ℝ) - 1) < n i)
    (hsum : ∑ i, t i = ∑ i, s i) (hne : t ≠ s) : ∃ i, ∀ j, (t i : ℝ) / n i < s j / n j := by
  obtain ⟨i, hi⟩ : ∃ i, t i < s i := by
    by_contra hc
    push Not at hc
    exact hne (funext fun i => ((sum_eq_sum_iff_of_le fun i _ => hc i).1 hsum.symm i (mem_univ _)).symm)
  refine ⟨i, fun j => ?_⟩
  have h1 : (t i : ℝ) ≤ s i - 1 := by
    have : ((t i + 1 : ℕ) : ℝ) ≤ s i := by exact_mod_cast (show t i + 1 ≤ s i from hi)
    push_cast at this; linarith
  have h2 : (t i : ℝ) / n i < 1 / x := by
    rw [div_lt_div_iff₀ (hn i) hx]; nlinarith [hs' i, mul_le_mul_of_nonneg_left h1 hx.le]
  have h3 : 1 / x ≤ s j / n j := by
    rw [div_le_div_iff₀ hx (hn j)]; linarith [hs j]
  exact h2.trans_le h3

theorem adams_higher {κ : Type*} {P : Finset κ} {w X Y : κ → ℝ} {v : ℝ → ℝ} (list : κ → ι) (hv : StrictMono v)
    (hw : ∀ k ∈ P, 0 < w k) (hX : ∀ k ∈ P, v (s (list k) / n (list k)) ≤ X k)
    (hY : ∀ i, ∃ k ∈ P, list k = i ∧ Y k = v (t i / n i)) (hn : ∀ i, 0 < n i) (hx : 0 < x) (hs : ∀ i, n i ≤ x * s i)
    (hs' : ∀ i, x * ((s i : ℝ) - 1) < n i) (hsum : ∑ i, t i = ∑ i, s i) (hne : t ≠ s) : HigherMinimum.Higher P w X Y := by
  obtain ⟨i, hi⟩ := adams_strict hn hx hs hs' hsum hne
  obtain ⟨k, hk, -, e⟩ := hY i
  exact ⟨hw, k, hk, fun j hj => e ▸ (hv (hi _)).trans_le (hX j hj)⟩

end Seats

section Council

variable {σ κ : Type*} [Fintype σ] [Fintype κ] [DecidableEq κ] {μ pro con : σ → ℝ} {d : σ → κ} {ρ : κ → Bool}

noncomputable def lost (μ pro con : σ → ℝ) (d : σ → κ) (ρ : κ → Bool) : ℝ := ∑ S, μ S * if ρ (d S) then con S else pro S

noncomputable def margin (μ pro con : σ → ℝ) (d : σ → κ) (k : κ) : ℝ := ∑ S with d S = k, μ S * (pro S - con S)

theorem lost_eq (ρ : κ → Bool) : lost μ pro con d ρ = ∑ S, μ S * pro S - ∑ k, if ρ k then margin μ pro con d k else 0 := by
  have h1 : ∀ k, (if ρ k then margin μ pro con d k else 0) = ∑ S with d S = k, μ S * if ρ (d S) then pro S - con S else 0 := fun k => by
    unfold margin
    split_ifs with h
    · exact sum_congr rfl fun S hS => by rw [(mem_filter.1 hS).2, h]; simp
    · refine (sum_eq_zero fun S hS => ?_).symm
      rw [(mem_filter.1 hS).2]; simp [h]
  rw [sum_congr rfl fun k _ => h1 k, sum_fiberwise, ← sum_sub_distrib]
  unfold lost
  exact sum_congr rfl fun S _ => by split_ifs <;> ring

theorem best_rule (hρ : ∀ k, ρ k = true ↔ 0 < margin μ pro con d k) (ρ' : κ → Bool) :
    lost μ pro con d ρ ≤ lost μ pro con d ρ' := by
  rw [lost_eq, lost_eq]
  refine sub_le_sub_left (sum_le_sum fun k _ => ?_) _
  by_cases h : ρ k = true
  · rw [ite_eq_left h]
    split_ifs
    · exact le_rfl
    · exact ((hρ k).1 h).le
  · rw [ite_eq_right h]
    split_ifs
    · exact not_lt.1 fun hc => h ((hρ k).2 hc)
    · exact le_rfl

theorem best_for_all {w a : ℝ} (ha : 0 ≤ a) (hρ : ∀ k, ρ k = true ↔ 0 < margin μ pro con d k) (ρ' : κ → Bool) {φ : ℝ → ℝ}
    (hφ : Chooser φ) :
    ∑ S, μ S * (if ρ' (d S) then pro S * φ w + con S * φ (w - a) else pro S * φ (w - a) + con S * φ w) ≤
      ∑ S, μ S * (if ρ (d S) then pro S * φ w + con S * φ (w - a) else pro S * φ (w - a) + con S * φ w) := by
  have key : ∀ r : κ → Bool, ∑ S, μ S * (if r (d S) then pro S * φ w + con S * φ (w - a) else pro S * φ (w - a) + con S * φ w) =
      (∑ S, μ S * (pro S + con S)) * φ w - (φ w - φ (w - a)) * lost μ pro con d r := fun r => by
    unfold lost
    rw [sum_mul, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun S _ => by split_ifs <;> ring
  rw [key, key]
  have h1 : 0 ≤ φ w - φ (w - a) := sub_nonneg.2 (hφ.1 (by linarith))
  linarith [mul_le_mul_of_nonneg_left (best_rule hρ ρ') h1]

theorem weights_of_margins {m : ℕ} {d : σ → Fin m → Bool} {c : Fin m → ℝ} {f : (Fin m → Bool) → ℝ} (hf : ∀ k, 0 < f k)
    (h : ∀ k, margin μ pro con d k = f k * ∑ j, if k j then c j else -c j) (ρ' : (Fin m → Bool) → Bool) :
    lost μ pro con d (fun k => decide (0 < ∑ j, if k j then c j else -c j)) ≤ lost μ pro con d ρ' :=
  best_rule (fun k => by rw [decide_eq_true_iff, h k]; exact (mul_pos_iff_of_pos_left (hf k)).symm) ρ'

end Council

end Lex.VotesAndSeats
