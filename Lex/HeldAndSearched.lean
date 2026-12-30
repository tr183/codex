import Lex.UnequalPayers
import Lex.OneLineCases

namespace Lex.HeldAndSearched

open Finset Contract FiniteLots

variable {ι κ : Type*} {P : Finset ι} {w x y : ι → ℝ}

theorem low_gain_refuses {z : ℝ} (hw : ∀ i ∈ P, 0 ≤ w i) {j : ι} (hj : j ∈ P) (hwj : 0 < w j) (low : y j < z) (up : y j < x j) (high : ∀ i ∈ P, x i < y i → z ≤ x i) : ¬ Weak P w y x := by
  intro H
  refine absurd (H _ (chooser_min z)) (not_le.2 (sum_lt_sum (fun i hi => mul_le_mul_of_nonneg_left ?_ (hw i hi)) ⟨j, hj, mul_lt_mul_of_pos_left ?_ hwj⟩))
  · rcases lt_or_ge (x i) (y i) with c | c
    · exact (min_le_right _ _).trans_eq (min_eq_right (high i hi c)).symm
    · exact min_le_min_right _ c
  · rw [min_eq_left low.le]; exact lt_min up low

theorem review_iff {I : Finset ι} {J : Finset κ} {w d g : ι → ℝ} {v p c : κ → ℝ} (hw : ∀ i ∈ I, 0 < w i) (hv : ∀ k ∈ J, 0 < v k) (hg : ∀ i ∈ I, 0 ≤ g i) (hc : ∀ k ∈ J, 0 ≤ c k) (above : ∀ i ∈ I, ∀ k ∈ J, d i ≤ p k - c k ∧ d i + g i ≤ p k) :
    (∀ φ, Chooser φ → ∑ k ∈ J, v k * (φ (p k) - φ (p k - c k)) ≤ ∑ i ∈ I, w i * (φ (d i + g i) - φ (d i))) ↔ ∑ k ∈ J, v k * c k ≤ ∑ i ∈ I, w i * g i :=
  UnequalPayers.high_payers_iff hw hv hg hc above

example : ¬ Weak (univ : Finset (Fin 3)) (fun _ => 1) ![0, 6, 6] ![4, 5, 5] :=
  low_gain_refuses (z := 5) (j := 0) (fun _ _ => zero_le_one) (mem_univ _) one_pos (by norm_num) (by norm_num) fun i _ h => by
    fin_cases i
    · exact absurd h (by norm_num)
    · exact le_rfl
    · exact le_rfl

theorem hearing_suffers_less {J : Finset κ} {v p c : κ → ℝ} {θ r r' σ : ℝ} (hr : r' < r) (hσ : 0 < σ) (line : ∀ k ∈ J, θ ≤ p k - c k) (hc : ∀ k ∈ J, 0 ≤ c k) :
    (∀ φ, Chooser φ → r * φ (-σ) + (1 - r) * φ 0 + ∑ k ∈ J, v k * φ (min (p k - θ) 0) ≤ r' * φ (-σ) + (1 - r') * φ 0 + ∑ k ∈ J, v k * φ (min (p k - c k - θ) 0)) ∧
      r * (-σ) + (1 - r) * 0 + ∑ k ∈ J, v k * min (p k - θ) 0 < r' * (-σ) + (1 - r') * 0 + ∑ k ∈ J, v k * min (p k - c k - θ) 0 := by
  have e : ∀ φ : ℝ → ℝ, ∑ k ∈ J, v k * φ (min (p k - θ) 0) = ∑ k ∈ J, v k * φ (min (p k - c k - θ) 0) := fun φ => sum_congr rfl fun k hk => by
    rw [min_eq_right (by linarith [line k hk, hc k hk] : (0 : ℝ) ≤ p k - θ), min_eq_right (by linarith [line k hk] : (0 : ℝ) ≤ p k - c k - θ)]
  constructor
  · intro φ hφ
    rw [e φ]
    have : φ (-σ) ≤ φ 0 := hφ.1 (by linarith)
    nlinarith [mul_nonneg (sub_pos.2 hr).le (sub_nonneg.2 this)]
  · have := e id
    simp only [id] at this
    rw [this]
    nlinarith [mul_pos (sub_pos.2 hr) hσ]

example : 1 / 5 * (-4 : ℝ) + (1 - 1 / 5) * 0 + ∑ _k ∈ ({()} : Finset Unit), (1 : ℝ) * min (5 - 3) 0 < 1 / 10 * (-4) + (1 - 1 / 10) * 0 + ∑ _k ∈ ({()} : Finset Unit), (1 : ℝ) * min (5 - 2 - 3) 0 :=
  (hearing_suffers_less (J := ({()} : Finset Unit)) (v := fun _ => 1) (p := fun _ => 5) (c := fun _ => 2) (θ := 3) (by norm_num) (by norm_num) (fun _ _ => by norm_num) (fun _ _ => by norm_num)).2

theorem no_least_search {a c τ t : ℝ} (hc : 0 ≤ c) (ht : τ < t) :
    ∃ t', τ < t' ∧ t' < t ∧ (∀ φ, Chooser φ → t * φ (a - c) + (1 - t) * φ a ≤ t' * φ (a - c) + (1 - t') * φ a) ∧ (0 < c → t * (a - c) + (1 - t) * a < t' * (a - c) + (1 - t') * a) := by
  refine ⟨(τ + t) / 2, by linarith, by linarith, fun φ hφ => ?_, fun h => ?_⟩
  · have : φ (a - c) ≤ φ a := hφ.1 (by linarith)
    nlinarith [mul_nonneg (sub_pos.2 ht).le (sub_nonneg.2 this)]
  · nlinarith [mul_pos (sub_pos.2 ht) h]

theorem pressed_voter {I : Finset ι} {d : ι → ℝ} {g h L : ℝ} (hI : I.Nonempty) (hg : 0 ≤ g) (hL : 0 ≤ L) (above : ∀ i ∈ I, d i ≤ h - L) (gains : L ≤ I.card * g) {φ : ℝ → ℝ} (hφ : Chooser φ) :
    ∑ i ∈ I, φ (d i) + φ h ≤ ∑ i ∈ I, φ (d i + g) + φ (h - L) := by
  have one : (1 : ℝ) ≤ I.card := by exact_mod_cast hI.card_pos
  have each : ∀ i ∈ I, min g L ≤ 1 * (min (d i + g) h - min (d i) h) := fun i hi => by
    have := above i hi
    rw [one_mul, min_eq_left (by linarith : d i ≤ h)]
    rcases le_total (d i + g) h with a | a
    · rw [min_eq_left a]; linarith [min_le_left g L]
    · rw [min_eq_right a]; linarith [min_le_right g L]
  have total := sum_le_sum each
  rw [sum_const, nsmul_eq_mul] at total
  have enough : L ≤ I.card * min g L := by
    rcases le_total g L with a | a
    · rwa [min_eq_left a]
    · rw [min_eq_right a]; nlinarith
  have key := UnequalPayers.of_lowest_payer (I := I) (J := (univ : Finset (Fin 1))) (w := fun _ => 1) (d := d) (g := fun _ => g) (v := fun _ => 1) (y := fun _ => h) (c := fun _ => L) (m := h)
    (fun _ _ => one_pos) (fun _ _ => one_pos) (fun _ _ => hg) (fun _ _ => hL) (fun i hi _ _ => above i hi) (fun _ _ => le_rfl)
    (by rw [univ_unique, sum_singleton, one_mul]; exact enough.trans total) φ hφ
  simp only [univ_unique, sum_singleton, one_mul, sum_sub_distrib] at key
  linarith

example (φ : ℝ → ℝ) (h : Chooser φ) : ∑ _i ∈ (univ : Finset (Fin 3)), φ 2 + φ 6 ≤ ∑ _i ∈ (univ : Finset (Fin 3)), φ (2 + 1) + φ (6 - 3) :=
  pressed_voter (I := (univ : Finset (Fin 3))) (d := fun _ => 2) univ_nonempty (by norm_num) (by norm_num) (fun _ _ => by norm_num) (by norm_num) h

theorem menu_without_beaten {W : World} {C : Contract W} {a b c : C.Law} (h : C.Superior a b) (l : C.Law) :
    (l ∈ ({a, b, c} : Set C.Law) ∧ ∀ l' ∈ ({a, b, c} : Set C.Law), ¬ C.Superior l' l) ↔ (l ∈ ({a, c} : Set C.Law) ∧ ∀ l' ∈ ({a, c} : Set C.Law), ¬ C.Superior l' l) := by
  constructor
  · rintro ⟨hl, H⟩
    refine ⟨?_, fun l' hl' => H l' (hl'.elim Or.inl fun e => Or.inr (Or.inr e))⟩
    rcases hl with e | e | e
    · exact Or.inl e
    · exact absurd (e ▸ h) (H a (Or.inl rfl))
    · exact Or.inr e
  · rintro ⟨hl, H⟩
    refine ⟨hl.elim Or.inl fun e => Or.inr (Or.inr e), ?_⟩
    intro l' hl' k
    rcases hl' with e | e | e
    · exact H l' (Or.inl e) k
    · exact H a (Or.inl rfl) (Contract.superior_trans h (e ▸ k))
    · exact H l' (Or.inr e) k

theorem mars_round_trip {d : ℝ} (hd : 54600000 ≤ d) : 360 < 2 * (d / (299792458 / 1000)) := by
  rw [← mul_div_assoc, lt_div_iff₀ (by norm_num)]
  linarith

example : VotesForReview.blindLoss (3 / 4) 0 1 (1 / 100) < VotesForReview.seqLoss (1 / 2) 0 1 (1 / 100) := by decide +kernel

end Lex.HeldAndSearched
