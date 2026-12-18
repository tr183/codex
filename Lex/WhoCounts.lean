import Mathlib

namespace Lex.WhoCounts

open Finset

section Groups

variable {α : Type*} [DecidableEq α]

theorem invented_add_inside (R T : Finset α) : (R \ T).card + (T ∩ R).card = R.card := by
  rw [inter_comm]; exact card_sdiff_add_card_inter R T

theorem total_split (R T : Finset α) : T.card = (T ∩ R).card + (T \ R).card := by
  rw [add_comm]; exact (card_sdiff_add_card_inter T R).symm

theorem agree_iff (R T : Finset α) : ((T ∩ R).card = R.card ∧ (T \ R).card = 0) ↔ R = T := by
  constructor
  · rintro ⟨h1, h2⟩
    have hTR : T ⊆ R := by
      rw [card_eq_zero, sdiff_eq_empty_iff_subset] at h2; exact h2
    have hsub : T ∩ R ⊆ R := inter_subset_right
    have heq : T ∩ R = R := eq_of_subset_of_card_le hsub (by omega)
    have hRT : R ⊆ T := by rw [← heq]; exact inter_subset_left
    exact Subset.antisymm hRT hTR
  · rintro rfl
    simp

end Groups

def filed : Finset ℕ := {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11}

def truth : Finset ℕ := {2, 4, 5, 6, 7, 8, 9, 10, 11, 13, 18}

def scope : Finset ℕ := {1, 12, 13}

def honestPath : List (Finset ℕ) :=
  [{2, 3, 4, 5, 12, 14, 15, 16, 17, 18, 19}, {2, 6, 7, 8, 9, 14, 15, 16, 17, 20},
   {1, 6, 7, 10, 11, 14, 15, 18, 19, 21}, {2, 8, 10, 21, 22, 23}, {9, 21}]

theorem false_clearance :
    truth ≠ filed ∧ truth.card = filed.card ∧
    (truth ∩ scope).card % 2 = (filed ∩ scope).card % 2 ∧
    honestPath.map (fun S => (truth ∩ S).card) = honestPath.map (fun S => (filed ∩ S).card) := by
  decide

theorem false_clearance_exposed :
    (truth ∩ filed).card = 9 ∧ (truth \ filed).card = 2 ∧ (filed \ truth).card = 2 := by
  decide

def dist {m : ℕ} (a b : Fin m → ℤ) : ℕ := (univ.filter (fun k => a k ≠ b k)).card

theorem dist_self {m : ℕ} (a : Fin m → ℤ) : dist a a = 0 := by simp [dist]

theorem one_change_detected {X : Type*} {m : ℕ} (A : X → Fin m → ℤ)
    (h : ∀ x y, x ≠ y → 2 ≤ dist (A x) (A y)) (x : X) (t : Fin m → ℤ) (ht : dist (A x) t = 1) :
    ∀ y, A y ≠ t := by
  intro y hy
  subst hy
  by_cases hxy : x = y
  · subst hxy; rw [dist_self] at ht; exact absurd ht (by norm_num)
  · have := h x y hxy; omega

theorem erasure_unique {X : Type*} {m : ℕ} (A : X → Fin m → ℤ)
    (h : ∀ x y, x ≠ y → 2 ≤ dist (A x) (A y)) (x y : X) (k₀ : Fin m)
    (hk : ∀ k, k ≠ k₀ → A x k = A y k) : x = y := by
  by_contra hxy
  have h2 := h x y hxy
  have hsub : univ.filter (fun k => A x k ≠ A y k) ⊆ {k₀} := by
    intro k hk'
    simp only [mem_filter, mem_univ, true_and] at hk'
    simp only [mem_singleton]
    by_contra hne; exact hk' (hk k hne)
  have := card_le_card hsub
  simp only [card_singleton] at this
  unfold dist at h2; omega

def fifteen : List (Finset ℕ) :=
  [{1, 5, 6, 7, 8, 11, 12, 17, 18, 19, 20, 21, 22, 23}, {2, 6, 9, 10, 13, 14, 18, 19, 21, 22},
   {3, 8, 10, 15, 16, 19}, {4, 12, 14, 16, 22}, {1, 2, 7, 8, 9, 10, 11, 12, 13, 14, 23},
   {1, 3, 5, 6, 10, 11, 12, 15, 16, 20, 21, 22}, {2, 3, 6, 8, 13, 14, 15, 16, 21, 22},
   {1, 4, 5, 6, 7, 8, 14, 16, 17, 18, 19}, {2, 4, 6, 9, 10, 12, 16, 18, 19}, {3, 4, 8, 10, 12, 14, 19, 22},
   {1, 2, 3, 11, 12, 13, 14, 15, 16, 19}, {1, 2, 4, 7, 8, 9, 10, 16, 22}, {1, 3, 4, 5, 6, 10, 14},
   {3, 4, 5, 7, 8, 10, 11, 12, 14, 15, 16, 17, 18, 20, 21, 23},
   {1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 17, 18, 22}]

def answers (T : Finset ℕ) : List ℕ := fifteen.map (fun S => (T ∩ S).card)

def listDist (a b : List ℕ) : ℕ := (List.zipWith (fun u v => if u = v then 0 else 1) a b).sum

theorem pair_answers :
    answers {5, 18} = [2, 1, 0, 0, 0, 1, 0, 2, 1, 0, 0, 0, 1, 2, 2] ∧
    answers {6, 17} = [2, 1, 0, 0, 0, 1, 1, 2, 1, 0, 0, 0, 1, 1, 2] ∧
    listDist ((answers {5, 18}).take 13) ((answers {6, 17}).take 13) = 1 ∧
    listDist (answers {5, 18}) (answers {6, 17}) = 2 := by
  decide

theorem mixed_ambiguous :
    listDist [2, 1, 0, 0, 0, 1, 0, 2, 1, 0, 0, 0, 1, 1, 2] (answers {5, 18}) = 1 ∧
    listDist [2, 1, 0, 0, 0, 1, 0, 2, 1, 0, 0, 0, 1, 1, 2] (answers {6, 17}) = 1 := by
  decide

def base : ℚ := 521 / 8 + 43 / 120

def publicOffer : ℚ := 263 / 4

def desk (n : ℕ) : ℚ := 1 / 25 + n * (1 / 50)

def restricted : ℚ := base + 2 * (1 / 25) + 1 / 25 + desk 5

def direct : ℚ := base + 3 * (1 / 25) + 13 * (1 / 50)

def screen (p : ℚ) : ℚ := base + 3 * (1 / 25) + 2 * (1 / 50) + p * (12 * (1 / 50))

theorem base_eq : base = 3929 / 60 := by norm_num [base]

theorem list_price_max : publicOffer - base = 4 / 15 := by norm_num [publicOffer, base]

theorem restricted_eq : restricted = 19723 / 300 := by norm_num [restricted, base, desk]

theorem restricted_saving : publicOffer - restricted = 1 / 150 := by
  norm_num [publicOffer, restricted, base, desk]

theorem direct_eq : direct = 19759 / 300 := by norm_num [direct, base]

theorem public_beats_direct : publicOffer < direct := by norm_num [publicOffer, direct, base]

theorem screen_peak : screen 1 = 3953 / 60 := by norm_num [screen, base]

theorem public_beats_screen_peak : publicOffer < screen 1 := by norm_num [publicOffer, screen, base]

theorem screen_cheaper_iff (p : ℚ) : screen p < direct ↔ p < 11 / 12 := by
  unfold screen direct; constructor <;> intro h <;> linarith

theorem screen_beats_public_iff (p : ℚ) : screen p < publicOffer ↔ p < 4 / 9 := by
  unfold screen publicOffer base; constructor <;> intro h <;> linarith

def deskProfit (q : ℚ) : ℚ := q * (5 * (4 / 100 - 2 / 100) - 3 / 100) + (1 - q) * (-(3 / 100))

theorem desk_profit_half : deskProfit (1 / 2) = 1 / 50 := by norm_num [deskProfit]

theorem desk_profit_eighth : deskProfit (1 / 8) = -(7 / 400) := by norm_num [deskProfit]

theorem desk_profit_neg_iff (q : ℚ) : deskProfit q < 0 ↔ q < 3 / 10 := by
  unfold deskProfit; constructor <;> intro h <;> linarith

theorem readiness_margin (n : ℕ) : (4 / 100 + n * (2 / 100) : ℚ) - (3 / 100 + n * (2 / 100)) = 1 / 100 := by
  ring

theorem common_record_blind {H Rec O D : Type*} (record : H → Rec) (checks : Rec → O) (decide : O → D)
    {h₁ h₂ : H} (h : record h₁ = record h₂) : decide (checks (record h₁)) = decide (checks (record h₂)) := by
  rw [h]

end Lex.WhoCounts
