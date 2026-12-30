import Lex.QuorumBloc
import Lex.VotesForReview
import Lex.CriminalGaps
import Lex.Rectification
import Lex.MoreComparisons

namespace Lex.OneLineCases

open Finset Contract FiniteLots

variable {ι : Type*} {P : Finset ι}

theorem at_the_line_unbeaten {w r g G : ι → ℝ} (hw : ∀ i ∈ P, 0 < w i) (hG : ∀ i ∈ P, 1 ≤ G i) (lose : ∀ i ∈ P, 1 ≤ r i → (r i = 1 ∧ g i = G i) ∨ r i + g i < 1 + G i)
    (H : ∀ φ, Chooser φ → ∑ i ∈ P, w i * (φ 1 + φ (G i)) ≤ ∑ i ∈ P, w i * (φ (r i) + φ (g i))) : ∀ i ∈ P, r i = 1 ∧ g i = G i := by
  have line : ∀ i ∈ P, 1 ≤ r i := by
    by_contra hn
    push Not at hn
    obtain ⟨k, hk, hr⟩ := hn
    have h := H _ (chooser_min 1)
    refine absurd h (not_le.2 (sum_lt_sum (fun i hi => mul_le_mul_of_nonneg_left ?_ (hw i hi).le) ⟨k, hk, mul_lt_mul_of_pos_left ?_ (hw k hk)⟩))
    · rw [min_self, min_eq_right (hG i hi)]; exact add_le_add (min_le_right _ _) (min_le_right _ _)
    · rw [min_self, min_eq_right (hG k hk)]; exact add_lt_add_of_lt_of_le ((min_le_left _ _).trans_lt hr) (min_le_right _ _)
  by_contra hn
  push Not at hn
  obtain ⟨k, hk, hne⟩ := hn
  have h := H id chooser_id
  refine absurd h (not_le.2 (sum_lt_sum (fun i hi => mul_le_mul_of_nonneg_left ?_ (hw i hi).le) ⟨k, hk, mul_lt_mul_of_pos_left ?_ (hw k hk)⟩))
  · rcases lose i hi (line i hi) with ⟨h1, h2⟩ | h1
    · simp only [id, h1, h2]; exact le_rfl
    · exact h1.le
  · rcases lose k hk (line k hk) with ⟨h1, h2⟩ | h1
    · exact absurd h2 (hne h1)
    · exact h1

example : ¬ ∀ φ, Chooser φ → ∑ _i ∈ ({()} : Finset Unit), (1 : ℝ) * (φ 1 + φ 5) ≤ ∑ _i ∈ ({()} : Finset Unit), (1 : ℝ) * (φ (3 / 2) + φ 4) := fun H => by
  have h := at_the_line_unbeaten (P := ({()} : Finset Unit)) (w := fun _ => 1) (r := fun _ => 3 / 2) (g := fun _ => 4) (G := fun _ => 5) (fun _ _ => one_pos) (fun _ _ => by norm_num) (fun _ _ _ => Or.inr (by norm_num)) H () (mem_singleton_self _)
  norm_num at h

theorem compensation_moves_loss {p H G b r l : ℝ} (hp : p ≤ 1) (hr : 0 ≤ r) (hl : 1 ≤ l) (h : 0 ≤ p * (H - G) - (1 - p) * (b + l * r)) : (1 - p) * (b + r) ≤ p * (H - G) := by
  nlinarith [mul_nonneg (sub_nonneg.2 hp) (mul_nonneg (sub_nonneg.2 hl) hr)]

example : (1 - 1 / 2) * (2 + 1) ≤ 1 / 2 * (10 - 3 : ℝ) := compensation_moves_loss (l := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem free_total_higher [DecidableEq ι] {Q : Finset ι} (dis : Disjoint P Q) {w x y : ι → ℝ} {K d : ℝ} (hw : ∀ i ∈ Q, 0 ≤ w i) (free : ∑ i ∈ P, w i * x i = K) (forced : ∑ i ∈ P, w i * y i = K - d) (hd : 0 < d) (out : ∀ i ∈ Q, y i ≤ x i) :
    ∑ i ∈ P ∪ Q, w i * y i < ∑ i ∈ P ∪ Q, w i * x i := by
  rw [sum_union dis, sum_union dis, free, forced]
  linarith [sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (out i hi) (hw i hi)]

theorem carries_with_abstainers {Ω : Type*} [Fintype Ω] (M : QuorumBloc.Sittings Ω) {a₀ : ℝ} (ha0 : 0 < a₀) (ha1 : a₀ ≤ 1) {s : Ω} (z : ℕ) (hAF : a₀ * ((M.n : ℝ) - M.k s) ≤ M.g s) {Q Q' : ℕ} (hQ : Q ≤ Q')
    (hband : (1 + a₀) * (Q' : ℝ) ≤ 2 * a₀ * M.n) : (M.g s < M.k s ∧ Q' ≤ M.k s + M.g s + z) ↔ (M.g s < M.k s ∧ Q ≤ M.k s + M.g s + z) := by
  refine and_congr_right fun h => ?_
  have h1 : Q' ≤ M.k s + M.g s := ((M.carries_iff_of_floor ha0 ha1 hAF (Nat.zero_le Q') hband).2 ⟨h, Nat.zero_le _⟩).2
  constructor <;> intro _ <;> omega

theorem solicitation_all_counted {u m z h S : ℝ} (hk : 0 < (1 - u) * (1 - m)) : 0 < (1 - u) * (1 - m) * h - z * S ↔ z * S / ((1 - u) * (1 - m)) < h := by
  rw [div_lt_iff₀ hk]; constructor <;> intro h <;> linarith

theorem sanction_falls {S uH uC k : ℝ} (hk : 0 ≤ k) (h : uH - uC ≤ S) : min S (uH - (uC + k)) = min S (uH - uC) - k := by
  rw [min_eq_right h, min_eq_right (by linarith)]; ring

theorem whole_not_best [DecidableEq ι] (V : Finset ι → ℝ) {U : Finset ι} {i : ι} (h : V U < V (U.erase i)) : ¬ ∀ B ⊆ U, V B ≤ V U := fun H => absurd (H _ (erase_subset i U)) (not_le.2 h)

theorem use_value_two (q₀ q₁ r k s : ℚ) :
    VotesForReview.seqLoss q₁ r k s < VotesForReview.blindLoss q₀ r k s ↔ VotesForReview.blindLoss q₁ r k s - VotesForReview.blindLoss q₀ r k s <
      VotesForReview.voi (VotesForReview.g r k (VotesForReview.massP q₁) (VotesForReview.errP q₁)) (VotesForReview.g r k (VotesForReview.massS q₁) (VotesForReview.errS q₁)) := by
  have := VotesForReview.use_value_seq q₁ r k s
  constructor <;> intro h <;> linarith

theorem discovery_mean {m r : ι → ℝ} {q : ℝ} (hq : ∑ i ∈ P, m i = 1 - q) (hq1 : q < 1) : q + ∑ i ∈ P, m i * r i = q + (∑ i ∈ P, m i * r i) / (∑ i ∈ P, m i) * (1 - q) := by
  rw [hq, div_mul_cancel₀ _ (sub_pos.2 hq1).ne']

theorem cap_strict_iff {N : ℕ} (hN : 0 < N) {K lam ℓ : ℝ} (hK : 0 < K) (hlam : 0 < lam) (hℓ : 0 ≤ ℓ) :
    (∀ E : Fin N → ℝ, (∀ i, 0 ≤ E i) → (∀ i, E i ≤ ℓ * K) → ∑ i, lam * E i < K) ↔ ℓ < 1 / (N * lam) := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  rw [lt_div_iff₀ (mul_pos hN' hlam)]
  constructor
  · intro h
    have := h (fun _ => ℓ * K) (fun _ => mul_nonneg hℓ hK.le) fun _ => le_rfl
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    by_contra hn
    push Not at hn
    nlinarith
  · intro h E _ hE
    calc ∑ i, lam * E i ≤ ∑ _i : Fin N, lam * (ℓ * K) := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hE i) hlam.le
      _ = ℓ * (N * lam) * K := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ < 1 * K := mul_lt_mul_of_pos_right h hK
      _ = K := one_mul K

theorem observed_care_iff {c o e : ℝ} : (∃ g, c < g ∧ g + o ≤ e) ↔ c + o < e :=
  ⟨fun ⟨_, h1, h2⟩ => by linarith, fun h => ⟨e - o, by linarith, by linarith⟩⟩

theorem vote_line_iff {f a b O : ℝ} (hab : 0 < a + b) : a * (1 - f) ≤ b * f + O ↔ (a - O) / (a + b) ≤ f := by
  rw [div_le_iff₀ hab]; constructor <;> intro h <;> linarith

example : Weak (univ : Finset (Fin 6)) (fun _ => 1) ![10, 10, 10, 7, 7, 7] ![9, 9, 9, 10, 10, 0] := by
  refine weak_iff_caps.2 fun k => ?_
  simp only [Fin.sum_univ_six, Matrix.cons_val]
  simp only [min_def]; split_ifs <;> linarith

end Lex.OneLineCases
