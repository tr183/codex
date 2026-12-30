import Lex.UnequalPayers
import Lex.CourtsChain
import Lex.RulesPresumptions

namespace Lex.CountsAndAppeals

open Finset Contract FiniteLots

theorem appeal_net (p P a b c : ℝ) : p - (CourtsChain.Stage.selected (1 - P) P a b c).apply p = p * a * (1 - P) - (1 - p) * b * P := by
  rw [(CourtsChain.Stage.selected_apply _ _ _ _ _ _).1]; ring

theorem appeal_alike (p a b c : ℝ) : p - (CourtsChain.Stage.selected (1 - p) p a b c).apply p = p * (1 - p) * (a - b) := by
  rw [appeal_net]; ring

theorem appeal_helps_iff (p P a b c : ℝ) : (CourtsChain.Stage.selected (1 - P) P a b c).apply p < p ↔ (1 - p) * b * P < p * a * (1 - P) := by
  have := appeal_net p P a b c
  constructor <;> intro h <;> linarith

example (c : ℝ) : (1 / 4 : ℝ) - (CourtsChain.Stage.selected (1 - 1 / 4) (1 / 4) 1 (1 / 3) c).apply (1 / 4) = 1 / 8 := by rw [appeal_alike]; norm_num

noncomputable def after (π : ℝ) (g i : ℕ → ℝ) (k : ℕ) : ℝ := π * g k / (π * g k + (1 - π) * i k)

theorem after_mono {π : ℝ} {g i : ℕ → ℝ} {n : ℕ} (h0 : 0 < π) (h1 : π < 1) (hg : ∀ k ≤ n, 0 ≤ g k) (hi : ∀ k ≤ n, 0 < i k) (rise : ∀ k < n, g k * i (k + 1) ≤ g (k + 1) * i k) {k : ℕ} (hk : k < n) :
    after π g i k ≤ after π g i (k + 1) := by
  have d1 : 0 < π * g k + (1 - π) * i k := by nlinarith [mul_nonneg h0.le (hg k hk.le), mul_pos (sub_pos.2 h1) (hi k hk.le)]
  have d2 : 0 < π * g (k + 1) + (1 - π) * i (k + 1) := by nlinarith [mul_nonneg h0.le (hg _ hk), mul_pos (sub_pos.2 h1) (hi _ hk)]
  unfold after
  rw [div_le_div_iff₀ d1 d2]
  nlinarith [mul_le_mul_of_nonneg_left (rise k hk) (mul_pos h0 (sub_pos.2 h1)).le]

theorem quota_of_rising {π τ : ℝ} {g i : ℕ → ℝ} {n : ℕ} (h0 : 0 < π) (h1 : π < 1) (hg : ∀ k ≤ n, 0 ≤ g k) (hi : ∀ k ≤ n, 0 < i k) (rise : ∀ k < n, g k * i (k + 1) ≤ g (k + 1) * i k) :
    ∃ j ≤ n + 1, ∀ k ≤ n, τ < after π g i k ↔ j ≤ k := by
  have mono : ∀ k m, k + m ≤ n → after π g i k ≤ after π g i (k + m) := by
    intro k m
    induction m with
    | zero => exact fun _ => le_rfl
    | succ m ih => exact fun h => (ih (by omega)).trans (after_mono h0 h1 hg hi rise (by omega : k + m < n))
  by_cases E : ∃ k, k ≤ n ∧ τ < after π g i k
  · classical
    refine ⟨Nat.find E, (Nat.find_spec E).1.trans (Nat.le_succ n), fun k hk => ⟨fun h => Nat.find_min' E ⟨hk, h⟩, fun h => ?_⟩⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    exact (Nat.find_spec E).2.trans_le (mono _ _ hk)
  · exact ⟨n + 1, le_rfl, fun k hk => ⟨fun h => absurd ⟨k, hk, h⟩ E, fun h => absurd h (by omega)⟩⟩

theorem independent_rising {q r : ℝ} {n : ℕ} (hr : 0 < r) (hrq : r ≤ q) (hq : q < 1) {k : ℕ} (hk : k < n) :
    (q ^ k * (1 - q) ^ (n - k)) * (r ^ (k + 1) * (1 - r) ^ (n - (k + 1))) ≤ (q ^ (k + 1) * (1 - q) ^ (n - (k + 1))) * (r ^ k * (1 - r) ^ (n - k)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hk
  rw [show k + m + 1 - k = m + 1 by omega, show k + m + 1 - (k + 1) = m by omega]
  have hq0 : 0 < q := hr.trans_le hrq
  have c : 0 ≤ q ^ k * (1 - q) ^ m * (r ^ k * (1 - r) ^ m) := by have := sub_pos.2 hq; have := sub_pos.2 (hrq.trans_lt hq); positivity
  have e : q ^ k * (1 - q) ^ (m + 1) * (r ^ (k + 1) * (1 - r) ^ m) = q ^ k * (1 - q) ^ m * (r ^ k * (1 - r) ^ m) * ((1 - q) * r) := by ring
  have f : q ^ (k + 1) * (1 - q) ^ m * (r ^ k * (1 - r) ^ (m + 1)) = q ^ k * (1 - q) ^ m * (r ^ k * (1 - r) ^ m) * (q * (1 - r)) := by ring
  rw [e, f]
  exact mul_le_mul_of_nonneg_left (by nlinarith) c

example : ∃ j ≤ 3 + 1, ∀ k ≤ 3, 4 / 5 < after (1 / 3) (fun k => (3 / 4 : ℝ) ^ k * (1 - 3 / 4) ^ (3 - k)) (fun k => (1 / 4 : ℝ) ^ k * (1 - 1 / 4) ^ (3 - k)) k ↔ j ≤ k :=
  quota_of_rising (by norm_num) (by norm_num) (fun _ _ => by positivity) (fun _ _ => by positivity) fun _ hk => independent_rising (by norm_num) (by norm_num) (by norm_num) hk

theorem one_vote_convicts_two_acquit :
    let g : (Fin 2 → Bool) → ℝ := fun r => if r 0 ∧ r 1 then 1 / 4 else if r 0 ∨ r 1 then 7 / 20 else 1 / 20
    let i : (Fin 2 → Bool) → ℝ := fun r => if r 0 ∧ r 1 then 1 / 4 else if r 0 ∨ r 1 then 1 / 5 else 7 / 20
    (∀ (σ : Equiv.Perm (Fin 2)) r, g (r ∘ σ) = g r) ∧ (∀ (σ : Equiv.Perm (Fin 2)) r, i (r ∘ σ) = i r) ∧ (∑ r, g r = 1 ∧ ∑ r, i r = 1) ∧
      ((∑ r with r 0 = true, g r = 3 / 5) ∧ ∑ r with r 0 = false, i r = 11 / 20) ∧
      RulesPresumptions.posterior (1 / 2) g i ![true, false] = 7 / 11 ∧ RulesPresumptions.posterior (1 / 2) g i ![true, true] = 1 / 2 := by
  intro g i
  have swap : ∀ σ : Equiv.Perm (Fin 2), (σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0) := by decide
  have table : ∀ f : (Fin 2 → Bool) → ℝ, ∑ r, f r = f ![false, false] + f ![false, true] + f ![true, false] + f ![true, true] := fun f => by
    rw [show (univ : Finset (Fin 2 → Bool)) = {![false, false], ![false, true], ![true, false], ![true, true]} by decide, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]; ring
  refine ⟨fun σ r => ?_, fun σ r => ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · rcases swap σ with ⟨a, b⟩ | ⟨a, b⟩ <;> simp only [g, Function.comp, a, b, and_comm, or_comm]
  · rcases swap σ with ⟨a, b⟩ | ⟨a, b⟩ <;> simp only [i, Function.comp, a, b, and_comm, or_comm]
  · rw [table]; norm_num [g]
  · rw [table]; norm_num [i]
  · rw [sum_filter, table]; norm_num [g]
  · rw [sum_filter, table]; norm_num [i]
  · norm_num [RulesPresumptions.posterior, g, i]
  · norm_num [RulesPresumptions.posterior, g, i]

theorem even_amount {q a b x y T v w : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (hv : 0 ≤ v) (hw : 0 ≤ w) {φ : ℝ → ℝ} (hφ : Chooser φ) :
    v * (q * φ (y + a) + (1 - q) * φ (y + b)) + w * (q * φ (x + (T - a)) + (1 - q) * φ (x + (T - b))) ≤ v * φ (y + (q * a + (1 - q) * b)) + w * φ (x + (T - (q * a + (1 - q) * b))) := by
  have c : ∀ s t : ℝ, q * φ s + (1 - q) * φ t ≤ φ (q * s + (1 - q) * t) := fun s t => by
    have := hφ.2.2 (Set.mem_univ s) (Set.mem_univ t) h0 (sub_nonneg.2 h1) (by ring)
    simpa only [smul_eq_mul] using this
  have e1 := c (y + a) (y + b)
  have e2 := c (x + (T - a)) (x + (T - b))
  rw [show q * (y + a) + (1 - q) * (y + b) = y + (q * a + (1 - q) * b) by ring] at e1
  rw [show q * (x + (T - a)) + (1 - q) * (x + (T - b)) = x + (T - (q * a + (1 - q) * b)) by ring] at e2
  exact add_le_add (mul_le_mul_of_nonneg_left e1 hv) (mul_le_mul_of_nonneg_left e2 hw)

example (φ : ℝ → ℝ) (h : Chooser φ) := even_amount (q := 1 / 2) (a := 125 / 4) (b := 250 / 13) (x := 0) (y := 0) (T := 100) (v := 1) (w := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h

theorem higher_royalty {h i r r' v w : ℝ} (hv : 0 < v) (hvw : v ≤ w) (hr : r ≤ r') (above : h + r' ≤ i - r') {φ : ℝ → ℝ} (hφ : Chooser φ) :
    w * φ (h + r) + v * φ (i - r) ≤ w * φ (h + r') + v * φ (i - r') := by
  have key := (UnequalPayers.high_payers_iff (I := (univ : Finset (Fin 1))) (J := (univ : Finset (Fin 1))) (w := fun _ => w) (d := fun _ => h + r) (g := fun _ => r' - r) (v := fun _ => v) (y := fun _ => i - r) (c := fun _ => r' - r)
    (fun _ _ => hv.trans_le hvw) (fun _ _ => hv) (fun _ _ => sub_nonneg.2 hr) (fun _ _ => sub_nonneg.2 hr) (fun _ _ _ _ => ⟨by linarith, by linarith⟩)).2
    (by simp only [univ_unique, sum_singleton]; exact mul_le_mul_of_nonneg_right hvw (sub_nonneg.2 hr)) φ hφ
  simp only [univ_unique, sum_singleton] at key
  rw [show h + r + (r' - r) = h + r' by ring, show i - r - (r' - r) = i - r' by ring] at key
  linarith

example (φ : ℝ → ℝ) (hφ : Chooser φ) (r : ℝ) (hr : r ≤ 4) : 2 * φ (6 + r) + 1 * φ (16 - r) ≤ 2 * φ (6 + 4) + 1 * φ (16 - 4) := higher_royalty (by norm_num) (by norm_num) hr (by norm_num) hφ

theorem levelling_payment {ι : Type*} {A : Finset ι} {t z' : ι → ℝ} {W E e h z : ℝ} (hz : 0 ≤ z) (he : 0 < e) (level : W + z = E - A.card * e * z) (dear : A.card * e * z < h) (ht : ∀ i ∈ A, 0 ≤ t i ∧ t i ≤ 1) (hz' : ∀ i ∈ A, 0 ≤ z' i)
    (wards : ∀ i ∈ A, t i < 1 → W + z ≤ W + z' i) (exposed : W + z ≤ E - ∑ i ∈ A, (h * t i + e * z' i)) : ∀ i ∈ A, t i = 0 ∧ z' i = z := by
  have cost : ∀ i ∈ A, e * z ≤ h * t i + e * z' i := fun i hi => by
    have one : (1 : ℝ) ≤ A.card := by exact_mod_cast card_pos.2 ⟨i, hi⟩
    have small : e * z ≤ A.card * e * z := by nlinarith [mul_nonneg he.le hz]
    have hh : 0 ≤ h := le_trans (by positivity) dear.le
    rcases lt_or_ge (t i) 1 with c | c
    · nlinarith [wards i hi c, mul_nonneg hh (ht i hi).1]
    · rw [le_antisymm (ht i hi).2 c]; nlinarith [mul_nonneg he.le (hz' i hi)]
  have total : ∑ i ∈ A, (h * t i + e * z' i) ≤ ∑ _i ∈ A, e * z := by rw [sum_const, nsmul_eq_mul]; linarith
  have same := (sum_eq_sum_iff_of_le cost).1 (le_antisymm (sum_le_sum cost) total)
  intro i hi
  have one : (1 : ℝ) ≤ A.card := by exact_mod_cast card_pos.2 ⟨i, hi⟩
  have small : e * z ≤ A.card * e * z := by nlinarith [mul_nonneg he.le hz]
  have hh : 0 < h := lt_of_le_of_lt (by positivity) dear
  have s := same i hi
  have c : t i < 1 := lt_of_not_ge fun c => by
    rw [le_antisymm (ht i hi).2 c] at s; nlinarith [mul_nonneg he.le (hz' i hi)]
  have w := wards i hi c
  have t0 : t i = 0 := by
    refine le_antisymm (le_of_not_gt fun p => ?_) (ht i hi).1
    nlinarith [mul_pos hh p]
  exact ⟨t0, by rw [t0] at s; exact (mul_left_cancel₀ he.ne' (by linarith)).symm⟩

example := levelling_payment (A := (univ : Finset (Fin 2))) (t := fun _ => 0) (z' := fun _ => 4) (W := 2) (E := 10) (e := 1 / 2) (h := 5) (z := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun _ _ => by norm_num) (fun _ _ => by norm_num) (fun _ _ _ => by norm_num)
  (by norm_num)

theorem forum_split : ¬ Weak (univ : Finset (Fin 2)) ![1, 1 / 100] ![6, -45] ![5, 5] ∧ ¬ Weak (univ : Finset (Fin 2)) ![1, 1 / 100] ![5, 5] ![6, -45] := by
  constructor
  · intro h
    have := h _ (chooser_min 0)
    norm_num [Fin.sum_univ_two] at this
  · intro h
    have := h _ (chooser_min 6)
    norm_num [Fin.sum_univ_two] at this

end Lex.CountsAndAppeals
