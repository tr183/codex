import Lex.TermAgeThreshold
import Lex.Adjudication
import Lex.UnequalPayers

namespace Lex.BestPeriod

open Finset Contract

theorem least_ratio_best {ι : Type*} {A K : ι → ℝ} {i₀ : ι} (hK : ∀ i, 0 < K i) (least : ∀ i, A i₀ / K i₀ ≤ A i / K i) :
    (∀ D ≤ A i₀ / K i₀, ∀ i, ChoicesSettled.held (A i) (K i) D ≤ ChoicesSettled.held (A i) (K i) (A i₀ / K i₀)) ∧
      ∀ D, A i₀ / K i₀ < D → ChoicesSettled.held (A i₀) (K i₀) D < ChoicesSettled.held (A i₀) (K i₀) (A i₀ / K i₀) := by
  have diff : ∀ i D E, ChoicesSettled.held (A i) (K i) E - ChoicesSettled.held (A i) (K i) D =
      K i * (E - D) * (A i / K i - (D + E) / 2) := fun i D E => by
    have := (hK i).ne'
    unfold ChoicesSettled.held
    field_simp
    ring
  constructor
  · intro D hD i
    rw [← sub_nonneg, diff]
    exact mul_nonneg (mul_nonneg (hK i).le (sub_nonneg.2 hD)) (by linarith [least i])
  · intro D hD
    rw [← sub_pos, diff]
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (hK i₀) (by linarith)) (by linarith)

open TermAgeThreshold

theorem best_term_iff {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) {n : ℕ} (hn : 1 ≤ n) :
    (∀ m, 1 ≤ m → termAvg a c m ≤ termAvg a c n) ↔
      a * (((n : ℝ) - 1) * (n : ℝ)) ≤ 2 * c ∧ 2 * c ≤ a * ((n : ℝ) * ((n : ℝ) + 1)) := by
  refine ⟨fun best => ⟨?_, (termAvg_succ_le_iff a c hn).1 (best (n + 1) (by omega))⟩, fun h => term_best ha hn h.1 h.2⟩
  rcases Nat.lt_or_ge 1 n with h | h
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hk : 1 ≤ k := by omega
    have h1 := termAvg_succ_sub a c hk
    have h2 := best k hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    have hp : (0 : ℝ) < (k : ℝ) * ((k : ℝ) + 1) := by positivity
    have h3 : a / 2 ≤ c / ((k : ℝ) * ((k : ℝ) + 1)) := by linarith
    rw [le_div_iff₀ hp] at h3
    push_cast
    linarith
  · have : n = 1 := le_antisymm h hn
    subst this
    push_cast
    linarith

theorem best_terms_adjacent {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c) {n n' : ℕ} (hn : 1 ≤ n) (hnn : n < n')
    (best : ∀ m, 1 ≤ m → termAvg a c m ≤ termAvg a c n) (best' : ∀ m, 1 ≤ m → termAvg a c m ≤ termAvg a c n') :
    n' = n + 1 := by
  have h1 := ((best_term_iff ha.le hc hn).1 best).2
  have h2 := ((best_term_iff ha.le hc (by omega)).1 best').1
  have h3 : ((n' : ℝ) - 1) * n' ≤ (n : ℝ) * ((n : ℝ) + 1) := le_of_mul_le_mul_left (h2.trans h1) ha
  by_contra hne
  have h4 : (n : ℝ) + 2 ≤ n' := by exact_mod_cast (by omega : n + 2 ≤ n')
  have h5 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

theorem change_cost_no_shorter {e e' : ℕ → ℝ} {k : ℝ} {T : ℕ} (hk : 0 < k) (first : e' 0 = e 0 + k)
    (rest : ∀ i, 0 < i → e' i = e i) (best : ∀ m, 0 < m → Adjudication.termErr e T ≤ Adjudication.termErr e m) {m : ℕ}
    (hm : 0 < m) (shorter : m < T) : Adjudication.termErr e' T < Adjudication.termErr e' m := by
  have sum' : ∀ n, 0 < n → Adjudication.termErr e' n = Adjudication.termErr e n + k / n := fun n hn => by
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    unfold Adjudication.termErr
    rw [sum_range_succ', sum_range_succ', first, sum_congr rfl fun i _ => rest (i + 1) (Nat.succ_pos i), ← add_div]
    congr 1
    ring
  rw [sum' T (hm.trans shorter), sum' m hm]
  have h1 : (0 : ℝ) < m := by exact_mod_cast hm
  have h2 : k / (T : ℝ) < k / m := div_lt_div_of_pos_left hk h1 (by exact_mod_cast shorter)
  linarith [best m hm]

theorem least_share_iff {S : ℕ → ℝ} {N n : ℕ} :
    IsLeast {n | n ≤ N ∧ ∀ m, n < m → m ≤ N → S m ≤ S n} n ↔ IsLeast {n | n ≤ N ∧ ∀ m ≤ N, S m ≤ S n} n := by
  have least_best : ∃ b, IsLeast {n | n ≤ N ∧ ∀ m ≤ N, S m ≤ S n} b := by
    classical
    obtain ⟨b, hb, hmax⟩ := exists_max_image (range (N + 1)) S ⟨0, mem_range.2 (Nat.succ_pos N)⟩
    have ex : ∃ n, n ≤ N ∧ ∀ m ≤ N, S m ≤ S n :=
      ⟨b, Nat.lt_succ_iff.1 (mem_range.1 hb), fun m hm => hmax m (mem_range.2 (Nat.lt_succ_of_le hm))⟩
    exact ⟨Nat.find ex, Nat.find_spec ex, fun n hn => Nat.find_min' ex hn⟩
  obtain ⟨b, ⟨hbN, hb⟩, hbl⟩ := least_best
  have same : IsLeast {n | n ≤ N ∧ ∀ m, n < m → m ≤ N → S m ≤ S n} b := by
    refine ⟨⟨hbN, fun m _ hm => hb m hm⟩, fun n ⟨hn, h⟩ => ?_⟩
    by_contra hlt
    rw [not_le] at hlt
    have hbn := h b hlt hbN
    exact absurd (hbl ⟨hn, fun m hm => (hb m hm).trans hbn⟩) (not_le.2 hlt)
  exact ⟨fun h => h.unique same ▸ ⟨⟨hbN, hb⟩, hbl⟩, fun h => h.unique ⟨⟨hbN, hb⟩, hbl⟩ ▸ same⟩

section Together

variable {κ ι : Type*} {T : Finset κ} {J : Finset ι} {d : κ → ℝ} {v y c : ι → ℝ} {s m g : ℝ}

theorem cover_iff (hg : 0 ≤ g) (hv : ∀ j ∈ J, 0 < v j) (hc : ∀ j ∈ J, 0 ≤ c j)
    (above : ∀ i ∈ T, ∀ j ∈ J, d i ≤ y j - c j ∧ d i + g ≤ y j) (cost : ∑ j ∈ J, v j * c j = s + #T * m) :
    UnequalPayers.Accepted T (fun _ => 1) d (fun _ => g) J v y c ↔ s + #T * m ≤ #T * g := by
  rw [UnequalPayers.high_payers_iff (fun _ _ => one_pos) hv (fun _ _ => hg) hc above, cost, sum_const, nsmul_eq_mul, one_mul]

theorem together_only {i₁ i₂ : κ} [DecidableEq κ] (ne : i₁ ≠ i₂) {c₁ c₂ : ι → ℝ} (hg : 0 ≤ g) (hv : ∀ j ∈ J, 0 < v j)
    (hc₁ : ∀ j ∈ J, 0 ≤ c₁ j) (hc₂ : ∀ j ∈ J, 0 ≤ c₂ j)
    (above₁ : ∀ j ∈ J, d i₁ ≤ y j - c₁ j ∧ d i₁ + g ≤ y j) (above₂ : ∀ i ∈ ({i₁, i₂} : Finset κ), ∀ j ∈ J,
      d i ≤ y j - c₂ j ∧ d i + g ≤ y j) (cost₁ : ∑ j ∈ J, v j * c₁ j = s + m) (cost₂ : ∑ j ∈ J, v j * c₂ j = s + 2 * m)
    (alone : g < s + m) (both : s + 2 * m ≤ 2 * g) :
    ¬ UnequalPayers.Accepted {i₁} (fun _ => 1) d (fun _ => g) J v y c₁ ∧
      UnequalPayers.Accepted {i₁, i₂} (fun _ => 1) d (fun _ => g) J v y c₂ := by
  constructor
  · rw [cover_iff (s := s) (m := m) hg hv hc₁ (fun i hi j hj => by rw [mem_singleton.1 hi]; exact above₁ j hj)
      (by rw [cost₁, card_singleton]; norm_num), card_singleton]
    norm_num
    exact alone
  · rw [cover_iff (s := s) (m := m) hg hv hc₂ above₂ (by rw [cost₂, card_pair ne]; norm_num), card_pair ne]
    norm_num
    exact both

end Together

example : ∀ D ≤ (3 : ℝ), ∀ i : Fin 2, ChoicesSettled.held (![6, 6] i) (![1, 2] i) D ≤ ChoicesSettled.held (![6, 6] i) (![1, 2] i) 3 := by
  have h := (least_ratio_best (A := ![6, 6]) (K := ![1, 2]) (i₀ := (1 : Fin 2)) (fun i => by fin_cases i <;> norm_num)
    fun i => by fin_cases i <;> norm_num).1
  have e : (![6, 6] (1 : Fin 2) / ![1, 2] (1 : Fin 2) : ℝ) = 3 := by norm_num
  rw [e] at h
  exact h

example : (∀ m, 1 ≤ m → termAvg 1 3 m ≤ termAvg 1 3 2) ∧ ∀ m, 1 ≤ m → termAvg 1 3 m ≤ termAvg 1 3 3 :=
  ⟨(best_term_iff (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num),
    (best_term_iff (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num)⟩

example : IsLeast {n | n ≤ 3 ∧ ∀ m, n < m → m ≤ 3 → (![0, 2, 1, 2] : Fin 4 → ℝ) (Fin.ofNat 4 m) ≤ (![0, 2, 1, 2] : Fin 4 → ℝ) (Fin.ofNat 4 n)} 1 := by
  refine (least_share_iff (S := fun n => (![0, 2, 1, 2] : Fin 4 → ℝ) (Fin.ofNat 4 n))).2
    ⟨⟨by norm_num, fun m hm => ?_⟩, fun n ⟨_, h⟩ => ?_⟩
  · interval_cases m <;> simp [Fin.ofNat]
  · by_contra hlt
    have : n = 0 := by omega
    subst this
    have := h 1 (by norm_num)
    norm_num [Fin.ofNat] at this

example : ¬ UnequalPayers.Accepted ({0} : Finset (Fin 2)) (fun _ => 1) (fun _ => 0) (fun _ => 2) (univ : Finset (Fin 1)) (fun _ => 1)
      (fun _ => 10) (fun _ => 3) ∧
    UnequalPayers.Accepted ({0, 1} : Finset (Fin 2)) (fun _ => 1) (fun _ => 0) (fun _ => 2) (univ : Finset (Fin 1)) (fun _ => 1)
      (fun _ => 10) (fun _ => 4) :=
  together_only (s := 2) (m := 1) (by decide) (by norm_num) (fun _ _ => one_pos) (fun _ _ => by norm_num)
    (fun _ _ => by norm_num) (fun _ _ => by norm_num) (fun _ _ _ _ => by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

example : Adjudication.termErr (fun i => if i = 0 then 1 + 1 else 1) 3 < Adjudication.termErr (fun i => if i = 0 then 1 + 1 else 1) 1 :=
  change_cost_no_shorter (e := fun _ => 1) (k := 1) one_pos (by norm_num) (fun i hi => by rw [ite_eq_right hi.ne'])
    (fun m hm => by
      have : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
      simp [Adjudication.termErr, this]) one_pos (by norm_num)

example {n' : ℕ} (h : 2 < n') (best' : ∀ m, 1 ≤ m → termAvg 1 3 m ≤ termAvg 1 3 n') : n' = 3 :=
  best_terms_adjacent (n := 2) one_pos (by norm_num) (by norm_num) h
    ((best_term_iff (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num)) best'

end Lex.BestPeriod
