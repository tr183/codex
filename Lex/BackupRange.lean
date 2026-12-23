import Lex.BackupRenewal
import Lex.Composition

namespace Lex.BackupRange

open Finset BigOperators Lex.BackupRenewal

def two (n a b : ℕ) (hab : a < b) (hb : b ≤ n) (q : ℚ) (h0 : 0 ≤ q) (h1 : q ≤ 1) : CountLaw n where
  p i := if i = a then q else if i = b then 1 - q else 0
  nonneg i := by split_ifs <;> linarith
  total := by
    rw [sum_eq_add_of_mem a b (mem_range.2 (by omega)) (mem_range.2 (by omega)) hab.ne]
    · simp [hab.ne']
    · intro c _ hc; simp [hc.1, hc.2]

theorem two_mean {n a b : ℕ} (hab : a < b) (hb : b ≤ n) {q : ℚ} (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    (two n a b hab hb q h0 h1).mean = q * a + (1 - q) * b := by
  unfold CountLaw.mean two
  rw [sum_eq_add_of_mem a b (mem_range.2 (by omega)) (mem_range.2 (by omega)) hab.ne]
  · simp [hab.ne']; ring
  · intro c _ hc; simp [hc.1, hc.2]

theorem two_atMost {n a b k : ℕ} (hab : a < b) (hb : b ≤ n) {q : ℚ} (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    (two n a b hab hb q h0 h1).atMost k = (if a ≤ k then q else 0) + (if b ≤ k then 1 - q else 0) := by
  unfold CountLaw.atMost two
  rw [sum_filter, sum_eq_add_of_mem a b (mem_range.2 (by omega)) (mem_range.2 (by omega)) hab.ne]
  · simp [hab.ne']
  · intro c _ hc; simp [hc.1, hc.2]

theorem exists_two {n a b : ℕ} (hab : a < b) (hb : b ≤ n) {m : ℚ} (h1 : (a : ℚ) ≤ m) (h2 : m ≤ b) (k : ℕ) :
    ∃ L : CountLaw n, L.mean = m ∧ L.atMost k =
      (if a ≤ k then ((b : ℚ) - m) / (b - a) else 0) + (if b ≤ k then 1 - ((b : ℚ) - m) / (b - a) else 0) := by
  have hpos : (0 : ℚ) < b - a := by have : (a : ℚ) < b := by exact_mod_cast hab
                                    linarith
  refine ⟨two n a b hab hb (((b : ℚ) - m) / (b - a)) (div_nonneg (by linarith) hpos.le)
    ((div_le_one hpos).2 (by linarith)), ?_, two_atMost ..⟩
  rw [two_mean]
  have : ((b : ℚ) - m) / (b - a) * (b - a) = b - m := div_mul_cancel₀ _ hpos.ne'
  linarith

theorem atMost_nonneg {n : ℕ} (L : CountLaw n) (k : ℕ) : 0 ≤ L.atMost k :=
  sum_nonneg fun i _ => L.nonneg i

theorem atMost_le_one {n : ℕ} (L : CountLaw n) (k : ℕ) : L.atMost k ≤ 1 := by
  rw [← L.total]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => L.nonneg i

theorem count_ge {n : ℕ} (k : ℕ) (L : CountLaw n) : ((k : ℚ) + 1) * (1 - L.atMost k) ≤ L.mean := by
  have e : 1 - L.atMost k = ∑ i ∈ (range (n + 1)).filter (fun i => ¬ i ≤ k), L.p i := by
    rw [← L.total, ← sum_filter_add_sum_filter_not (range (n + 1)) (fun i => i ≤ k) L.p]
    unfold CountLaw.atMost; ring
  rw [e, mul_sum]
  have h1 : ∑ i ∈ (range (n + 1)).filter (fun i => ¬ i ≤ k), (i : ℚ) * L.p i ≤ L.mean :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => mul_nonneg (Nat.cast_nonneg i) (L.nonneg i)
  refine le_trans (sum_le_sum fun i hi => ?_) h1
  have : k + 1 ≤ i := by have := (mem_filter.1 hi).2; omega
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) (L.nonneg i)

theorem count_range {n k : ℕ} (hk : k < n) {m : ℚ} (h0 : 0 ≤ m) (h1 : m ≤ n) :
    IsLeast {P | ∃ L : CountLaw n, L.mean = m ∧ L.atMost k = P} (max 0 (1 - m / (k + 1))) ∧
    IsGreatest {P | ∃ L : CountLaw n, L.mean = m ∧ L.atMost k = P} (min 1 (((n : ℚ) - m) / (n - k))) := by
  have hk1 : (0 : ℚ) < (k : ℚ) + 1 := by positivity
  have hnk : (0 : ℚ) < (n : ℚ) - k := by have : (k : ℚ) < n := by exact_mod_cast hk
                                         linarith
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rcases le_total m (k + 1) with h | h
    · obtain ⟨L, hm, hL⟩ := exists_two (n := n) (a := 0) (b := k + 1) (by omega) hk (m := m) (by simpa using h0)
        (by push_cast; exact h) k
      refine ⟨L, hm, ?_⟩
      have : 0 ≤ 1 - m / (k + 1) := by rw [sub_nonneg, div_le_one hk1]; exact h
      rw [hL, max_eq_right this]; simp; field_simp
    · rcases Nat.lt_or_ge (k + 1) n with h' | h'
      · obtain ⟨L, hm, hL⟩ := exists_two (n := n) h' le_rfl (m := m) (by push_cast; exact h) h1 k
        refine ⟨L, hm, ?_⟩
        have : 1 - m / (k + 1) ≤ 0 := by rw [sub_nonpos, one_le_div hk1]; exact h
        rw [hL, max_eq_left this]; simp; omega
      · have hn : n = k + 1 := by omega
        have hme : m = k + 1 := le_antisymm (by rw [hn] at h1; push_cast at h1; exact h1) h
        obtain ⟨L, hm, hL⟩ := exists_two (n := n) (a := 0) (b := k + 1) (by omega) hk (m := m) (by simpa using h0)
          (by push_cast; exact hme.le) k
        refine ⟨L, hm, ?_⟩
        rw [hL, hme]; simp [hk1.ne']
  · rintro P ⟨L, hm, rfl⟩
    refine max_le (atMost_nonneg L k) ?_
    have := count_ge k L
    rw [hm] at this
    rw [sub_le_comm, le_div_iff₀ hk1]; linarith
  · rcases le_total (k : ℚ) m with h | h
    · obtain ⟨L, hm, hL⟩ := exists_two (n := n) hk le_rfl h h1 k
      refine ⟨L, hm, ?_⟩
      have : ((n : ℚ) - m) / (n - k) ≤ 1 := by rw [div_le_one hnk]; linarith
      rw [hL, min_eq_right this]; simp [hk]
    · have : 1 ≤ ((n : ℚ) - m) / (n - k) := by rw [one_le_div hnk]; linarith
      rw [min_eq_left this]
      rcases Nat.eq_zero_or_pos k with h' | h'
      · have hm0 : m = 0 := le_antisymm (by rw [h'] at h; simpa using h) h0
        obtain ⟨L, hm, hL⟩ := exists_two (n := n) hk le_rfl (m := m) (by rw [h', hm0]; simp) h1 k
        refine ⟨L, hm, ?_⟩
        have hn0 : (n : ℚ) ≠ 0 := by have : 0 < n := by omega
                                     positivity
        subst h'; rw [hL, hm0]; simp [hn0]
      · obtain ⟨L, hm, hL⟩ := exists_two (n := n) h' hk.le (m := m) (by simpa using h0) h k
        exact ⟨L, hm, by rw [hL]; simp⟩
  · rintro P ⟨L, hm, rfl⟩
    refine le_min (atMost_le_one L k) ?_
    have := le_count_bound k L
    rw [hm] at this
    rwa [le_div_iff₀ hnk]

theorem five_roles : max (0 : ℚ) (1 - 5 / 4 / (1 + 1)) = 3 / 8 := by norm_num

theorem filterOrT_prod_iff {α β : Type*} {SA : Set α} {SB : Set β} {PA : α → Prop} {PB : β → Prop}
    (hA : SA.Nonempty) (hB : SB.Nonempty) :
    Composition.filterOrT (SA ×ˢ SB) (fun p => PA p.1 ∧ PB p.2) =
        Composition.filterOrT SA PA ×ˢ Composition.filterOrT SB PB ↔
      ¬ ((∃ a ∈ SA, PA a) ∧ (∃ a ∈ SA, ¬ PA a) ∧ ∀ b ∈ SB, ¬ PB b) ∧
      ¬ ((∃ b ∈ SB, PB b) ∧ (∃ b ∈ SB, ¬ PB b) ∧ ∀ a ∈ SA, ¬ PA a) := by
  constructor
  · intro h
    refine ⟨fun ⟨h1, h2, h3⟩ => Composition.filterOrT_prod_ne h2 h1 hB h3 h, fun ⟨h1, h2, h3⟩ => ?_⟩
    obtain ⟨a, ha⟩ := hA; obtain ⟨b, hb, hn⟩ := h2; obtain ⟨b', hb', hp⟩ := h1
    have hm : (a, b) ∈ Composition.filterOrT (SA ×ˢ SB) (fun p => PA p.1 ∧ PB p.2) :=
      ⟨⟨ha, hb⟩, .inr fun p hp hP => h3 p.1 hp.1 hP.1⟩
    rw [h] at hm
    rcases hm.2.2 with h4 | h4
    · exact hn h4
    · exact h4 b' hb' hp
  · rintro ⟨h1, h2⟩
    by_cases pA : ∃ a ∈ SA, PA a <;> by_cases pB : ∃ b ∈ SB, PB b
    · exact Composition.filterOrT_prod _ _ _ _ (iff_of_true pA pB)
    · have allA : ∀ a ∈ SA, PA a := by
        intro a ha; by_contra hc
        exact h1 ⟨pA, ⟨a, ha, hc⟩, fun b hb hp => pB ⟨b, hb, hp⟩⟩
      ext ⟨a, b⟩
      constructor
      · rintro ⟨⟨ha, hb⟩, _⟩
        exact ⟨⟨ha, .inl (allA a ha)⟩, ⟨hb, .inr fun b' hb' hp => pB ⟨b', hb', hp⟩⟩⟩
      · rintro ⟨⟨ha, _⟩, ⟨hb, _⟩⟩
        exact ⟨⟨ha, hb⟩, .inr fun p hp hP => pB ⟨p.2, hp.2, hP.2⟩⟩
    · have allB : ∀ b ∈ SB, PB b := by
        intro b hb; by_contra hc
        exact h2 ⟨pB, ⟨b, hb, hc⟩, fun a ha hp => pA ⟨a, ha, hp⟩⟩
      ext ⟨a, b⟩
      constructor
      · rintro ⟨⟨ha, hb⟩, _⟩
        exact ⟨⟨ha, .inr fun a' ha' hp => pA ⟨a', ha', hp⟩⟩, ⟨hb, .inl (allB b hb)⟩⟩
      · rintro ⟨⟨ha, _⟩, ⟨hb, _⟩⟩
        exact ⟨⟨ha, hb⟩, .inr fun p hp hP => pA ⟨p.1, hp.1, hP.1⟩⟩
    · exact Composition.filterOrT_prod _ _ _ _ (iff_of_false pA pB)

end Lex.BackupRange
