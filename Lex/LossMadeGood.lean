import Lex.FiniteLots
import Lex.DueProcess

namespace Lex.LossMadeGood

open Finset FiniteLots

variable {ι : Type*} {J : Finset ι} {v b c : ι → ℝ}

theorem losers_weak {w x L : ℝ} (hv : ∀ j ∈ J, 0 ≤ v j) (hc : ∀ j ∈ J, 0 ≤ c j) (hL : 0 ≤ L)
    (h1 : ∀ j ∈ J, x - L ≤ b j - c j) (h2 : ∀ j ∈ J, x ≤ b j) (hm : ∑ j ∈ J, v j * c j ≤ w * L) :
    ∀ φ, Chooser φ → w * φ (x - L) + ∑ j ∈ J, v j * φ (b j) ≤ w * φ x + ∑ j ∈ J, v j * φ (b j - c j) := by
  intro φ hφ
  have key : ∑ j ∈ J, v j * φ (b j) - ∑ j ∈ J, v j * φ (b j - c j) ≤ w * (φ x - φ (x - L)) := by
    rw [← Finset.sum_sub_distrib]
    rcases hL.eq_or_lt with h0 | h0
    ·
      have hz : ∀ j ∈ J, v j * φ (b j) - v j * φ (b j - c j) = 0 := by
        have hs : ∑ j ∈ J, v j * c j = 0 :=
          le_antisymm (by rw [← h0, mul_zero] at hm; exact hm) (Finset.sum_nonneg fun j hj => mul_nonneg (hv j hj)
              (hc j hj))
        intro j hj
        rcases mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun j hj => mul_nonneg (hv j hj) (hc j hj)).1 hs j
            hj) with h | h
        · rw [h]; ring
        · rw [h, sub_zero, sub_self]
      rw [Finset.sum_eq_zero hz, ← h0, sub_zero, sub_self, mul_zero]
    · have hs : 0 ≤ φ x - φ (x - L) := sub_nonneg.2 (hφ.1 (by linarith))
      have e : ∀ j ∈ J, v j * φ (b j) - v j * φ (b j - c j) ≤ v j * c j * ((φ x - φ (x - L)) / L) := by
        intro j hj
        rcases (hc j hj).eq_or_lt with h | h
        · rw [← h, sub_zero, sub_self, mul_zero, zero_mul]
        · have hch := DueProcess.chord_le hφ h0 h (h1 j hj) (h2 j hj)
          have : φ (b j) - φ (b j - c j) ≤ c j * ((φ x - φ (x - L)) / L) := by
            rw [mul_div_assoc', le_div_iff₀ h0]; linarith
          calc v j * φ (b j) - v j * φ (b j - c j) = v j * (φ (b j) - φ (b j - c j)) := by ring
            _ ≤ v j * (c j * ((φ x - φ (x - L)) / L)) := mul_le_mul_of_nonneg_left this (hv j hj)
            _ = _ := by ring
      calc ∑ j ∈ J, (v j * φ (b j) - v j * φ (b j - c j)) ≤ ∑ j ∈ J, v j * c j * ((φ x - φ (x - L)) / L) :=
            Finset.sum_le_sum e
        _ = (∑ j ∈ J, v j * c j) * ((φ x - φ (x - L)) / L) := by rw [Finset.sum_mul]
        _ ≤ w * L * ((φ x - φ (x - L)) / L) := mul_le_mul_of_nonneg_right hm (div_nonneg hs h0.le)
        _ = w * (φ x - φ (x - L)) := by field_simp
  linarith

theorem made_good {d g x l : ℝ} (hc : ∀ j ∈ J, 0 ≤ c j) (hcl : ∑ j ∈ J, c j ≤ l) (hcg : ∑ j ∈ J, c j ≤ g)
    (h1 : ∀ j ∈ J, d ≤ b j - c j) (h2 : ∀ j ∈ J, x - l ≤ b j - c j) (h3 : ∀ j ∈ J, d + ∑ i ∈ J, c i ≤ b j)
    (h4 : ∀ j ∈ J, x - l + ∑ i ∈ J, c i ≤ b j) :
    ∀ φ, Chooser φ → φ x + φ d + ∑ j ∈ J, φ (b j) ≤ φ x + φ (d + g) + ∑ j ∈ J, φ (b j - c j) ∧
      φ (x - l) + φ (d + g) + ∑ j ∈ J, φ (b j) ≤ φ x + φ (d + g) + ∑ j ∈ J, φ (b j - c j) := by
  intro φ hφ
  have hs : 0 ≤ ∑ j ∈ J, c j := Finset.sum_nonneg hc
  have k : ∀ z : ℝ, (∀ j ∈ J, z ≤ b j - c j) → (∀ j ∈ J, z + ∑ i ∈ J, c i ≤ b j) →
      φ z + ∑ j ∈ J, φ (b j) ≤ φ (z + ∑ j ∈ J, c j) + ∑ j ∈ J, φ (b j - c j) := by
    intro z hz hz'
    have := losers_weak (J := J) (v := fun _ => 1) (b := b) (c := c) (w := 1) (x := z + ∑ j ∈ J, c j)
      (L := ∑ j ∈ J, c j) (fun _ _ => zero_le_one) hc hs (fun j hj => by linarith [hz j hj]) hz' (by simp) φ hφ
    simpa using this
  constructor
  · have := k d h1 h3
    have : φ (d + ∑ j ∈ J, c j) ≤ φ (d + g) := hφ.1 (by linarith)
    linarith
  · have := k (x - l) h2 h4
    have : φ (x - l + ∑ j ∈ J, c j) ≤ φ x := hφ.1 (by linarith)
    linarith

theorem made_good_before {d g x l : ℝ} (hc : ∀ j ∈ J, 0 ≤ c j) (hcl : ∑ j ∈ J, c j ≤ l) (hcg : ∑ j ∈ J, c j ≤ g)
    (h1 : ∀ j ∈ J, d + g ≤ b j) (h2 : ∀ j ∈ J, x ≤ b j) :
    ∀ φ, Chooser φ → φ x + φ d + ∑ j ∈ J, φ (b j) ≤ φ x + φ (d + g) + ∑ j ∈ J, φ (b j - c j) ∧
      φ (x - l) + φ (d + g) + ∑ j ∈ J, φ (b j) ≤ φ x + φ (d + g) + ∑ j ∈ J, φ (b j - c j) :=
  made_good hc hcl hcg (fun j hj => by linarith [h1 j hj, Finset.single_le_sum hc hj])
    (fun j hj => by linarith [h2 j hj, Finset.single_le_sum hc hj]) (fun j hj => by linarith [h1 j hj])
    fun j hj => by linarith [h2 j hj]

theorem made_good_one {d g x l p m : ℝ} (hm : 0 ≤ m) (hl : m ≤ l) (hg : m ≤ g) (h1 : d ≤ p - m) (h2 : x - l ≤ p - m) :
    ∀ φ, Chooser φ → φ x + φ d + φ p ≤ φ x + φ (d + g) + φ (p - m) ∧
      φ (x - l) + φ (d + g) + φ p ≤ φ x + φ (d + g) + φ (p - m) := by
  intro φ hφ
  have := made_good (J := (univ : Finset Unit)) (b := fun _ => p) (c := fun _ => m) (d := d) (g := g) (x := x) (l := l)
    (fun _ _ => hm) (by simpa using hl) (by simpa using hg) (fun _ _ => h1) (fun _ _ => h2)
    (fun _ _ => by simp; linarith) (fun _ _ => by simp; linarith) φ hφ
  simpa using this

theorem made_good_needs_start : ∃ φ, Chooser φ ∧
    φ 10 + φ 10 + ∑ _j : Fin 10, φ (1 - 1) < φ 10 + φ 0 + ∑ _j : Fin 10, φ 1 ∧
    φ 10 + φ 10 + ∑ _j : Fin 10, φ (1 - 1) < φ (10 - 10) + φ 10 + ∑ _j : Fin 10, φ 1 := by
  refine ⟨_, chooser_min 1, ?_, ?_⟩ <;> norm_num [Finset.sum_const]

theorem moved_to_many_iff {n : ℕ} (hn : 0 < n) {x z H : ℝ} (hH : 0 < H) :
    (∀ φ, Chooser φ → φ (x - H) + n * φ z ≤ φ x + n * φ (z - H / n)) ↔ x ≤ z := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  constructor
  · intro h
    by_contra hz
    have hzx : z < x := not_le.1 hz
    have h1 := h _ (chooser_min z)
    simp only [min_self] at h1
    rw [min_eq_right hzx.le, min_eq_left (by linarith [div_pos hH hn'] : z - H / n ≤ z)] at h1
    have e : (n : ℝ) * (z - H / n) = n * z - H := by field_simp
    rw [e] at h1
    have : z - H < min (x - H) z := lt_min (by linarith) (by linarith)
    linarith
  · intro hxz φ hφ
    have hle : H / n ≤ H := div_le_self hH.le (by exact_mod_cast hn)
    have := losers_weak (J := (univ : Finset (Fin n))) (v := fun _ => 1) (b := fun _ => z) (c := fun _ => H / n) (w
      := 1)
      (x := x) (L := H) (fun _ _ => zero_le_one) (fun _ _ => (div_pos hH hn').le) hH.le (fun _ _ => by linarith)
      (fun _ _ => hxz) (by simp only [one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                           exact le_of_eq (by field_simp)) φ hφ
    simpa using this

theorem moved_to_payers {x H : ℝ} (hc : ∀ j ∈ J, 0 ≤ c j) (hs : ∑ j ∈ J, c j = H) (hb : ∀ j ∈ J, x ≤ b j) :
    ∀ φ, Chooser φ → φ (x - H) + ∑ j ∈ J, φ (b j) ≤ φ x + ∑ j ∈ J, φ (b j - c j) := by
  intro φ hφ
  have hcH : ∀ j ∈ J, c j ≤ H := fun j hj => hs ▸ Finset.single_le_sum hc hj
  have := losers_weak (J := J) (v := fun _ => 1) (b := b) (c := c) (w := 1) (x := x) (L := H) (fun _ _ => zero_le_one)
    hc (hs ▸ Finset.sum_nonneg hc) (fun j hj => by linarith [hb j hj, hcH j hj]) hb (by simp [hs]) φ hφ
  simpa using this

theorem victim_first {w a D t T : ℝ} (hv : ∀ j ∈ J, 0 ≤ v j) (hc : ∀ j ∈ J, 0 ≤ c j) (htT : t ≤ T) (hTD : T ≤ D)
    (hb : ∀ j ∈ J, a + D ≤ b j - c j) (hm : ∑ j ∈ J, v j * c j ≤ w * (T - t)) :
    ∀ φ, Chooser φ → w * φ (a + t) + ∑ j ∈ J, v j * φ (b j) ≤ w * φ (a + T) + ∑ j ∈ J, v j * φ (b j - c j) := by
  intro φ hφ
  have := losers_weak (J := J) (v := v) (b := b) (c := c) (w := w) (x := a + T) (L := T - t) hv hc (by linarith)
    (fun j hj => by linarith [hb j hj]) (fun j hj => by linarith [hb j hj, hc j hj]) hm φ hφ
  rwa [show a + T - (T - t) = a + t by ring] at this

theorem who_is_paid_iff {r b c : ℝ} (hc : 0 < c) :
    ((∀ φ, Chooser φ → φ (r - c) + φ (b + c) ≤ φ r + φ b) ∧ ∃ φ, Chooser φ ∧ φ (r - c) + φ (b + c) < φ r + φ b) ↔
      r - c < b := by
  constructor
  · rintro ⟨-, φ, hφ, h⟩
    by_contra hb
    have h1 := DueProcess.chord_le hφ hc hc (a := b + c) (v := r) (by linarith [not_lt.1 hb])
      (by linarith [not_lt.1 hb])
    rw [show b + c - c = b by ring] at h1
    have h2 := le_of_mul_le_mul_left h1 hc
    linarith
  · intro hb
    refine ⟨fun φ hφ => ?_, _, chooser_min (min r b), ?_⟩
    · have h1 := DueProcess.chord_le hφ hc hc (a := r) (v := b + c) (by linarith) (by linarith)
      rw [show b + c - c = b by ring] at h1
      have h2 := le_of_mul_le_mul_left h1 hc
      linarith
    · rw [min_eq_right (min_le_left r b), min_eq_right (min_le_right r b),
        min_eq_right ((min_le_right r b).trans (by linarith : b ≤ b + c)),
        min_eq_left (le_min (by linarith) hb.le)]
      exact add_lt_add_of_lt_of_le (lt_min (by linarith) hb) le_rfl

theorem cost_met_sup {n : ℕ} (hn : 0 < n) {F c : ℝ} (hc : 0 < c) :
    (∀ φ, Chooser φ → n * φ F + φ (F - c) ≤ (n + 1) * φ (F - c / (n + 1))) ∧
      ∃ φ, Chooser φ ∧ n * φ F + φ (F - c) < (n + 1) * φ (F - c / (n + 1)) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h1 : (0 : ℝ) < n + 1 := by linarith
  constructor
  · intro φ hφ
    have h := hφ.2.2 (Set.mem_univ F) (Set.mem_univ (F - c)) (div_nonneg hn'.le h1.le) (div_nonneg zero_le_one h1.le)
      (by field_simp : (n : ℝ) / (n + 1) + 1 / (n + 1) = 1)
    simp only [smul_eq_mul] at h
    rw [show (n : ℝ) / (n + 1) * F + 1 / (n + 1) * (F - c) = F - c / (n + 1) by field_simp; ring] at h
    have h2 := mul_le_mul_of_nonneg_left h h1.le
    rw [show ((n : ℝ) + 1) * (n / (n + 1) * φ F + 1 / (n + 1) * φ (F - c)) = n * φ F + φ (F - c) by field_simp] at h2
    exact h2
  · refine ⟨_, chooser_min (F - c / (n + 1)), ?_⟩
    have hlt : c / (n + 1) < c := div_lt_self hc (by linarith)
    have hpos : 0 < c / (n + 1) := div_pos hc h1
    simp only [min_self]
    rw [min_eq_right (by linarith : F - c / (n + 1) ≤ F), min_eq_left (by linarith : F - c ≤ F - c / (n + 1))]
    linarith

theorem part_moved {w u a m p : ℝ} (hu : 0 ≤ u) (huw : u ≤ w) (hm : 0 ≤ m) (hp : a ≤ p) :
    ∀ φ, Chooser φ → w * φ (a - m) + u * φ p ≤ w * φ a + u * φ (p - m) := by
  intro φ hφ
  have := losers_weak (J := (univ : Finset Unit)) (v := fun _ => u) (b := fun _ => p) (c := fun _ => m) (w := w) (x
    := a)
    (L := m) (fun _ _ => hu) (fun _ _ => hm) hm (fun _ _ => by linarith) (fun _ _ => hp)
    (by simpa using mul_le_mul_of_nonneg_right huw hm) φ hφ
  simpa using this

theorem topup_iff {k : ℕ} (hk : 0 < k) {u lam z : ℝ} (hu : 0 < u) (hl : 0 ≤ lam) :
    (∀ φ, Chooser φ → φ (z - u) + k * φ z ≤ φ z + k * φ (z - lam * u / k)) ↔ lam ≤ 1 := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  constructor
  · intro h
    have h1 := h id chooser_id
    simp only [id] at h1
    have e : (k : ℝ) * (z - lam * u / k) = k * z - lam * u := by field_simp
    rw [e] at h1
    by_contra hn
    have := mul_lt_mul_of_pos_right (not_le.1 hn) hu
    linarith
  · intro h φ hφ
    have hle : lam * u ≤ u := by nlinarith
    have h1 : lam * u / k ≤ u := (div_le_self (mul_nonneg hl hu.le) (by exact_mod_cast hk)).trans hle
    have := losers_weak (J := (univ : Finset (Fin k))) (v := fun _ => 1) (b := fun _ => z) (c := fun _ => lam * u / k)
      (w := 1) (x := z) (L := u) (fun _ _ => zero_le_one) (fun _ _ => div_nonneg (mul_nonneg hl hu.le) hk'.le) hu.le
      (fun _ _ => by linarith) (fun _ _ => le_rfl)
      (by simp only [one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [mul_div_cancel₀ _ hk'.ne']; exact hle) φ hφ
    simpa using this

theorem topup_never_iff {k : ℕ} (hk : 0 < k) {u lam z : ℝ} (hu : 0 < u) :
    (∀ φ, Chooser φ → φ z + k * φ (z - lam * u / k) ≤ φ (z - u) + k * φ z) ↔ k ≤ lam := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have h1k : (1 : ℝ) ≤ k := by exact_mod_cast hk
  constructor
  · intro h
    by_contra hn
    have hlt : lam * u / k < u := by rw [div_lt_iff₀ hk']; nlinarith [not_le.1 hn]
    have h1 := h _ (chooser_min (z - max (lam * u / k) 0))
    have e0 : z - max (lam * u / k) 0 ≤ z := by linarith [le_max_right (lam * u / k) 0]
    have e1 : z - max (lam * u / k) 0 ≤ z - lam * u / k := by linarith [le_max_left (lam * u / k) 0]
    have e2 : z - u < z - max (lam * u / k) 0 := by linarith [max_lt hlt hu]
    rw [min_eq_right e0, min_eq_right e1, min_eq_left e2.le] at h1
    linarith
  · intro h φ hφ
    have hle : u ≤ lam * u / k := by rw [le_div_iff₀ hk']; nlinarith
    have h1 := mul_le_mul_of_nonneg_left (hφ.1 (by linarith : z - lam * u / k ≤ z - u)) hk'.le
    have h2 := mul_le_mul_of_nonneg_left (hφ.1 (by linarith : z - u ≤ z)) (sub_nonneg.2 h1k)
    linarith

end Lex.LossMadeGood
