import Lex.FiniteLots

namespace Lex.SmallerFoundation

open Finset Contract FiniteLots

section Weights

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem equal_weight_iff (w : ι → ℝ) (i j : ι) :
    (∀ x y : ι → ℝ, Weak univ w (x ∘ Equiv.swap i j) (y ∘ Equiv.swap i j) ↔ Weak univ w x y) ↔ w i = w j := by
  constructor
  · intro h
    rcases eq_or_ne i j with rfl | hne
    · rfl
    have key : ∀ a b : ι, a ≠ b → (Weak univ w (Pi.single a 1) (Pi.single b 1) ↔ w b ≤ w a) := fun a b hab => by
      rw [weak_iff_caps]
      have e : ∀ (c : ι) (k : ℝ), ∑ t, w t * min ((Pi.single c 1 : ι → ℝ) t) k = w c * (min 1 k - min 0 k) + ∑ t, w t * min 0 k := fun c k => by
        have : ∀ t, w t * min ((Pi.single c 1 : ι → ℝ) t) k = (if t = c then w c * (min 1 k - min 0 k) else 0) + w t * min 0 k := fun t => by
          rcases eq_or_ne t c with rfl | ht
          · simp; ring
          · simp [ht]
        simp only [this, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
      constructor
      · intro hk
        have := hk 1
        rw [e, e] at this
        norm_num at this
        linarith
      · intro hab' k
        rw [e, e]
        have h0 : (0 : ℝ) ≤ min 1 k - min 0 k := sub_nonneg.2 (min_le_min_right k zero_le_one)
        nlinarith [mul_le_mul_of_nonneg_right hab' h0]
    have s1 : (Pi.single i 1 : ι → ℝ) ∘ Equiv.swap i j = Pi.single j 1 := by
      funext t; simp only [Function.comp, Pi.single_apply]; congr 1; rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]
    have s2 : (Pi.single j 1 : ι → ℝ) ∘ Equiv.swap i j = Pi.single i 1 := by
      funext t; simp only [Function.comp, Pi.single_apply]; congr 1; rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]
    have := h (Pi.single i 1) (Pi.single j 1)
    rw [s1, s2, key j i hne.symm, key i j hne] at this
    rcases le_total (w i) (w j) with h' | h'
    · exact le_antisymm h' (this.1 h')
    · exact le_antisymm (this.2 h') h'
  · intro hw x y
    have hs : ∀ t, w (Equiv.swap i j t) = w t := fun t => by
      rcases eq_or_ne t i with rfl | h1
      · rw [Equiv.swap_apply_left, hw]
      rcases eq_or_ne t j with rfl | h2
      · rw [Equiv.swap_apply_right, hw]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    have e : ∀ (z : ι → ℝ) (φ : ℝ → ℝ), ∑ t, w t * φ ((z ∘ Equiv.swap i j) t) = ∑ t, w t * φ (z t) := fun z φ => by
      rw [← Equiv.sum_comp (Equiv.swap i j) fun t => w t * φ (z t)]
      exact sum_congr rfl fun t _ => by simp only [Function.comp, hs]
    exact forall₂_congr fun φ _ => by rw [e, e]

omit [DecidableEq ι] in

theorem weight_by_chance_of_feeling (v p : ι → ℝ) (x y z : ι → ℝ) :
    Weak (univ : Finset (ι × Bool)) (fun t => if t.2 then p t.1 * v t.1 else (1 - p t.1) * v t.1)
        (fun t => if t.2 then x t.1 else z t.1) (fun t => if t.2 then y t.1 else z t.1) ↔
      Weak univ (fun t => p t * v t) x y := by
  unfold Weak
  refine forall₂_congr fun φ _ => ?_
  simp only [← univ_product_univ, sum_product, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, sum_add_distrib]
  exact add_le_add_iff_right _

theorem copies_or_one {u : ℝ} (hu : 0 < u) {m n : ℕ} : (m : ℝ) * u = n * u ↔ m = n := by
  rw [mul_left_inj' hu.ne', Nat.cast_inj]

end Weights

section Bad

variable {S β : Type*} [Fintype S] {pr : S → ℝ} {bad : S → β → Prop}

open Classical in

noncomputable def badChance (pr : S → ℝ) (bad : S → β → Prop) (b : β) : ℝ := ∑ s, if bad s b then pr s else 0

theorem bad_both_ways (h1 : ∑ s, pr s = 1) {b : β} (h0 : 0 < badChance pr bad b) (hh : badChance pr bad b < 1 / 2) :
    (∃ s, bad s b) ∧ ∃ s, ¬ bad s b := by
  classical
  constructor
  · by_contra hn
    push Not at hn
    simp [badChance, hn] at h0
  · by_contra hn
    push Not at hn
    have : badChance pr bad b = 1 := by simp [badChance, hn, h1]
    linarith

open Classical in

theorem minority_iff (A : Finset β) :
    (∀ G ⊆ A, G.Nonempty → ∑ s, pr s * ((G.filter (bad s)).card : ℝ) < (G.card : ℝ) / 2) ↔ ∀ b ∈ A, badChance pr bad b < 1 / 2 := by
  have e : ∀ G : Finset β, ∑ s, pr s * ((G.filter (bad s)).card : ℝ) = ∑ b ∈ G, badChance pr bad b := fun G => by
    unfold badChance
    rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    rw [card_filter, Nat.cast_sum, mul_sum]
    exact sum_congr rfl fun b _ => by split_ifs <;> simp
  constructor
  · intro h b hb
    have := h {b} (singleton_subset_iff.2 hb) (singleton_nonempty b)
    rw [e, sum_singleton, card_singleton] at this
    simpa using this
  · intro h G hG hn
    rw [e]
    calc ∑ b ∈ G, badChance pr bad b < ∑ _b ∈ G, (1 / 2 : ℝ) := sum_lt_sum_of_nonempty hn fun b hb => h b (hG hb)
      _ = (G.card : ℝ) / 2 := by rw [sum_const, nsmul_eq_mul]; ring

theorem chances_leave_a_state_without_bad : ∃ (bad : Fin 4 → Fin 2 → Prop), (∀ b, 0 < badChance (fun _ => (1 / 4 : ℝ)) bad b ∧
    badChance (fun _ => (1 / 4 : ℝ)) bad b < 1 / 2) ∧ (∃ s, ∀ b, ¬ bad s b) ∧ ∃ s, ∀ b, bad s b := by
  refine ⟨fun s _ => s = 0, fun b => ?_, ⟨1, fun _ => one_ne_zero⟩, ⟨0, fun _ => rfl⟩⟩
  unfold badChance
  simp only [sum_ite_eq', mem_univ, ite_true]
  norm_num

end Bad

theorem two_places_iff {p q a e h g : ℝ} (hp : 0 < p) (hq : 0 < q) (he : 0 < e) (hg : 0 < g) :
    Weak univ ![p, q] ![a + e, h] ![a, h + g] ↔ a ≤ h ∧ q * g ≤ p * (min (a + e) (h + g) - a) := by
  rw [weak_iff_caps]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · intro H
    have ha : a ≤ h := by
      by_contra hn
      push Not at hn
      have := H (min a (h + g))
      rw [min_eq_right (min_le_left a (h + g)), min_eq_right (min_le_right a (h + g)),
        min_eq_right ((min_le_left a (h + g)).trans (by linarith)), min_eq_left (le_min hn.le (by linarith))] at this
      have : 0 < q * (min a (h + g) - h) := mul_pos hq (sub_pos.2 (lt_min hn (by linarith)))
      linarith
    refine ⟨ha, ?_⟩
    have := H (h + g)
    rw [min_self, min_eq_left (by linarith : a ≤ h + g), min_eq_left (by linarith : h ≤ h + g)] at this
    linarith
  · rintro ⟨ha, hb⟩ k
    rcases le_total k h with hk | hk
    · rw [min_eq_right hk, min_eq_right (by linarith : k ≤ h + g)]
      have := mul_le_mul_of_nonneg_left (min_le_min_right k (by linarith : a ≤ a + e)) hp.le
      linarith
    rw [min_eq_left (ha.trans hk), min_eq_left hk]
    rcases le_total (h + g) k with hk' | hk'
    · rw [min_eq_left hk']
      have := mul_le_mul_of_nonneg_left (min_le_min_left (a + e) hk') hp.le
      linarith
    rw [min_eq_right hk']
    rcases le_total k (a + e) with hk2 | hk2
    · rw [min_eq_right hk2]
      rcases le_total q p with hqp | hqp
      · nlinarith [mul_le_mul_of_nonneg_right hqp (sub_nonneg.2 hk), mul_le_mul_of_nonneg_left ha hp.le]
      · have h1 : q * g ≤ p * (h + g - a) := hb.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right (min_le_right _ _) _) hp.le)
        nlinarith [mul_le_mul_of_nonneg_left (by linarith : k - h ≤ g) (sub_nonneg.2 hqp)]
    · rw [min_eq_left hk2]
      have h1 : q * g ≤ p * (a + e - a) := hb.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right (min_le_left _ _) _) hp.le)
      nlinarith [mul_le_mul_of_nonneg_left (by linarith : k - h ≤ g) hq.le]

theorem proof_iff {v m u V g d z a b : ℝ} (hv : 0 ≤ v) (hm : 0 ≤ m) (hu : 0 ≤ u) (hV : 0 ≤ V) (hg : 0 ≤ g) (hd : 0 ≤ d) (ha : z ≤ a)
    (hb : z ≤ b - d) : Weak univ ![v, m, u] ![z, a, b - d] ![z - V, a + g, b] ↔ m * g + u * d ≤ v * V := by
  constructor
  · intro H
    have := H.mean
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at this
    linarith
  · intro H
    rw [weak_iff_caps]
    intro k
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rcases le_total k z with hk | hk
    · rw [min_eq_right hk, min_eq_right (hk.trans ha), min_eq_right (hk.trans hb), min_eq_right (by linarith : k ≤ a + g),
        min_eq_right (by linarith : k ≤ b)]
      have := mul_le_mul_of_nonneg_left (min_le_right (z - V) k) hv
      linarith
    · rw [min_eq_left hk, min_eq_left (by linarith : z - V ≤ k)]
      have h1 : min (a + g) k ≤ min a k + g := by
        rw [← min_add_add_right]; exact min_le_min_left _ (by linarith)
      have h2 : min b k ≤ min (b - d) k + d := by
        rw [← min_add_add_right, sub_add_cancel]; exact min_le_min_left _ (by linarith)
      nlinarith [mul_le_mul_of_nonneg_left h1 hm, mul_le_mul_of_nonneg_left h2 hu]

theorem no_proof_rule_from_a_minority {V d s t : ℝ} (hV : 0 < V) (hd : 0 < d) (hs : 0 < s) (ht : 0 < t) (z a b : ℝ) :
    ∃ c : ℝ, 0 < c ∧ c < 1 / 2 ∧ ¬ Weak univ ![c * s, 0, (1 - c) * t] ![z, a, b - d] ![z - V, a, b] := by
  have hD : 0 < s * V + t * d := by positivity
  refine ⟨min (1 / 4) (t * d / (2 * (s * V + t * d))), lt_min (by norm_num) (by positivity), (min_le_left _ _).trans_lt (by norm_num), fun H => ?_⟩
  have := H.mean
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at this
  have h1 := min_le_right (1 / 4 : ℝ) (t * d / (2 * (s * V + t * d)))
  rw [le_div_iff₀ (by positivity)] at h1
  have : 0 < t * d := by positivity
  nlinarith

theorem proof_free_of_delay {c V z a b : ℝ} (hc : 0 ≤ c) (hV : 0 ≤ V) :
    Weak univ ![c, c, 1 - c] ![z, a, b] ![z - V, a, b] := by
  intro φ hφ
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have := mul_le_mul_of_nonneg_left (hφ.1 (by linarith : z - V ≤ z)) hc
  linarith

section Standing

variable {ι : Type*} {P : Finset ι} {w x y c : ι → ℝ}

theorem standing_law_kept (hw : ∀ i ∈ P, 0 ≤ w i) (hc : ∀ i ∈ P, 0 ≤ c i) (h : ¬ Sup P w y x) : ¬ Sup P w (fun i => y i - c i) x := by
  rintro ⟨h1, φ, hφ, hlt⟩
  have le : ∀ ψ, Chooser ψ → ∑ i ∈ P, w i * ψ (y i - c i) ≤ ∑ i ∈ P, w i * ψ (y i) := fun ψ hψ =>
    sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hψ.1 (by linarith [hc i hi])) (hw i hi)
  exact h ⟨fun ψ hψ => (h1 ψ hψ).trans (le ψ hψ), φ, hφ, hlt.trans_le (le φ hφ)⟩

theorem tie_kept (hw : ∀ i ∈ P, 0 ≤ w i) (hc : ∀ i ∈ P, 0 ≤ c i) {j : ι} (hj : j ∈ P) (hwj : 0 < w j) (hcj : 0 < c j)
    (tie : ∀ φ, Chooser φ → ∑ i ∈ P, w i * φ (y i) = ∑ i ∈ P, w i * φ (x i)) : Sup P w x (fun i => y i - c i) := by
  have hs : Sup P w y (fun i => y i - c i) := sup_of_le hw (fun i hi => by linarith [hc i hi]) hj hwj (by linarith)
  exact ⟨fun φ hφ => (hs.1 φ hφ).trans (tie φ hφ).le, by
    obtain ⟨φ, hφ, hlt⟩ := hs.2; exact ⟨φ, hφ, hlt.trans_eq (tie φ hφ)⟩⟩

theorem standing_not_alone : ¬ Weak univ (fun _ : Fin 2 => (1 : ℝ)) ![0, 3] ![1, 1 - 1 / 2] ∧
    ¬ Weak univ (fun _ : Fin 2 => (1 : ℝ)) ![1, 1 - 1 / 2] ![0, 3] := by
  constructor
  · intro h
    have := weak_iff_caps.1 h (1 / 2)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at this
    norm_num at this
  · intro h
    have := h.mean
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at this
    norm_num at this

theorem standing_law_kept_tests {α : Type*} {tests : List (α → Prop)} {X Y : α} :
    X ∈ MinCascade.undom tests {X, Y} ↔ ¬ MinCascade.Dom tests X Y := by
  constructor
  · exact fun h => h.2 Y (Or.inr rfl)
  · refine fun h => ⟨Or.inl rfl, fun b hb => ?_⟩
    rcases hb with rfl | hb
    · rintro ⟨-, h2⟩
      obtain ⟨t, ht, a, b⟩ := h2
      exact b a
    · rw [Set.mem_singleton_iff.1 hb]; exact h

end Standing

theorem floor_keeps {α : Type*} {tests : List (α → Prop)} {floor : α → Prop} (hf : floor ∈ tests) {K D : α} (hK : floor K) (hD : ¬ floor D)
    (rest : ∀ t ∈ tests, t D → t K) : D ∉ MinCascade.undom tests {K, D} := fun h => h.2 K (Or.inl rfl) ⟨rest, floor, hf, hK, hD⟩

theorem later_generations_iff {n : ℕ} (hn : 0 < n) {a e h g : ℝ} (he : 0 < e) (hg : 0 < g) :
    Weak univ ![(n : ℝ), 1] ![a + e, h] ![a, h + g] ↔ a ≤ h ∧ g ≤ n * (min (a + e) (h + g) - a) := by
  rw [two_places_iff (Nat.cast_pos.2 hn) one_pos he hg, one_mul]

theorem one_death_against_chances {r z e : ℝ} (hr : 0 < r) (he : 0 < e) :
    (Weak univ ![r, 1] ![z - e + e, z - e] ![z - e, z - e + e] ↔ 1 ≤ r) ∧
      (Weak univ ![1, r] ![z - e + e, z - e] ![z - e, z - e + e] ↔ r ≤ 1) := by
  rw [two_places_iff hr one_pos he he, two_places_iff one_pos hr he he, min_self]
  constructor
  · constructor
    · rintro ⟨-, h⟩; nlinarith
    · exact fun h => ⟨le_rfl, by nlinarith⟩
  · constructor
    · rintro ⟨-, h⟩; nlinarith
    · exact fun h => ⟨le_rfl, by nlinarith⟩

theorem own_risks_not_derived :
    Sup univ (fun _ : Fin 2 => (1 / 2 : ℝ)) (fun _ => (10 + 0) / 2) (fun _ => 4) ∧
      ¬ Weak univ (fun _ : Fin 2 => (1 / 2 : ℝ)) ![10, 0] (fun _ => 4) ∧ ¬ Weak univ (fun _ : Fin 2 => (1 / 2 : ℝ)) (fun _ => 4) ![10, 0] := by
  refine ⟨sup_of_le (fun _ _ => by norm_num) (fun _ _ => by norm_num) (mem_univ 0) (by norm_num) (by norm_num), fun h => ?_, fun h => ?_⟩
  · have := weak_iff_caps.1 h 4
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at this
    norm_num at this
  · have := h.mean
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at this
    norm_num at this

end Lex.SmallerFoundation
