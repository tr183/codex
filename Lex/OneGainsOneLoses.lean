import Lex.FiniteLots
import Lex.OneHarm

namespace Lex.OneGainsOneLoses

open Finset Contract FiniteLots

variable {a b d g m n : ℝ}

theorem steeper_below {φ : ℝ → ℝ} (hφ : Chooser φ) {a u b c : ℝ} (hu : 0 < u) (hab : a ≤ b) (hbc : b < c) (huc : a + u ≤ c) :
    (φ c - φ b) / (c - b) ≤ (φ (a + u) - φ a) / u := by
  have hc : ConvexOn ℝ Set.univ (-φ) := hφ.2.neg
  have h1 := hc.secant_mono (Set.mem_univ a) (Set.mem_univ (a + u)) (Set.mem_univ c) (by linarith) (by linarith) huc
  have h1' : (φ c - φ a) / (c - a) ≤ (φ (a + u) - φ a) / u := by
    simp only [Pi.neg_apply] at h1
    rw [show a + u - a = u by ring, show -φ (a + u) - -φ a = -(φ (a + u) - φ a) by ring, show -φ c - -φ a = -(φ c - φ a) by ring, neg_div, neg_div] at h1
    linarith
  refine le_trans ?_ h1'
  rcases hab.eq_or_lt with rfl | hab
  · exact le_rfl
  have h2 := hc.secant_mono (Set.mem_univ c) (Set.mem_univ a) (Set.mem_univ b) (by linarith) hbc.ne hab.le
  simp only [Pi.neg_apply] at h2
  rw [show -φ a - -φ c = φ c - φ a by ring, show -φ b - -φ c = φ c - φ b by ring, show a - c = -(c - a) by ring, show b - c = -(c - b) by ring, div_neg, div_neg] at h2
  linarith

theorem trade_weak_iff (hm : 0 ≤ m) (hn : 0 < n) (hg : 0 ≤ g) (hd : 0 < d) :
    (∀ φ, Chooser φ → m * φ a + n * φ (b + d) ≤ m * φ (a + g) + n * φ b) ↔ a ≤ b ∧ n * d ≤ m * min g (b + d - a) := by
  constructor
  · intro h
    have hab : a ≤ b := by
      by_contra hc
      have h1 := h _ (chooser_min (min a (b + d)))
      rw [min_eq_right (min_le_left a (b + d)), min_eq_right (min_le_right a (b + d)), min_eq_right ((min_le_left a (b + d)).trans (by linarith)), min_eq_left (show b ≤ min a (b + d) from le_min (not_le.1 hc).le (by linarith))] at h1
      have h2 : b < min a (b + d) := lt_min (not_le.1 hc) (by linarith)
      nlinarith
    refine ⟨hab, ?_⟩
    have h1 := h _ (chooser_min (b + d))
    rw [min_eq_left (by linarith : a ≤ b + d), min_self, min_eq_left (by linarith : b ≤ b + d)] at h1
    have h2 : min (a + g) (b + d) = a + min g (b + d - a) := by
      rw [← min_add_add_left]; congr 1; ring
    rw [h2] at h1; linarith
  · rintro ⟨hab, h⟩ φ hφ
    set u := min g (b + d - a) with hu
    have hu0 : 0 < u := by
      by_contra hc
      have : 0 < n * d := mul_pos hn hd
      nlinarith [mul_nonneg hm (neg_nonneg.2 (not_lt.1 hc))]
    have h1 := steeper_below hφ hu0 hab (by linarith : b < b + d) (by linarith [min_le_right g (b + d - a)])
    rw [show b + d - b = d by ring, div_le_div_iff₀ hd hu0] at h1
    have h2 : φ (a + u) ≤ φ (a + g) := hφ.1 (by linarith [min_le_left g (b + d - a)])
    have h3 : 0 ≤ φ (b + d) - φ b := sub_nonneg.2 (hφ.1 (by linarith))
    have h4 : n * (φ (b + d) - φ b) * (d * u) ≤ m * (φ (a + u) - φ a) * (d * u) := by
      calc n * (φ (b + d) - φ b) * (d * u) = (n * d) * (u * (φ (b + d) - φ b)) := by ring
        _ ≤ (m * u) * (u * (φ (b + d) - φ b)) := mul_le_mul_of_nonneg_right h (mul_nonneg hu0.le h3)
        _ = m * u * ((φ (b + d) - φ b) * u) := by ring
        _ ≤ m * u * ((φ (a + u) - φ a) * d) := mul_le_mul_of_nonneg_left h1 (mul_nonneg hm hu0.le)
        _ = _ := by ring
    have h5 := le_of_mul_le_mul_right h4 (mul_pos hd hu0)
    nlinarith [mul_le_mul_of_nonneg_left h2 hm]

theorem trade_sup_iff (hm : 0 ≤ m) (hn : 0 < n) (hg : 0 ≤ g) (hd : 0 < d) :
    ((∀ φ, Chooser φ → m * φ a + n * φ (b + d) ≤ m * φ (a + g) + n * φ b) ∧ ∃ φ, Chooser φ ∧ m * φ a + n * φ (b + d) < m * φ (a + g) + n * φ b) ↔
      (a ≤ b ∧ n * d ≤ m * min g (b + d - a)) ∧ ¬ (a = b ∧ m = n ∧ g = d) := by
  rw [trade_weak_iff hm hn hg hd]
  refine and_congr_right fun ⟨hab, h⟩ => ⟨?_, fun hne => ?_⟩
  · rintro ⟨φ, _, h1⟩ ⟨rfl, rfl, rfl⟩; linarith
  have hnd : 0 < n * d := mul_pos hn hd
  have hu0 : 0 < min g (b + d - a) := by
    by_contra hc
    nlinarith [mul_nonneg hm (neg_nonneg.2 (not_lt.1 hc))]
  have hg0 : 0 < g := hu0.trans_le (min_le_left _ _)
  have hm0 : 0 < m := lt_of_le_of_ne hm fun h0 => by rw [← h0] at h; linarith
  by_cases hs : n * d < m * g
  · exact ⟨id, chooser_id, by simp only [id]; linarith⟩
  have hge : m * g ≤ n * d := not_lt.1 hs
  have hgu : min g (b + d - a) = g := le_antisymm (min_le_left _ _) (le_of_mul_le_mul_left (hge.trans h) hm0)
  rcases hab.eq_or_lt with rfl | hab
  · have hgd : g ≤ d := by have := min_le_right g (a + d - a); rw [hgu] at this; linarith
    have hgd : g < d := lt_of_le_of_ne hgd fun e => hne ⟨rfl, by
      have := le_antisymm (hge) (hgu ▸ h); rw [e] at this; exact mul_right_cancel₀ hd.ne' this, e⟩
    refine ⟨_, chooser_min (a + g), ?_⟩
    rw [min_eq_left (by linarith : a ≤ a + g), min_self, min_eq_right (by linarith : a + g ≤ a + d)]
    have : n < m := by
      by_contra hc
      nlinarith [mul_le_mul_of_nonneg_right (not_lt.1 hc) hg0.le, mul_lt_mul_of_pos_left hgd hn, hgu ▸ h]
    nlinarith
  · refine ⟨_, chooser_min b, ?_⟩
    rw [min_eq_left hab.le, min_self, min_eq_right (by linarith : b ≤ b + d)]
    have := mul_lt_mul_of_pos_left (lt_min (by linarith : a < a + g) hab) hm0
    linarith

theorem undo_weak_iff (hm : 0 < m) (hn : 0 ≤ n) (hg : 0 < g) (hd : 0 ≤ d) :
    (∀ φ, Chooser φ → m * φ (a + g) + n * φ b ≤ m * φ a + n * φ (b + d)) ↔ b ≤ a ∧ m * g ≤ n * min d (a + g - b) := by
  rw [← trade_weak_iff hn hm hd hg]
  exact forall₂_congr fun φ _ => by constructor <;> intro h <;> linarith

theorem both_left_iff (hm : 0 < m) (hn : 0 < n) (hg : 0 < g) (hd : 0 < d) :
    ((¬ ∀ φ, Chooser φ → m * φ a + n * φ (b + d) ≤ m * φ (a + g) + n * φ b) ∧ ¬ ∀ φ, Chooser φ → m * φ (a + g) + n * φ b ≤ m * φ a + n * φ (b + d)) ↔
      (b < a ∨ m * min g (b + d - a) < n * d) ∧ (a < b ∨ n * min d (a + g - b) < m * g) := by
  rw [trade_weak_iff hm.le hn hg.le hd, undo_weak_iff hm hn.le hg hd.le, not_and_or, not_and_or, not_le, not_le, not_le, not_le]

theorem equal_sides (hg : 0 ≤ g) (hd : 0 < d) : (∀ φ, Chooser φ → φ a + φ (b + d) ≤ φ (a + g) + φ b) ↔ a ≤ b ∧ d ≤ g := by
  have h := trade_weak_iff (a := a) (b := b) zero_le_one one_pos hg hd
  simp only [one_mul] at h
  rw [h]
  exact and_congr_right fun hab => ⟨fun h => h.trans (min_le_left _ _), fun h => le_min h (by linarith)⟩

theorem charge_weak_iff {u v : ℝ} (hm : 0 < m) (hn : 0 ≤ n) (hu : 0 < u) (hv : 0 ≤ v) :
    (∀ φ, Chooser φ → m * φ a + n * φ (b - v) ≤ m * φ (a - u) + n * φ b) ↔ b - v ≤ a - u ∧ m * u ≤ n * min v (a - (b - v)) := by
  have h := trade_weak_iff (a := b - v) (b := a - u) hn hm hv hu
  simp only [sub_add_cancel] at h
  rw [← h]
  exact forall₂_congr fun φ _ => by rw [add_comm (m * _), add_comm (m * _)]

theorem charge_equal_iff {u v : ℝ} (hu : 0 < u) (hv : 0 ≤ v) : (∀ φ, Chooser φ → φ a + φ (b - v) ≤ φ (a - u) + φ b) ↔ b - v ≤ a - u ∧ u ≤ v := by
  have h := charge_weak_iff (a := a) (b := b) one_pos zero_le_one hu hv
  simp only [one_mul] at h
  rw [h]
  exact and_congr_right fun h1 => ⟨fun h => h.trans (min_le_left _ _), fun h => le_min h (by linarith)⟩

theorem charge_of_fewer_or_higher {u v : ℝ} (hm : 0 < m) (hn : 0 ≤ n) (hu : 0 < u) (hv : 0 ≤ v) (total : m * u ≤ n * v) (low : b - v ≤ a - u) (h : m ≤ n ∨ b ≤ a) :
    ∀ φ, Chooser φ → m * φ a + n * φ (b - v) ≤ m * φ (a - u) + n * φ b := by
  refine (charge_weak_iff hm hn hu hv).2 ⟨low, ?_⟩
  rcases h with h | h
  · rcases min_cases v (a - (b - v)) with ⟨e, _⟩ | ⟨e, _⟩
    · rw [e]; exact total
    · rw [e]
      exact (mul_le_mul_of_nonneg_left (by linarith : u ≤ a - (b - v)) hm.le).trans (mul_le_mul_of_nonneg_right h (by linarith))
  · rw [min_eq_left (by linarith : v ≤ a - (b - v))]; exact total

theorem shared_payment_iff {N : ℕ} {lam t x : ℝ} (hN : 0 < N) (hl : 1 ≤ lam) (hx : 0 < x) :
    (∀ φ, Chooser φ → φ b + N * φ (t - lam * x / N) ≤ φ (b - x) + N * φ t) ↔ t - lam * x / N ≤ b - x := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have h := charge_weak_iff (a := b) (b := t) (u := x) (v := lam * x / N) one_pos hN0.le hx (by positivity)
  simp only [one_mul] at h
  rw [h]
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  have e : (N : ℝ) * (lam * x / N) = lam * x := by field_simp
  rcases min_cases (lam * x / N) (b - (t - lam * x / N)) with ⟨e', _⟩ | ⟨e', _⟩
  · rw [e', e]; nlinarith
  · rw [e']; nlinarith

theorem transfer_sup_iff (hm : 0 < m) (hn : 0 < n) (hg : 0 < g) (hd : 0 < d) (same : m * g = n * d) :
    ((∀ φ, Chooser φ → m * φ a + n * φ (b + d) ≤ m * φ (a + g) + n * φ b) ∧ ∃ φ, Chooser φ ∧ m * φ a + n * φ (b + d) < m * φ (a + g) + n * φ b) ↔
      (a < b ∨ a = b ∧ n < m) ∧ (n ≤ m ∨ a + g ≤ b + d) := by
  rw [trade_sup_iff hm.le hn hg.le hd, ← same]
  have key : m * g ≤ m * min g (b + d - a) ↔ a + g ≤ b + d := by
    rw [mul_le_mul_iff_right₀ hm, le_min_iff]
    exact ⟨fun h => by linarith [h.2], fun h => ⟨le_rfl, by linarith⟩⟩
  rw [key]
  have hle : n ≤ m → g ≤ d := fun h => by
    by_contra hc
    nlinarith [mul_lt_mul_of_pos_left (not_le.1 hc) hm, mul_le_mul_of_nonneg_right h hd.le]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨?_, Or.inr h2⟩
    rcases h1.eq_or_lt with e | h1
    · refine Or.inr ⟨e, ?_⟩
      have hgd : g ≤ d := by linarith
      by_contra hc
      rcases (not_lt.1 hc).eq_or_lt with e' | h4
      · exact h3 ⟨e, e', by rw [e'] at same; exact mul_left_cancel₀ hn.ne' same⟩
      · nlinarith [mul_lt_mul_of_pos_right h4 hg, mul_le_mul_of_nonneg_left hgd hn.le]
    · exact Or.inl h1
  · rintro ⟨h1, h2⟩
    have hab : a ≤ b := h1.elim le_of_lt fun h => h.1.le
    refine ⟨⟨hab, h2.elim (fun h => by linarith [hle h]) id⟩, fun h => ?_⟩
    rcases h1 with h1 | h1
    · exact h1.ne h.1
    · exact h1.2.ne h.2.1.symm

theorem costly_transfer {lam x : ℝ} (hl : 1 < lam) (hx : 0 < x) :
    (a < b → (¬ ∀ φ, Chooser φ → φ a + φ (b + lam * x) ≤ φ (a + x) + φ b) ∧ ¬ ∀ φ, Chooser φ → φ (a + x) + φ b ≤ φ a + φ (b + lam * x)) ∧
      (b ≤ a → (∀ φ, Chooser φ → φ (a + x) + φ b ≤ φ a + φ (b + lam * x)) ∧ ∃ φ, Chooser φ ∧ φ (a + x) + φ b < φ a + φ (b + lam * x)) := by
  have hlx : x < lam * x := by nlinarith
  have hlx0 : 0 < lam * x := by linarith
  have h := both_left_iff (a := a) (b := b) (g := x) (d := lam * x) one_pos one_pos hx hlx0
  have h' := undo_weak_iff (a := a) (b := b) (g := x) (d := lam * x) one_pos zero_le_one hx hlx0.le
  simp only [one_mul] at h h'
  exact ⟨fun hab => h.2 ⟨Or.inr ((min_le_left _ _).trans_lt hlx), Or.inl hab⟩, fun hab => ⟨h'.2 ⟨hab, le_min hlx.le (by linarith)⟩, id, chooser_id, by simp only [id]; linarith⟩⟩

section InContract

variable {W : World} {C : Contract W} [DecidableEq W.Being] {G₁ G₂ : Finset W.Being} {l l' : C.Law}

structure TwoGroups (C : Contract W) (G₁ G₂ : Finset W.Being) (l l' : C.Law) (a g b d : ℝ) : Prop where
  disj : Disjoint G₁ G₂
  gain : ∀ s, ∀ x ∈ G₁, C.welfare l s x = a + g
  from₁ : ∀ s, ∀ x ∈ G₁, C.welfare l' s x = a
  loss : ∀ s, ∀ x ∈ G₂, C.welfare l s x = b
  from₂ : ∀ s, ∀ x ∈ G₂, C.welfare l' s x = b + d
  out : ∀ s x, x ∉ G₁ ∪ G₂ → C.welfare l s x = C.welfare l' s x

theorem TwoGroups.table (h : TwoGroups C G₁ G₂ l l' a g b d) (φ : ℝ → ℝ) :
    ∑ q ∈ C.states ×ˢ (G₁ ∪ G₂), C.prob q.1 * C.chance q.2 * φ (C.welfare l q.1 q.2) = (∑ s ∈ C.states, C.prob s) * ((∑ x ∈ G₁, C.chance x) * φ (a + g) + (∑ x ∈ G₂, C.chance x) * φ b) ∧
    ∑ q ∈ C.states ×ˢ (G₁ ∪ G₂), C.prob q.1 * C.chance q.2 * φ (C.welfare l' q.1 q.2) = (∑ s ∈ C.states, C.prob s) * ((∑ x ∈ G₁, C.chance x) * φ a + (∑ x ∈ G₂, C.chance x) * φ (b + d)) := by
  constructor <;>
  · rw [sum_product, sum_mul]
    refine sum_congr rfl fun s _ => ?_
    rw [sum_union h.disj, mul_add, sum_mul, sum_mul, mul_sum, mul_sum]
    congr 1 <;> refine sum_congr rfl fun x hx => ?_
    · first | rw [h.gain s x hx, mul_assoc] | rw [h.from₁ s x hx, mul_assoc]
    · first | rw [h.loss s x hx, mul_assoc] | rw [h.from₂ s x hx, mul_assoc]

theorem prefers_iff [Nonempty C.State] (h : TwoGroups C G₁ G₂ l l' a g b d) (hne : G₂.Nonempty) (hg : 0 ≤ g) (hd : 0 < d) :
    C.Prefers l l' ↔ a ≤ b ∧ (∑ x ∈ G₂, C.chance x) * d ≤ (∑ x ∈ G₁, C.chance x) * min g (b + d - a) := by
  have hS : 0 < ∑ s ∈ C.states, C.prob s := Contract.mass_pos (C := C)
  rw [show C.Prefers l l' ↔ _ from prefersP_iff (OneHarm.onLots_of_group (C := C) h.out), ← trade_weak_iff (sum_nonneg fun x _ => (C.chance_pos x).le) (sum_pos (fun x _ => C.chance_pos x) hne) hg hd]
  refine forall₂_congr fun φ _ => ?_
  rw [(h.table φ).1, (h.table φ).2]
  exact mul_le_mul_iff_right₀ hS

end InContract

private theorem refuse {f h : (ℝ → ℝ) → ℝ} (e : ∃ φ, Chooser φ ∧ f φ < h φ) : ¬ ∀ φ, Chooser φ → h φ ≤ f φ := fun c =>
  let ⟨φ, h1, h2⟩ := e
  absurd (c φ h1) (not_le.2 h2)

theorem served_and_excluded : (¬ ∀ φ, Chooser φ → φ 1 + φ 8 ≤ φ 3 + φ 5) ∧ ¬ ∀ φ, Chooser φ → φ 3 + φ 5 ≤ φ 1 + φ 8 := by
  have h := both_left_iff (a := 1) (g := 2) (b := 5) (d := 3) one_pos one_pos two_pos three_pos
  norm_num at h
  exact ⟨refuse h.1, refuse h.2⟩

example : (∀ φ, Chooser φ → φ 0 + φ 10 ≤ φ 1 + φ 9) ∧ (¬ ∀ φ, Chooser φ → φ 0 + φ 10 ≤ φ 1 + φ 8) ∧ ¬ ∀ φ, Chooser φ → φ 1 + φ 8 ≤ φ 0 + φ 10 := by
  have h1 := equal_sides (a := 0) (g := 1) (b := 9) (d := 1) (by norm_num) (by norm_num)
  have h2 := both_left_iff (a := 0) (g := 1) (b := 8) (d := 2) one_pos one_pos one_pos two_pos
  norm_num at h1 h2
  exact ⟨h1, refuse h2.1, refuse h2.2⟩

theorem light_promisor : (∀ φ, Chooser φ → 1 * φ 5 + 1 / 2 * φ (15 / 2) ≤ 1 * φ 6 + 1 / 2 * φ 6) ∧ ∃ φ, Chooser φ ∧ 1 * φ 5 + 1 / 2 * φ (15 / 2) < 1 * φ 6 + 1 / 2 * φ 6 := by
  have h := trade_sup_iff (m := 1) (a := 5) (g := 1) (n := 1 / 2) (b := 6) (d := 3 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

theorem ten_and_one : (¬ ∀ φ, Chooser φ → 10 * φ (183 / 2) + 1 * φ 90 ≤ 10 * φ (181 / 2) + 1 * φ 100) ∧ ¬ ∀ φ, Chooser φ → 10 * φ (181 / 2) + 1 * φ 100 ≤ 10 * φ (183 / 2) + 1 * φ 90 := by
  have h := both_left_iff (m := 1) (n := 10) (a := 90) (g := 10) (b := 181 / 2) (d := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  obtain ⟨⟨φ, h1, h2⟩, φ', h3, h4⟩ := h
  exact ⟨refuse ⟨φ, h1, by linarith⟩, refuse ⟨φ', h3, by linarith⟩⟩

theorem imposed_or_compensated : (¬ ∀ φ, Chooser φ → 1 * φ 7 + 3 * φ 9 ≤ 1 * φ 10 + 3 * φ 8) ∧ ¬ ∀ φ, Chooser φ → 1 * φ 10 + 3 * φ 8 ≤ 1 * φ 7 + 3 * φ 9 := by
  have h := both_left_iff (m := 1) (n := 3) (a := 7) (g := 3) (b := 8) (d := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  obtain ⟨⟨φ, h1, h2⟩, φ', h3, h4⟩ := h
  exact ⟨refuse ⟨φ, h1, by linarith⟩, refuse ⟨φ', h3, by linarith⟩⟩

theorem one_for_two : (¬ ∀ φ, Chooser φ → 2 * φ 6 + 1 * φ 10 ≤ 2 * φ 10 + 1 * φ 5) ∧ ¬ ∀ φ, Chooser φ → 2 * φ 10 + 1 * φ 5 ≤ 2 * φ 6 + 1 * φ 10 := by
  have h := both_left_iff (m := 2) (n := 1) (a := 6) (g := 4) (b := 5) (d := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  obtain ⟨⟨φ, h1, h2⟩, φ', h3, h4⟩ := h
  exact ⟨refuse ⟨φ, h1, by linarith⟩, refuse ⟨φ', h3, by linarith⟩⟩

theorem discretion_or_criteria : (¬ ∀ φ, Chooser φ → φ 1 + φ 10 ≤ φ 2 + φ 7) ∧ ¬ ∀ φ, Chooser φ → φ 2 + φ 7 ≤ φ 1 + φ 10 := by
  have h := both_left_iff (a := 1) (g := 1) (b := 7) (d := 3) one_pos one_pos one_pos three_pos
  norm_num at h
  exact ⟨refuse h.1, refuse h.2⟩

theorem shield_better : ∀ φ, Chooser φ → φ 1 + φ 11 ≤ φ 3 + φ 9 := by
  have h := equal_sides (a := 1) (g := 2) (b := 9) (d := 2) (by norm_num) (by norm_num)
  norm_num at h
  exact h

example : (∀ φ, Chooser φ → φ 2 + (1 : ℕ) * φ (3 - 2 * 1 / (1 : ℕ)) ≤ φ (2 - 1) + (1 : ℕ) * φ 3) ∧ ¬ ∀ φ, Chooser φ → φ 2 + (2 : ℕ) * φ (3 - 2 * 1 / (2 : ℕ)) ≤ φ (2 - 1) + (2 : ℕ) * φ 3 := by
  constructor
  · exact (shared_payment_iff one_pos one_le_two one_pos).2 (by norm_num)
  · rw [shared_payment_iff two_pos one_le_two one_pos]; norm_num

example : ∀ φ, Chooser φ → φ (-4) + φ 0 ≤ φ 0 + φ (-1) := by
  have h := equal_sides (a := -4) (g := 4) (b := -1) (d := 1) (by norm_num) (by norm_num)
  norm_num at h
  exact h

end Lex.OneGainsOneLoses
