import Lex.SecondGrounds
import Lex.Unverifiable

namespace Lex.BareDeathCounts

open OneOffKilling

theorem deeper_loss {D d : ℝ} (hD : 0 ≤ D) (hd : 0 ≤ d) {φ : ℝ → ℝ} (hφ : Chooser φ) :
    φ 0 - φ (-D) ≤ φ (-d) - φ (-(D + d)) := by
  rcases (add_nonneg hD hd).eq_or_lt with h | h
  · have h1 : D = 0 := by linarith
    have h2 : d = 0 := by linarith
    subst h1; subst h2; simp
  · have hne : D + d ≠ 0 := h.ne'
    have a1 := hφ.2.2 (Set.mem_univ (-(D + d))) (Set.mem_univ 0) (div_nonneg hd h.le) (div_nonneg hD h.le)
      (by rw [← add_div, add_comm d D, div_self hne])
    have a2 := hφ.2.2 (Set.mem_univ (-(D + d))) (Set.mem_univ 0) (div_nonneg hD h.le) (div_nonneg hd h.le)
      (by rw [← add_div, div_self hne])
    simp only [smul_eq_mul, mul_zero, add_zero] at a1 a2
    have e1 : d / (D + d) * -(D + d) = -d := by field_simp
    have e2 : D / (D + d) * -(D + d) = -D := by field_simp
    rw [e1] at a1; rw [e2] at a2
    have e3 : d / (D + d) = 1 - D / (D + d) := by field_simp; ring
    rw [e3] at a1 a2
    nlinarith

theorem lv_le {n P Q D d : ℝ} (hn : 0 ≤ n) (hP : 0 ≤ P) (hPQ : P ≤ Q) (hD : 0 ≤ D) (hd : 0 ≤ d) {φ : ℝ → ℝ}
    (hφ : Chooser φ) : lv n Q D d φ ≤ lv n P D 0 φ := by
  have h1 := deeper_loss hD hd hφ
  have h2 : φ (-D) ≤ φ 0 := hφ.1 (by linarith)
  have h3 : φ (-d) ≤ φ 0 := hφ.1 (by linarith)
  have h4 := mul_le_mul_of_nonneg_left h3 hn
  have h5 := mul_le_mul_of_nonneg_left h1 hP
  have h6 := mul_le_mul_of_nonneg_right hPQ (show 0 ≤ φ (-d) - φ (-(D + d)) by linarith)
  unfold lv
  rw [add_zero, neg_zero]
  nlinarith

theorem not_sup_of_dread {n P Q D d : ℝ} (hn : 0 < n) (hD : 0 < D) (hd : 0 < d) (hQ : 0 < Q) :
    ¬ LSup (lv n Q D d) (lv n P D 0) := by
  rcases le_or_gt d D with h | h
  · exact OneOffKilling.not_sup_of_dread hd hQ h
  · intro hs
    have := hs.1 _ (chooser_min (-D))
    simp only [lv, add_zero, neg_zero, min_self] at this
    rw [min_eq_left (show -(D + d) ≤ -D by linarith), min_eq_left (show -d ≤ -D by linarith),
      min_eq_right (show -D ≤ 0 by linarith)] at this
    nlinarith [mul_pos hQ hD, mul_lt_mul_of_pos_left h hn]

variable (W : Pop) (p : Perm)

theorem ban_of_no_net_lives (hy : p.yield ≤ 0) :
    ∀ φ, Chooser φ → lv W.n (W.Q p) W.D (W.d p) φ ≤ lv W.n (W.P p) W.D 0 φ := fun _ hφ =>
  lv_le W.n_pos.le (W.P_nonneg p) (by
    have := W.net_eq p; have := mul_le_mul_of_nonneg_left hy W.N_pos.le; have := W.a0
    rw [mul_zero] at *; linarith) W.D_pos.le (W.d_nonneg p) hφ

theorem ban_of_avoidance (hAV : W.N * p.yield ≤ W.a) :
    ∀ φ, Chooser φ → lv W.n (W.Q p) W.D (W.d p) φ ≤ lv W.n (W.P p) W.D 0 φ := fun _ hφ =>
  lv_le W.n_pos.le (W.P_nonneg p) (by have := W.net_eq p; linarith) W.D_pos.le (W.d_nonneg p) hφ

theorem ban_of_avoidance_certain (ht : p.t = 1) (hs : p.s = 1) (hb : p.b = 0) (hAV : W.N * (p.k - 1) ≤ W.a) :
    ∀ φ, Chooser φ → lv W.n (W.Q p) W.D (W.d p) φ ≤ lv W.n (W.P p) W.D 0 φ :=
  ban_of_avoidance W p (by
    have : p.yield = p.k - 1 := by unfold Perm.yield; rw [ht, hs, hb]; ring
    rw [this]; exact hAV)

theorem ban_of_doubt {D : ℝ} (hD : 0 < D) (hnv : p.t * p.s ≤ (1 + p.b) * D / (p.k * D)) :
    ∀ φ, Chooser φ → lv W.n (W.Q p) W.D (W.d p) φ ≤ lv W.n (W.P p) W.D 0 φ :=
  ban_of_no_net_lives W p (p.yield_nonpos_iff.2 (by
    rwa [mul_div_mul_right _ _ hD.ne'] at hnv))

theorem perm_superior_iff (hδ : 0 < W.δ) :
    LSup (lv W.n (W.Q p) W.D (W.d p)) (lv W.n (W.P p) W.D 0) ↔ (p.t * p.s = 1 ∧ p.b = 0) ∧ W.a < W.N * p.yield := by
  have hne := W.net_eq p
  constructor
  · intro h
    have hw : p.wrongful = 0 := by
      by_contra hc
      exact not_sup_of_dread W.n_pos W.D_pos
        ((W.d_pos_iff p hδ).2 (lt_of_le_of_ne p.wrongful_nonneg (Ne.symm hc))) (W.Q_pos p) h
    refine ⟨p.wrongful_zero_iff.1 hw, ?_⟩
    by_contra hc
    obtain ⟨-, φ, hφ, hlt⟩ := h
    exact absurd (lv_le W.n_pos.le (W.P_nonneg p) (by linarith) W.D_pos.le (W.d_nonneg p) hφ) (not_le.2 hlt)
  · rintro ⟨hc, ha⟩
    rw [W.d_zero_of p (p.wrongful_zero_iff.2 hc)]
    refine ⟨fun φ hφ => lv_le W.n_pos.le (W.Q_pos p).le (by linarith) W.D_pos.le le_rfl hφ, id, chooser_id, ?_⟩
    rw [lv_id, lv_id]
    nlinarith [W.D_pos]

theorem ban_region_iff (hδ : 0 < W.δ) (hw : 0 < p.wrongful) (hPn : W.P p ≤ W.n) :
    (∀ φ, Chooser φ → lv W.n (W.Q p) W.D (W.d p) φ ≤ lv W.n (W.P p) W.D 0 φ) ↔
      (W.N * p.yield - W.a) * W.D ≤ W.P p * W.d p := by
  have hd := (W.d_pos_iff p hδ).2 hw
  rcases lt_or_ge (W.d p) W.D with h | h
  · rw [ban_all_iff_noavoid hd h (W.P_nonneg p) (W.Q_pos p).le hPn, W.net_eq p]
  · refine ⟨fun _ => ?_, fun _ φ hφ => ?_⟩
    · rw [← W.net_eq p]
      nlinarith [mul_le_mul_of_nonneg_left h (W.P_nonneg p), mul_pos (W.Q_pos p) W.D_pos]
    · have h1 : φ (-(W.d p)) ≤ φ (-W.D) := hφ.1 (by linarith)
      have h2 : φ (-(W.D + W.d p)) ≤ φ (-W.D) := hφ.1 (by linarith)
      have h2' : φ (-(W.D + W.d p)) ≤ φ (-(W.d p)) := hφ.1 (by linarith [W.D_pos])
      have h3 : φ (-W.D) ≤ φ 0 := hφ.1 (by linarith [W.D_pos])
      have h4 := mul_le_mul_of_nonneg_left h2' (W.Q_pos p).le
      have h5 := mul_le_mul_of_nonneg_left h1 W.n_pos.le
      have h6 := mul_le_mul_of_nonneg_right hPn (show 0 ≤ φ 0 - φ (-W.D) by linarith)
      unfold lv
      rw [add_zero, neg_zero]
      nlinarith

theorem numbers : ∃ (W : Pop) (p : Perm), ¬ W.Fits p ∧ W.n < W.Q p ∧ W.D ≤ W.d p ∧
    ∀ φ, Chooser φ → lv W.n (W.Q p) W.D (W.d p) φ ≤ lv W.n (W.P p) W.D 0 φ := by
  let p : Perm := ⟨2, 1 / 2, 1 / 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  let W : Pop := ⟨2, 1, 0, 2, 1, by norm_num, by norm_num, le_rfl, by norm_num, by norm_num⟩
  have hQ : W.n < W.Q p := by show (2 : ℝ) < 1 * (1 / 2 * ((1 - 1 / 2) * 2 + 1) + (1 - 1 / 2) + 1) + 0; norm_num
  refine ⟨W, p, fun h => absurd h.1 (not_le.2 hQ), hQ, ?_, ban_of_no_net_lives W p ?_⟩
  · show (1 : ℝ) ≤ 2 * (1 * (1 - 1 / 2 * (1 / 2) + 1) / 2); norm_num
  · show (1 / 2 * (1 / 2) * 2 - 1 - 1 : ℝ) ≤ 0; norm_num

end Lex.BareDeathCounts

#print axioms Lex.BareDeathCounts.ban_of_no_net_lives
#print axioms Lex.BareDeathCounts.ban_of_avoidance
#print axioms Lex.BareDeathCounts.ban_of_doubt
#print axioms Lex.BareDeathCounts.perm_superior_iff
#print axioms Lex.BareDeathCounts.ban_region_iff
#print axioms Lex.BareDeathCounts.numbers
#print axioms Lex.BareDeathCounts.ban_of_avoidance_certain
