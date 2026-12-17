import Lex.Repair

namespace Lex.RepairGame

open Finset Lex.Repair

def MWin (m p f : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Prop
  | 0, _, _, _, _ => True
  | t + 1, a, b, e, u => ∃ (g : Fin m → ℕ) (jq : Fin m), ∑ j, g j = u ∧
      ∀ j, (0 < g j ∨ j = jq) → ∃ y xi xo, y ≤ b ∧ xi ≤ g j ∧ xo + g j ≤ u ∧
        b - y + (g j - xi) ≤ f ∧ a + e + y + xi + xo ≤ p ∧
        ((0 < xi ∨ (j = jq ∧ 0 < e + xi + xo)) → MWin m p f t (a + y + 1) (b - y) (e + xi + xo - 1) (u - xi - xo)) ∧
        (xi < g j → MWin m p f t (a + y) (b - y + 1) (e + xi + xo) (u - xi - xo - 1)) ∧
        (j = jq → MWin m p f t (a + y) (b - y) (e + xi + xo) (u - xi - xo))

def qd (n m d : ℕ) : ℕ := cdiv (n - d) m

def nxt (n m f d : ℕ) : ℕ := min n (d + 1 + (qd n m d - max 1 f))

def rok (n m p f : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | t + 1, d => decide (d + qd n m d ≤ p + f) && rok n m p f t (nxt n m f d)

theorem qd_eq {n m d : ℕ} : qd n m d = qOf n m 0 d := by simp [qd, qOf]

theorem dq_le {n m : ℕ} (hm : 0 < m) {d1 d2 : ℕ} (h : d1 ≤ d2) : d1 + qd n m d1 ≤ d2 + qd n m d2 := by
  rw [qd_eq, qd_eq]; exact dq_mono hm h

theorem nxt_le {n m f : ℕ} (hm : 0 < m) {d1 d2 : ℕ} (h : d1 ≤ d2) : nxt n m f d1 ≤ nxt n m f d2 := by
  unfold nxt; rw [qd_eq, qd_eq]
  exact min_le_min_left _ (next_mono (n := n) (f := f) hm h)

theorem lower {m p f : ℕ} (hm : 0 < m) : ∀ t a b e u n d, n = a + b + e + u → d ≤ a + b + e →
    MWin m p f t a b e u → rok n m p f t d = true := by
  intro t
  induction t with
  | zero => intro a b e u n d _ _ _; rfl
  | succ t ih =>
    intro a b e u n d hn hd hw
    obtain ⟨g, jq, hg, hdep⟩ := hw
    simp only [rok, Bool.and_eq_true, decide_eq_true_eq]
    have hD : n - (a + b + e) = u := by omega
    have hqD : qd n m (a + b + e) = cdiv u m := by rw [qd, hD]
    have hM1 : 1 ≤ max 1 f := le_max_left _ _
    have hMf : f ≤ max 1 f := le_max_right _ _

    suffices key : a + b + e + cdiv u m ≤ p + f ∧ ∃ a' b' e' u', n = a' + b' + e' + u' ∧
        nxt n m f (a + b + e) ≤ a' + b' + e' ∧ MWin m p f t a' b' e' u' by
      obtain ⟨h1, a', b', e', u', hn', hle, hw'⟩ := key
      refine ⟨(dq_le hm hd).trans (by rw [hqD]; exact h1), ?_⟩
      exact ih a' b' e' u' n _ hn' ((nxt_le hm hd).trans hle) hw'
    have hnxt : nxt n m f (a + b + e) ≤ a + b + e + 1 + (cdiv u m - max 1 f) := by
      unfold nxt; rw [hqD]; exact min_le_right _ _
    have hnxtn : nxt n m f (a + b + e) ≤ n := by unfold nxt; exact min_le_left _ _
    generalize max 1 f = M at hM1 hMf hnxt
    rcases Nat.eq_zero_or_pos u with hu | hu
    ·
      subst hu
      obtain ⟨y, xi, xo, hy, hxi, hxo, hfm, hpm, _, _, hq⟩ := hdep jq (Or.inr rfl)
      have hc : cdiv 0 m = 0 := Nat.le_zero.mp (cdiv_le_self hm)
      refine ⟨by omega, a + y, b - y, e + xi + xo, 0 - xi - xo, by omega, by omega, hq rfl⟩
    · obtain ⟨j, hj⟩ := widest_reply hm g (le_of_eq hg.symm)
      have hcu := le_mul_cdiv (u := u) hm
      have hq1 : 1 ≤ cdiv u m := by
        rcases Nat.eq_zero_or_pos (cdiv u m) with h0 | h0
        · rw [h0] at hcu; omega
        · exact h0
      obtain ⟨y, xi, xo, hy, hxi, hxo, hfm, hpm, hperm, hmob, _⟩ := hdep j (Or.inl (by omega))
      refine ⟨by omega, ?_⟩
      by_cases hx : xi < g j
      · refine ⟨a + y, b - y + 1, e + xi + xo, u - xi - xo - 1, by omega, ?_, hmob hx⟩
        omega
      · have hxe : xi = g j := by omega
        refine ⟨a + y + 1, b - y, e + xi + xo - 1, u - xi - xo, by omega, ?_, hperm (Or.inl (by omega))⟩
        omega

theorem step_all_mobile {m p f t a b u : ℕ} (g : Fin m → ℕ) (jq : Fin m) (hg : ∑ j, g j = u)
    (hgf : ∀ j, g j ≤ f) (hp : a + b ≤ p)
    (hmob : 0 < u → MWin m p f t (a + b) 1 0 (u - 1)) (hq : MWin m p f t (a + b) 0 0 u) :
    MWin m p f (t + 1) a b 0 u := by
  refine ⟨g, jq, hg, fun j _ => ⟨b, 0, 0, le_rfl, Nat.zero_le _, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [← hg]; simpa using Finset.single_le_sum (fun i _ => Nat.zero_le (g i)) (Finset.mem_univ j)
  · simpa using hgf j
  · simpa using hp
  · rintro (h | ⟨_, h⟩) <;> simp at h
  · intro h
    have hle : g j ≤ u := by rw [← hg]; exact Finset.single_le_sum (fun i _ => Nat.zero_le (g i)) (Finset.mem_univ j)
    simpa using hmob (by omega)
  · intro _; simpa using hq

theorem w1_27 : MWin 3 2 9 1 0 0 0 27 :=
  step_all_mobile ![9, 9, 9] 0 (by decide) (by decide) (by norm_num) (fun _ => by simp [MWin]) (by simp [MWin])
theorem w1_26 : MWin 3 2 9 1 1 0 0 26 :=
  step_all_mobile ![9, 9, 8] 0 (by decide) (by decide) (by norm_num) (fun _ => by simp [MWin]) (by simp [MWin])
theorem w1_26b : MWin 3 2 9 1 0 1 0 26 :=
  step_all_mobile ![9, 9, 8] 0 (by decide) (by decide) (by norm_num) (fun _ => by simp [MWin]) (by simp [MWin])
theorem w1_25 : MWin 3 2 9 1 1 1 0 25 :=
  step_all_mobile ![9, 8, 8] 0 (by decide) (by decide) (by norm_num) (fun _ => by simp [MWin]) (by simp [MWin])
theorem w2_27 : MWin 3 2 9 2 0 0 0 27 :=
  step_all_mobile ![9, 9, 9] 0 (by decide) (by decide) (by norm_num) (fun _ => w1_26b) w1_27
theorem w2_26 : MWin 3 2 9 2 0 1 0 26 :=
  step_all_mobile ![9, 9, 8] 0 (by decide) (by decide) (by norm_num) (fun _ => w1_25) w1_26

theorem win_2_9 : MWin 3 2 9 3 0 0 0 27 :=
  step_all_mobile ![9, 9, 9] 0 (by decide) (by decide) (by norm_num) (fun _ => w2_26) w2_27

theorem rok_small : ∀ p < 19, ∀ f < 11, rok 27 3 p f 3 0 = true →
    91 ≤ 5 * p + 9 * f ∧ (5 * p + 9 * f = 91 → p = 2 ∧ f = 9) := by
  decide

theorem rok_cost (p f : ℕ) (h : rok 27 3 p f 3 0 = true) :
    91 ≤ 5 * p + 9 * f ∧ (5 * p + 9 * f = 91 → p = 2 ∧ f = 9) := by
  rcases Nat.lt_or_ge p 19 with hp | hp
  · rcases Nat.lt_or_ge f 11 with hf | hf
    · exact rok_small p hp f hf h
    · omega
  · omega

theorem mixed_value : MWin 3 2 9 3 0 0 0 27 ∧ ∀ p f : ℕ, MWin 3 p f 3 0 0 0 27 →
    (91 / 5 : ℚ) ≤ p + 9 / 5 * f ∧ ((p : ℚ) + 9 / 5 * f = 91 / 5 → p = 2 ∧ f = 9) := by
  refine ⟨win_2_9, fun p f hw => ?_⟩
  have hr := lower (by norm_num) 3 0 0 0 27 27 0 rfl le_rfl hw
  obtain ⟨h1, h2⟩ := rok_cost p f hr
  have h1' : (91 : ℚ) ≤ 5 * p + 9 * f := by exact_mod_cast h1
  refine ⟨by linarith, fun h => h2 ?_⟩
  have : ((5 * p + 9 * f : ℕ) : ℚ) = 91 := by push_cast; linarith
  exact_mod_cast this

theorem lower_table : ∀ f < 12, ∀ p < 20, rok 27 3 p f 3 0 = true → pmin 27 3 3 f 0 ≤ p := by
  decide

end Lex.RepairGame
