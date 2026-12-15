import Lex.Organs

open Finset

set_option linter.unusedSectionVars false

namespace Lex.QuorumBloc

def AbsentBlocks (n Q k : ℕ) : Prop := k ≤ n ∧ n < Q + k

theorem absentBlocks_iff {n Q k : ℕ} (hk : k ≤ n) (hQ : Q ≤ n) : AbsentBlocks n Q k ↔ n - Q + 1 ≤ k := by
  unfold AbsentBlocks; omega

theorem smallest_absent_bloc {n Q : ℕ} (hQ : 1 ≤ Q) (hQn : Q ≤ n) :
    AbsentBlocks n Q (n - Q + 1) ∧ ¬ AbsentBlocks n Q (n - Q) := by
  unfold AbsentBlocks; omega

theorem absentBlocks_mono {n Q Q' k : ℕ} (h : Q ≤ Q') (hb : AbsentBlocks n Q k) : AbsentBlocks n Q' k := by
  unfold AbsentBlocks at *; omega

def Minority (n k : ℕ) : Prop := 2 * k < n

def NoMinorityVeto (n Q : ℕ) : Prop := ∀ k, Minority n k → ¬ AbsentBlocks n Q k

theorem noMinorityVeto_iff {n Q : ℕ} (hn : 1 ≤ n) : NoMinorityVeto n Q ↔ Q ≤ n / 2 + 1 := by
  unfold NoMinorityVeto Minority AbsentBlocks
  constructor
  · intro h
    by_contra hc
    exact h ((n - 1) / 2) (by omega) ⟨by omega, by omega⟩
  · rintro hQ k hk ⟨-, h2⟩
    omega

def Meets (n Q : ℕ) : Prop :=
  ∀ A B : Finset ℕ, A ⊆ Finset.range n → B ⊆ Finset.range n → Q ≤ A.card → Q ≤ B.card → (A ∩ B).Nonempty

theorem meets_iff {n Q : ℕ} : Meets n Q ↔ n < 2 * Q := by
  constructor
  · intro h
    by_contra hc
    obtain ⟨A, B, hA, hB, hAc, hBc, hd⟩ := Organs.quorums_split (n := n) (Q := Q) (by omega)
    obtain ⟨x, hx⟩ := h A B hA hB hAc.ge hBc.ge
    exact Finset.disjoint_left.1 hd (Finset.mem_inter.1 hx).1 (Finset.mem_inter.1 hx).2
  · intro hQ A B hA hB hAQ hBQ
    exact Organs.quorums_meet hQ hA hB hAQ hBQ

theorem majority_default {n Q : ℕ} (hn : 1 ≤ n) : (Meets n Q ∧ NoMinorityVeto n Q) ↔ Q = n / 2 + 1 := by
  rw [meets_iff, noMinorityVeto_iff hn]
  omega

theorem half_blocks_even {m Q : ℕ} (hQ : Meets (2 * m) Q) : AbsentBlocks (2 * m) Q m := by
  rw [meets_iff] at hQ
  unfold AbsentBlocks; omega

theorem majority_blocs {n : ℕ} (hn : 1 ≤ n) :
    (∃ present, present ≤ n ∧ Organs.Passes (n / 2 + 1) present ((n / 2 + 1) / 2 + 1)) ∧
      AbsentBlocks n (n / 2 + 1) (n - (n / 2 + 1) + 1) := by
  refine ⟨(Organs.bloc_carries_iff (by omega) (by omega)).2 (by omega), ?_⟩
  unfold AbsentBlocks; omega

structure Sittings (Ω : Type*) where
  n : ℕ
  p : Ω → ℝ
  p_nonneg : ∀ s, 0 ≤ p s
  k : Ω → ℕ
  g : Ω → ℕ
  kg : ∀ s, k s + g s ≤ n
  bad : Ω → Prop
  H : Ω → ℝ
  B : Ω → ℝ
  H_nonneg : ∀ s, 0 ≤ H s
  B_nonneg : ∀ s, 0 ≤ B s

namespace Sittings

variable {Ω : Type*} [Fintype Ω] (M : Sittings Ω)

def Carries (Q : ℕ) (s : Ω) : Prop := M.g s < M.k s ∧ Q ≤ M.k s + M.g s

def Blocked (Q : ℕ) (s : Ω) : Prop := M.g s < Q ∨ M.g s ≤ M.k s

theorem carries_iff_exists (Q : ℕ) (s : Ω) :
    M.Carries Q s ↔ ∃ j ≤ M.k s, Organs.Passes Q (M.g s + j) j := by
  unfold Carries Organs.Passes
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨M.k s, le_rfl, by omega, by omega, by omega⟩
  · rintro ⟨j, hj, h1, h2, h3⟩; omega

theorem blocked_iff_exists (Q : ℕ) (s : Ω) :
    M.Blocked Q s ↔ ∃ j ≤ M.k s, ¬ Organs.Passes Q (M.g s + j) (M.g s) := by
  unfold Blocked Organs.Passes
  constructor
  · rintro (h | h)
    · exact ⟨0, Nat.zero_le _, by omega⟩
    · exact ⟨M.k s, le_rfl, by omega⟩
  · rintro ⟨j, hj, h⟩; omega

theorem carries_anti {Q Q' : ℕ} (h : Q ≤ Q') {s : Ω} (hc : M.Carries Q' s) : M.Carries Q s :=
  ⟨hc.1, le_trans h hc.2⟩

theorem blocked_mono {Q Q' : ℕ} (h : Q ≤ Q') {s : Ω} (hb : M.Blocked Q s) : M.Blocked Q' s :=
  hb.imp (fun h1 => lt_of_lt_of_le h1 h) id

open Classical in

noncomputable def out (Q : ℕ) (s : Ω) : ℝ :=
  if M.bad s then (if M.Carries Q s then - M.H s else 0) else (if M.Blocked Q s then - M.B s else 0)

noncomputable def worth (φ : ℝ → ℝ) (Q : ℕ) : ℝ := ∑ s, M.p s * φ (M.out Q s)

def Superior (Q Q' : ℕ) : Prop :=
  (∀ φ, Chooser φ → M.worth φ Q' ≤ M.worth φ Q) ∧ ∃ φ, Chooser φ ∧ M.worth φ Q' < M.worth φ Q

def Floor (a₀ : ℝ) : Prop := ∀ s, 0 < M.p s → a₀ * ((M.n : ℝ) - M.k s) ≤ M.g s

theorem carries_iff_of_floor {a₀ : ℝ} (ha0 : 0 < a₀) (ha1 : a₀ ≤ 1) {s : Ω}
    (hAF : a₀ * ((M.n : ℝ) - M.k s) ≤ M.g s) {Q Q' : ℕ} (hQ : Q ≤ Q')
    (hband : (1 + a₀) * (Q' : ℝ) ≤ 2 * a₀ * M.n) : M.Carries Q' s ↔ M.Carries Q s := by
  refine ⟨M.carries_anti hQ, fun ⟨h1, _⟩ => ⟨h1, ?_⟩⟩
  have hkg : (M.g s : ℝ) ≤ M.k s := by exact_mod_cast h1.le
  have key : 2 * a₀ * (M.n : ℝ) ≤ (1 + a₀) * ((M.k s : ℝ) + M.g s) := by
    nlinarith [mul_nonneg (sub_nonneg.2 ha1) (sub_nonneg.2 hkg)]
  have : (Q' : ℝ) ≤ (M.k s : ℝ) + M.g s := by
    by_contra hc
    push Not at hc
    nlinarith
  exact_mod_cast this

theorem out_le_of_floor {a₀ : ℝ} (ha0 : 0 < a₀) (ha1 : a₀ ≤ 1) {s : Ω}
    (hAF : a₀ * ((M.n : ℝ) - M.k s) ≤ M.g s) {Q Q' : ℕ} (hQ : Q ≤ Q')
    (hband : (1 + a₀) * (Q' : ℝ) ≤ 2 * a₀ * M.n) : M.out Q' s ≤ M.out Q s := by
  have hc := M.carries_iff_of_floor ha0 ha1 hAF hQ hband
  have hb := M.H_nonneg s
  have hB := M.B_nonneg s
  unfold out
  by_cases hbad : M.bad s
  · rw [if_pos hbad, if_pos hbad]
    by_cases h' : M.Carries Q' s
    · rw [if_pos h', if_pos (hc.1 h')]
    · rw [if_neg h', if_neg (fun h => h' (hc.2 h))]
  · rw [if_neg hbad, if_neg hbad]
    by_cases h' : M.Blocked Q s
    · rw [if_pos h', if_pos (M.blocked_mono hQ h')]
    · rw [if_neg h']
      split_ifs <;> linarith

theorem worth_le_of_floor {a₀ : ℝ} (ha0 : 0 < a₀) (ha1 : a₀ ≤ 1) (hAF : M.Floor a₀) {Q Q' : ℕ} (hQ : Q ≤ Q')
    (hband : (1 + a₀) * (Q' : ℝ) ≤ 2 * a₀ * M.n) {φ : ℝ → ℝ} (hφ : Monotone φ) :
    M.worth φ Q' ≤ M.worth φ Q := by
  unfold worth
  refine Finset.sum_le_sum fun s _ => ?_
  rcases (M.p_nonneg s).lt_or_eq with hp | hp
  · exact mul_le_mul_of_nonneg_left (hφ (M.out_le_of_floor ha0 ha1 (hAF s hp) hQ hband)) hp.le
  · rw [← hp]; simp

theorem not_superior_higher {a₀ : ℝ} (ha0 : 0 < a₀) (ha1 : a₀ ≤ 1) (hAF : M.Floor a₀) {Q Q' : ℕ} (hQ : Q ≤ Q')
    (hband : (1 + a₀) * (Q' : ℝ) ≤ 2 * a₀ * M.n) : ¬ M.Superior Q' Q := by
  rintro ⟨-, φ, hφ, hlt⟩
  exact absurd (M.worth_le_of_floor ha0 ha1 hAF hQ hband hφ.1) (not_le.2 hlt)

theorem superior_lower {a₀ : ℝ} (ha0 : 0 < a₀) (ha1 : a₀ ≤ 1) (hAF : M.Floor a₀) {Q Q' : ℕ} (hQ : Q ≤ Q')
    (hband : (1 + a₀) * (Q' : ℝ) ≤ 2 * a₀ * M.n)
    (hw : ∃ s, 0 < M.p s ∧ ¬ M.bad s ∧ 0 < M.B s ∧ Q ≤ M.g s ∧ M.g s < Q' ∧ M.k s < M.g s) :
    M.Superior Q Q' := by
  refine ⟨fun φ hφ => M.worth_le_of_floor ha0 ha1 hAF hQ hband hφ.1, id, chooser_id, ?_⟩
  obtain ⟨s₀, hp, hbad, hB, h1, h2, h3⟩ := hw
  unfold worth
  refine Finset.sum_lt_sum (fun s _ => ?_) ⟨s₀, Finset.mem_univ _, ?_⟩
  · rcases (M.p_nonneg s).lt_or_eq with hps | hps
    · exact mul_le_mul_of_nonneg_left (M.out_le_of_floor ha0 ha1 (hAF s hps) hQ hband) hps.le
    · rw [← hps]; simp
  · have hb' : M.Blocked Q' s₀ := Or.inl h2
    have hb : ¬ M.Blocked Q s₀ := by unfold Blocked; omega
    rw [out, out, if_neg hbad, if_neg hbad, if_pos hb', if_neg hb]
    simp only [id]
    nlinarith

theorem majority_quorum_verdict {a₀ : ℝ} (ha0 : 0 < a₀) (ha1 : a₀ ≤ 1) (hAF : M.Floor a₀) :
    Meets M.n (M.n / 2 + 1) ∧ (∀ Q, Meets M.n Q → M.n / 2 + 1 ≤ Q) ∧
    (∀ Q : ℕ, Meets M.n Q → (1 + a₀) * (Q : ℝ) ≤ 2 * a₀ * M.n → ¬ M.Superior Q (M.n / 2 + 1)) ∧
    (∀ Q : ℕ, (1 + a₀) * (Q : ℝ) ≤ 2 * a₀ * M.n →
      (∃ s, 0 < M.p s ∧ ¬ M.bad s ∧ 0 < M.B s ∧ M.n / 2 + 1 ≤ M.g s ∧ M.g s < Q ∧ M.k s < M.g s) →
      M.Superior (M.n / 2 + 1) Q) := by
  refine ⟨meets_iff.2 (by omega), fun Q hQ => by rw [meets_iff] at hQ; omega, fun Q hQ hb => ?_,
    fun Q hb hw => ?_⟩
  · rw [meets_iff] at hQ
    exact M.not_superior_higher ha0 ha1 hAF (by omega) hb
  · obtain ⟨s, -, -, -, h1, h2, -⟩ := id hw
    exact M.superior_lower ha0 ha1 hAF (by omega) hb hw

end Sittings

theorem band_four_fifths {n Q : ℕ} (h : 9 * Q ≤ 8 * n) : (1 + (4 / 5 : ℝ)) * (Q : ℝ) ≤ 2 * (4 / 5) * n := by
  have : (9 : ℝ) * Q ≤ 8 * n := by exact_mod_cast h
  nlinarith

theorem above_band_carry :
    (4 / 5 : ℝ) * ((10 : ℝ) - 5) ≤ 4 ∧ (4 < 5 ∧ 6 ≤ 5 + 4) ∧ ¬ (4 < 5 ∧ 10 ≤ 5 + 4) ∧
      ¬ ((1 + (4 / 5 : ℝ)) * 10 ≤ 2 * (4 / 5) * 10) := by
  norm_num

end Lex.QuorumBloc
