import Lex.Clauses.Criminal_4
import Lex.Clauses.Criminal
import Lex.JointCrimeCourts

open Finset Filter

namespace Lex
namespace Clauses
namespace Criminal

section R4

variable {W : World} {C : Contract W}

def R4_6p (P : CriminalGaps.FundN C) (F F' : ℝ) : Prop :=
  ∀ j ∈ P.payers, P.wP j - P.share j * (P.harm - F) ≤ P.wO - F'

def R4_6_fixed (P : CriminalGaps.FundN C) (F F' : ℝ) : Prop :=
  (∀ s, P.commits F' s = P.commits F s) ∧ ∀ s, P.convicted F' s = P.convicted F s

theorem R4_6p_iff (P : CriminalGaps.FundN C) {F F' : ℝ} (hF : F ∈ P.fines) (hF' : F' ∈ P.fines) (hFF : F < F')
    (hfix : R4_6_fixed P F F')
    (hguilty : ∀ s, P.convicted F s → P.commits F s) (hsome : ∃ s, P.convicted F s) {q : ℝ}
    (hq : ∀ j ∈ P.payers, P.wP j - P.share j * (P.harm - F) = q) (hne : P.payers.Nonempty) :
    R4_6p P F F' ↔ C.Prefers (P.law F') (P.law F) := by
  rw [P.raise_prefers_iff_equal hF hF' hFF (fun s => by rw [hfix.1 s]) (fun s => by rw [hfix.2 s]) hguilty hsome hq]
  constructor
  · intro h
    obtain ⟨j, hj⟩ := hne
    rw [← hq j hj]; exact h j hj
  · intro h j hj
    rw [hq j hj]; exact h

end R4

section R4_8

open JointCrimeCourts

def R4_8 (G K π π₀ c F : ℝ) : Prop := F = max 0 ((G - π * K) / (c * (π - π₀)))

theorem R4_8_iff {G π π₀ : ℝ} (hG : 0 ≤ G) (hπ1 : π ≤ 1) (hp : π₀ < π) (F : ℝ) :
    R4_8 G G π π₀ 1 F ↔ IsLeast {F' | DeterredConf G π π₀ F'} F := by
  have e : {F' | DeterredConf G π π₀ F'} = Set.Ici ((1 - π) * G / (π - π₀)) := by
    ext F'; simp [least_conf_iff hp]
  have hm : max 0 ((G - π * G) / (1 * (π - π₀))) = (1 - π) * G / (π - π₀) := by
    rw [one_mul, show G - π * G = (1 - π) * G by ring]
    exact max_eq_right (div_nonneg (mul_nonneg (by linarith) hG) (by linarith))
  rw [e, R4_8, hm]
  exact ⟨fun h => h ▸ isLeast_Ici, fun h => (isLeast_Ici.unique h).symm⟩

def R15_1 (G K π π₀ c F : ℝ) : Prop := F = (G - π * K) / ((π - π₀) * c)

theorem R15_1_iff {G π π₀ : ℝ} (hp : π₀ < π) (F : ℝ) :
    R15_1 G G π π₀ 1 F ↔ IsLeast {F' | DeterredConf G π π₀ F'} F := by
  have e : {F' | DeterredConf G π π₀ F'} = Set.Ici ((1 - π) * G / (π - π₀)) := by
    ext F'; simp [least_conf_iff hp]
  rw [e, R15_1, mul_one, show G - π * G = (1 - π) * G by ring]
  exact ⟨fun h => h ▸ isLeast_Ici, fun h => (isLeast_Ici.unique h).symm⟩

end R4_8

section R19

variable {W : World} {C : Contract W}

def R19_4 (honest abuse : ℝ) : Prop := honest ≤ abuse

theorem R19_4_iff {lS lR : C.Law} {o : W.Being} {G : Finset W.Being} {A : ℝ} {hon : C.State → ℝ}
    (hE : Contract.Exception C lS lR o G A hon) {lo hi : ℝ} (hB : Contract.Banded C lS lR lo hi) (hlh : lo < hi)
    (hd : CriminalGaps.DeepLoss C lS lR lo) (hA : 0 < A) :
    R19_4 (Contract.honestTotal C o hon) (Contract.pBad C o * A) ↔ C.Superior lR lS :=
  (CriminalGaps.rule_superior_iff hE hB hlh hd hA).symm

end R19

section R21

open BandsPeriods

variable {Θ : Type*}

def R21_2 (x k : ℕ → ℝ) (s H : ℝ) (T : ℕ) : Prop := s * H * x T ≤ k T ∧ ∀ t < T, k t < s * H * x t

theorem R21_2_iff {x k : ℕ → ℝ} {s H : ℝ} (hx : Antitone x) (hk : Monotone k) (hsH : 0 ≤ s * H) (T : ℕ) :
    R21_2 x k s H T ↔ (∀ N, V (fun t => s * H * x t - k t) N ≤ V (fun t => s * H * x t - k t) T) ∧
      ∀ N < T, V (fun t => s * H * x t - k t) N < V (fun t => s * H * x t - k t) T := by
  have hf : Antitone fun t => s * H * x t - k t := antitone_sub (hx.const_mul hsH) hk
  constructor
  · rintro ⟨h1, h2⟩
    have hc : Crossing (fun t => s * H * x t - k t) T :=
      ⟨fun t ht => (sub_pos.2 (h2 t ht)).le, fun t ht => (hf ht).trans (sub_nonpos.2 h1)⟩
    refine ⟨V_le_crossing hc, fun N hN => ?_⟩
    rw [V_add hN.le]
    have : 0 < ∑ t ∈ Ico N T, (s * H * x t - k t) :=
      sum_pos (fun t ht => sub_pos.2 (h2 t (mem_Ico.1 ht).2)) ⟨N, mem_Ico.2 ⟨le_rfl, hN⟩⟩
    linarith
  · rintro ⟨h1, h2⟩
    refine ⟨?_, fun t ht => ?_⟩
    · have := h1 (T + 1)
      rw [V, V, sum_range_succ] at this
      linarith
    · by_contra hle
      have h0 : s * H * x t - k t ≤ 0 := by linarith
      have h3 := h2 t ht
      rw [V_add ht.le] at h3
      have : ∑ u ∈ Ico t T, (s * H * x u - k u) ≤ 0 :=
        sum_nonpos fun u hu => (hf (mem_Ico.1 hu).1).trans h0
      linarith

theorem R21_2_exists (x k : ℕ → ℝ) (s H : ℝ) : (∃! T, R21_2 x k s H T) ↔ ∃ t, s * H * x t ≤ k t := by
  classical
  constructor
  · rintro ⟨T, h, -⟩; exact ⟨T, h.1⟩
  · intro h
    refine ⟨Nat.find h, ⟨Nat.find_spec h, fun t ht => not_le.1 (Nat.find_min h ht)⟩, fun T hT => ?_⟩
    exact le_antisymm (not_lt.1 fun hlt => absurd (Nat.find_spec h) (not_le.2 (hT.2 _ hlt))) (Nat.find_min' h hT.1)

theorem R21_2_example : R21_2 (fun t => 1 / ((t : ℝ) + 2)) (fun _ => 2) 1 10 3 := by
  refine ⟨by norm_num, fun t ht => ?_⟩
  interval_cases t <;> norm_num

example (N : ℕ) : V (fun t => 1 * 10 * (1 / ((t : ℝ) + 2)) - 2) N ≤ V (fun t => 1 * 10 * (1 / ((t : ℝ) + 2)) - 2) 3 :=
  ((R21_2_iff (x := fun t => 1 / ((t : ℝ) + 2)) (k := fun _ => 2)
    (fun a b h => one_div_le_one_div_of_le (by positivity) (by have : (a : ℝ) ≤ b := by exact_mod_cast h
                                                               linarith))
    monotone_const (by norm_num) 3).1 R21_2_example).1 N

def R21_2pm (d : ℕ) : Prop := d = 27

theorem R21_2pm_iff (f : Θ → ℕ → ℝ) (T : Θ → ℕ) (A : Set Θ) (hs : ∀ θ ∈ A, StrictCrossing (f θ) (T θ))
    (hdata : (∀ θ ∈ A, 27 ≤ T θ) ∧ ∃ θ ∈ A, T θ = 27) (d : ℕ) :
    R21_2pm d ↔ Clauses.R21_2_derived f A d := by
  rw [← Clauses.R21_2p_fix_iff f T A hs, R21_2pm, Clauses.R21_2p_fix]
  obtain ⟨hle, θ₀, hθ₀, hT₀⟩ := hdata
  constructor
  · rintro rfl; exact ⟨hle, θ₀, hθ₀, hT₀⟩
  · rintro ⟨h1, θ, hθ, hT⟩
    have := h1 θ₀ hθ₀
    have := hle θ hθ
    omega

end R21

end Criminal
end Clauses
end Lex
