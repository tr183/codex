import Lex.Courts
import Lex.TermAgeThreshold
import Lex.Evidence
import Lex.BurdensFunds

open Finset Filter

namespace Lex
namespace Clauses

section K5

open TermAgeThreshold

def K5_4 (a c : ℝ) (n : ℕ) : Prop :=
  1 ≤ n ∧ termAvg a c (n + 1) ≤ termAvg a c n ∧ ∀ m, 1 ≤ m → m < n → termAvg a c m < termAvg a c (m + 1)

def K5_4_derived (a c : ℝ) (n : ℕ) : Prop :=
  1 ≤ n ∧ (∀ m, 1 ≤ m → termAvg a c m ≤ termAvg a c n) ∧ ∀ m, 1 ≤ m → m < n → termAvg a c m < termAvg a c n

theorem K5_4_chain {a c : ℝ} {m n : ℕ} (hmn : m < n)
    (h : ∀ j, m ≤ j → j < n → termAvg a c j < termAvg a c (j + 1)) : termAvg a c m < termAvg a c n := by
  induction n, hmn using Nat.le_induction with
  | base => exact h m le_rfl (Nat.lt_succ_self m)
  | succ n hmn ih =>
    exact (ih fun j hj hjn => h j hj (by omega)).trans (h n (by omega) (Nat.lt_succ_self n))

theorem K5_4_iff {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (n : ℕ) : K5_4 a c n ↔ K5_4_derived a c n := by
  constructor
  · rintro ⟨hn, hstop, hgain⟩
    have hhi := (termAvg_succ_le_iff a c hn).1 hstop
    have hlo : a * (((n : ℝ) - 1) * (n : ℝ)) ≤ 2 * c := by
      rcases Nat.lt_or_ge 1 n with h1 | h1
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        have hm : 1 ≤ m := by omega
        have := hgain m hm (Nat.lt_succ_self m)
        have h' : ¬ termAvg a c (m + 1) ≤ termAvg a c m := not_le.2 this
        rw [termAvg_succ_le_iff a c hm] at h'
        push_cast
        nlinarith
      · have : n = 1 := by omega
        subst this
        norm_num
        linarith
    refine ⟨hn, term_best ha hn hlo hhi, fun m hm hmn => ?_⟩
    exact K5_4_chain hmn fun j hj hjn => hgain j (le_trans hm hj) hjn
  · rintro ⟨hn, hbest, hleast⟩
    refine ⟨hn, hbest (n + 1) (by omega), fun m hm hmn => ?_⟩
    by_contra hc'
    push Not at hc'
    have h2 := (termAvg_succ_le_iff a c hm).1 hc'
    have := termAvg_anti_from ha hm h2 (n - m)
    rw [Nat.add_sub_cancel' hmn.le] at this
    exact absurd (hleast m hm hmn) (not_lt.2 this)

end K5

section K47

variable {W : World} {C : Contract W} {E : Type} [DecidableEq E] [Fintype E]

open Evidence

def K47_1 (T : CivilTrial C E) (r : Finset E) : Prop :=
  ∀ e, 0 < T.pV e + T.pN e → (e ∈ r ↔ 1 / 2 < T.post e)

theorem K47_1_iff (T : CivilTrial C E) (hall : ∀ l ∈ C.feasible, ∃ r, l = T.law r) (hS : T.Symmetric)
    (r : Finset E) :
    K47_1 T r ↔ C.Justified (T.law r) ∧ ∀ e, 0 < T.pV e + T.pN e → T.pV e = T.pN e → e ∉ r := by
  rw [T.justified_iff_prep hall hS r]
  constructor
  · intro h
    refine ⟨fun e hne => ?_, fun e hp heq hr => ?_⟩
    · have hp : 0 < T.pV e + T.pN e := by
        rcases lt_or_gt_of_ne hne with h1 | h1
        · linarith [T.pV_nonneg e]
        · linarith [T.pN_nonneg e]
      rw [h e hp, T.mem_prep_iff_post hp]
    · have := (h e hp).1 hr
      rw [CivilTrial.post, heq] at this
      rw [heq] at hp
      rw [lt_div_iff₀ hp] at this
      linarith
  · rintro ⟨h1, h2⟩ e hp
    by_cases heq : T.pV e = T.pN e
    · have hpost : ¬ 1 / 2 < T.post e := by
        rw [CivilTrial.post, heq, lt_div_iff₀ (by rw [heq] at hp; exact hp)]
        linarith
      exact ⟨fun hr => absurd hr (h2 e hp heq), fun h => absurd h hpost⟩
    · rw [h1 e heq, T.mem_prep_iff_post hp]

def K47_2 (k x : ℝ) : Prop := x = k / (k + 1)

omit [Fintype E] in

theorem K47_2_iff (T : CivilTrial C E) (hχ : C.chance T.claimant = C.chance T.defendant) {k : ℝ}
    (hk : T.lossD = k * T.lossC) (hS : T.DefSevere) (x : ℝ) :
    K47_2 k x ↔ IsLeast {t | ∃ φ, Chooser φ ∧ 0 < T.cost₂ φ ∧ t = T.tOf φ} x := by
  have hid : T.tOf id = k / (k + 1) := T.tOf_id_ratio hχ hk
  have h2 : 0 < T.cost₂ id := by
    rw [CivilTrial.cost₂_id]; exact mul_pos (C.chance_pos _) T.lossC_pos
  have hleast : IsLeast {t | ∃ φ, Chooser φ ∧ 0 < T.cost₂ φ ∧ t = T.tOf φ} (k / (k + 1)) :=
    ⟨⟨id, chooser_id, h2, hid.symm⟩, fun t ⟨φ, hφ, hc, ht⟩ => ht ▸ hid ▸ T.defSevere_raises hS hφ hc⟩
  constructor
  · intro h; unfold K47_2 at h; rw [h]; exact hleast
  · intro h; exact h.unique hleast

end K47

section K48

variable {W : World} {C : Contract W}

open StandardsBurdens

def K48_1 (kC kD PV PN : ℝ) : Prop := (kD ≤ kC ∧ kD * PN ≤ kC * PV) ∨ PN = 0

theorem K48_1_iff (B : BurdenK C) :
    K48_1 B.kC B.kD B.PV B.PN ↔ C.Prefers B.onDefendant B.onClaimant :=
  (BurdensFunds.BK.prefers_onDefendant_iff B).symm

end K48

section K77

variable {W : World} {C : Contract W}

def K77_1 (fall stake cost : ℝ) : Prop := cost < fall * stake

def K77_1_fix (fall stake cost : ℝ) : Prop := cost ≤ fall * stake

theorem K77_1_fix_iff {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {e₀ e₁ : ℝ}
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = e₀ * case b ∧ Courts.mass C R.wrong' b = e₁ * case b)
    (he : e₁ ≤ e₀) (hpos : 0 < (e₀ - e₁) * R.stake case) :
    K77_1_fix (e₀ - e₁) (R.stake case) R.burden ↔ C.Superior l' l := by
  constructor
  · intro hle; exact R.superior_rates_le hp h he hc hle hpos
  · intro hs
    by_contra hn
    exact R.not_superior_rates h (lt_of_not_ge hn) hs

theorem K77_1_gap {l l' : C.Law} (R : Courts.Reform C l l') (hp : R.Progressive) {case : W.Being → ℝ}
    (hc : ∀ b ∈ R.parties, 0 ≤ case b) {e₀ e₁ : ℝ}
    (h : ∀ b ∈ R.parties, Courts.mass C R.wrong b = e₀ * case b ∧ Courts.mass C R.wrong' b = e₁ * case b)
    (he : e₁ ≤ e₀) (hpos : 0 < (e₀ - e₁) * R.stake case) :
    (K77_1 (e₀ - e₁) (R.stake case) R.burden ↔ C.Superior l' l) ↔ R.burden ≠ (e₀ - e₁) * R.stake case := by
  rw [← K77_1_fix_iff R hp hc h he hpos]
  unfold K77_1 K77_1_fix
  constructor
  · intro hiff heq
    have hlt := hiff.2 heq.le
    rw [heq] at hlt
    exact lt_irrefl _ hlt
  · intro hne
    exact ⟨le_of_lt, fun hle => lt_of_le_of_ne hle hne⟩

def K77_2 (q D e₀ ℓ : ℝ) : Prop := ¬ (e₀ * ℓ < q * D)

theorem K77_2_iff (e₀ e₁ L h q D ℓ : ℝ) :
    K77_2 q D e₀ ℓ ↔ Courts.preLoss e₁ L h q D ≤ Courts.postLoss e₀ e₁ L h ℓ := by
  unfold K77_2 Courts.preLoss Courts.postLoss
  constructor <;> intro hh
  · push Not at hh; linarith
  · push Not; linarith

theorem K77_2_strict {e₀ e₁ L h q D ℓ : ℝ} (hlt : q * D < e₀ * ℓ) :
    K77_2 q D e₀ ℓ ∧ Courts.preLoss e₁ L h q D < Courts.postLoss e₀ e₁ L h ℓ :=
  ⟨fun h' => absurd (h'.trans hlt) (lt_irrefl _), (Courts.pre_better_iff e₀ e₁ L h q D ℓ).2 hlt⟩

end K77

end Clauses
end Lex
