import Lex.Adjudication
import Lex.ThreeActors
import Lex.General.Shared

open Finset

namespace Lex.CorrelatedBenches

open Courts (drop)
open Adjudication (corrRight)

noncomputable def corrErr (ρ q : ℝ) (m : ℕ) : ℝ := 1 - corrRight ρ q m

theorem corrRight_diff (ρ q : ℝ) (m n : ℕ) :
    corrRight ρ q n - corrRight ρ q m = (1 - ρ) * (Majority.jury q n - Majority.jury q m) := by
  unfold corrRight
  ring

theorem drop_corrErr (ρ q : ℝ) (m : ℕ) :
    drop (corrErr ρ q) m = (1 - ρ) * (Majority.jury q (m + 1) - Majority.jury q m) := by
  unfold drop corrErr corrRight
  ring

theorem drop_corrErr_indep (ρ q : ℝ) (m : ℕ) : drop (corrErr ρ q) m = (1 - ρ) * drop (corrErr 0 q) m := by
  rw [drop_corrErr, drop_corrErr]
  ring

theorem drop_corrErr_eq (ρ q : ℝ) (m : ℕ) :
    drop (corrErr ρ q) m =
      (1 - ρ) * (((2 * m + 1).choose m : ℝ) * q ^ (m + 1) * (1 - q) ^ (m + 1) * (2 * q - 1)) := by
  rw [drop_corrErr, Majority.jury_succ_sub]
  ring

theorem corrErr_one (q : ℝ) (m : ℕ) : corrErr 1 q m = 1 - q := by
  simp [corrErr, corrRight]

theorem corrErr_strictAnti {ρ q : ℝ} (hq : 1 / 2 < q) (hq1 : q < 1) (hρ : ρ < 1) : StrictAnti (corrErr ρ q) :=
  strictAnti_nat_of_succ_lt fun m => by
    have h := Courts.jury_inc_pos (Courts.juryLaw_jury q) hq hq1 m
    have h2 := drop_corrErr ρ q m
    unfold drop at h2
    have : 0 < (1 - ρ) * (Majority.jury q (m + 1) - Majority.jury q m) := mul_pos (by linarith) h
    linarith

theorem corrErr_drop_antitone {ρ q : ℝ} (hq : 1 / 2 < q) (hq1 : q < 1) (hρ : ρ ≤ 1) :
    Antitone (drop (corrErr ρ q)) :=
  antitone_nat_of_succ_le fun m => by
    rw [drop_corrErr, drop_corrErr]
    exact mul_le_mul_of_nonneg_left (Courts.jury_inc_lt (Courts.juryLaw_jury q) hq hq1 m).le (by linarith)

theorem drop_corrErr_nonneg {ρ q : ℝ} (hq : 1 / 2 < q) (hq1 : q < 1) (hρ : ρ ≤ 1) (m : ℕ) :
    0 ≤ drop (corrErr ρ q) m := by
  rw [drop_corrErr]
  exact mul_nonneg (by linarith) (Courts.jury_inc_pos (Courts.juryLaw_jury q) hq hq1 m).le

noncomputable def floorPairs (V B ρ q : ℝ) : ℕ := sInf {k | V * drop (corrErr ρ q) k < B}

theorem exists_not_worth {q B : ℝ} (hq : 1 / 2 < q) (hq1 : q < 1) (hB : 0 < B) (V ρ : ℝ) :
    ∃ k, V * drop (corrErr ρ q) k < B := by
  obtain ⟨k, -, hk⟩ := Courts.exists_bench_not_worth (Courts.juryLaw_jury q) hq hq1 (V := V * (1 - ρ)) hB
  refine ⟨k, ?_⟩
  rw [Courts.drop_benchErr (R := Majority.jury q)] at hk
  rw [drop_corrErr]
  convert hk using 1
  ring

theorem floorPairs_spec {V B ρ q : ℝ} (hq : 1 / 2 < q) (hq1 : q < 1) (hB : 0 < B) :
    (∀ j < floorPairs V B ρ q, B ≤ V * drop (corrErr ρ q) j) ∧
      V * drop (corrErr ρ q) (floorPairs V B ρ q) < B := by
  have hne : ({k | V * drop (corrErr ρ q) k < B} : Set ℕ).Nonempty := exists_not_worth hq hq1 hB V ρ
  exact ⟨fun j hj => not_lt.1 (Nat.notMem_of_lt_sInf hj), Nat.sInf_mem hne⟩

theorem floorPairs_eq {V B ρ q : ℝ} {k : ℕ} (hk1 : ∀ j < k, B ≤ V * drop (corrErr ρ q) j)
    (hk2 : V * drop (corrErr ρ q) k < B) : floorPairs V B ρ q = k := by
  have hne : ({k | V * drop (corrErr ρ q) k < B} : Set ℕ).Nonempty := ⟨k, hk2⟩
  refine le_antisymm (Nat.sInf_le hk2) (not_lt.1 fun hlt => ?_)
  have h1 := hk1 _ hlt
  have h2 : V * drop (corrErr ρ q) (floorPairs V B ρ q) < B := Nat.sInf_mem hne
  linarith

theorem floorPairs_anti {V B q : ℝ} (hq : 1 / 2 < q) (hq1 : q < 1) (hV : 0 ≤ V) (hB : 0 < B) {ρ ρ' : ℝ}
    (hρρ' : ρ ≤ ρ') : floorPairs V B ρ' q ≤ floorPairs V B ρ q := by
  have h := (floorPairs_spec (V := V) (ρ := ρ) hq hq1 hB).2
  refine Nat.sInf_le ?_
  show V * drop (corrErr ρ' q) _ < B
  rw [drop_corrErr] at h ⊢
  have hinc := (Courts.jury_inc_pos (Courts.juryLaw_jury q) hq hq1 (floorPairs V B ρ q)).le
  have : V * ((1 - ρ') * (Majority.jury q (floorPairs V B ρ q + 1) - Majority.jury q (floorPairs V B ρ q))) ≤
      V * ((1 - ρ) * (Majority.jury q (floorPairs V B ρ q + 1) - Majority.jury q (floorPairs V B ρ q))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hinc) hV
  linarith

theorem floorPairs_one {V B q : ℝ} (hB : 0 < B) : floorPairs V B 1 q = 0 := by
  refine Nat.eq_zero_of_le_zero (Nat.sInf_le ?_)
  show V * drop (corrErr 1 q) 0 < B
  rw [drop_corrErr]
  simpa using hB

theorem floorPairs_zero_eq {V B q : ℝ} {k : ℕ}
    (hk1 : ∀ j < k, B ≤ V * (Majority.jury q (j + 1) - Majority.jury q j))
    (hk2 : V * (Majority.jury q (k + 1) - Majority.jury q k) < B) : floorPairs V B 0 q = k :=
  floorPairs_eq (fun j hj => by rw [drop_corrErr, sub_zero, one_mul]; exact hk1 j hj)
    (by rw [drop_corrErr, sub_zero, one_mul]; exact hk2)

theorem one_le_floorPairs_iff {V B ρ q : ℝ} (hq : 1 / 2 < q) (hq1 : q < 1) (hB : 0 < B) :
    1 ≤ floorPairs V B ρ q ↔ B ≤ V * ((1 - ρ) * (q * (1 - q) * (2 * q - 1))) := by
  have h0 : drop (corrErr ρ q) 0 = (1 - ρ) * (q * (1 - q) * (2 * q - 1)) := by
    rw [drop_corrErr_eq]
    simp
  constructor
  · intro h
    have := (floorPairs_spec (V := V) (ρ := ρ) hq hq1 hB).1 0 h
    rwa [h0] at this
  · intro h
    by_contra hlt
    have hz : floorPairs V B ρ q = 0 := by omega
    have := (floorPairs_spec (V := V) (ρ := ρ) hq hq1 hB).2
    rw [hz, h0] at this
    linarith

variable {W : World} {C : Contract W}

theorem bench_size_corr (Lad : Courts.Ladder C) {ρ q : ℝ} (hq : 1 / 2 < q) (hq1 : q < 1) (hρ : ρ < 1)
    (hE : Lad.E = corrErr ρ q) (hp : Lad.Progressive) (hV : 0 < Lad.stake) (hB : 0 < Lad.perRung) {n : ℕ}
    (hn : n ≤ Lad.K) :
    C.Justified (Lad.lay n) ↔ min (floorPairs Lad.stake Lad.perRung ρ q) Lad.K ≤ n := by
  obtain ⟨h1, h2⟩ := floorPairs_spec (V := Lad.stake) (ρ := ρ) hq hq1 hB
  rw [← hE] at h1 h2
  have hS : StrictAnti Lad.E := by rw [hE]; exact corrErr_strictAnti hq hq1 hρ
  have hA : Antitone (drop Lad.E) := by rw [hE]; exact corrErr_drop_antitone hq hq1 hρ.le
  exact Courts.Ladder.justified_iff hp hS hA hV h1 h2 hn

theorem util_best_corr {V B ρ q : ℝ} (hq : 1 / 2 < q) (hq1 : q < 1) (hρ : ρ ≤ 1) (hV : 0 ≤ V) (hB : 0 < B)
    (n : ℕ) :
    V * corrErr ρ q (floorPairs V B ρ q) + B * (floorPairs V B ρ q) ≤ V * corrErr ρ q n + B * n := by
  obtain ⟨h1, h2⟩ := floorPairs_spec (V := V) (ρ := ρ) hq hq1 hB
  exact Courts.util_best hV (corrErr_drop_antitone hq hq1 hρ) h1 h2 n

theorem not_superior_corr (Lad : Courts.Ladder C) {ρ q : ℝ} (hE : Lad.E = corrErr ρ q) {m n : ℕ} (hmn : m ≤ n)
    (hn : n ≤ Lad.K)
    (hlt : Lad.stake * ((1 - ρ) * (Majority.jury q n - Majority.jury q m)) < ((n : ℝ) - m) * Lad.perRung) :
    ¬ C.Superior (Lad.lay n) (Lad.lay m) := by
  refine (Lad.reform m n hmn hn).not_superior ?_
  rw [Courts.Ladder.reform_gain, Courts.Ladder.reform_burden, hE]
  have : corrErr ρ q m - corrErr ρ q n = (1 - ρ) * (Majority.jury q n - Majority.jury q m) := by
    unfold corrErr
    rw [← corrRight_diff]
    ring
  rw [this]
  linarith

open Classical in

theorem expect_ite_phi {l : C.Law} {b : W.Being} {w L : ℝ} {E : C.State → W.Being → Prop} (φ : ℝ → ℝ)
    (h : ∀ s, C.welfare l s b = w - if E s b then L else 0) :
    C.expect φ l b = (∑ s ∈ C.states, C.prob s) * φ w - (φ w - φ (w - L)) * Courts.mass C E b :=
  General.Shared.expect_ite_phi φ h

theorem fewer_superior_of_eq (Lad : Courts.Ladder C) (hB : 0 < Lad.perRung) {m n : ℕ} (hmn : m < n)
    (hn : n ≤ Lad.K) (hE : Lad.E n = Lad.E m) : C.Superior (Lad.lay m) (Lad.lay n) := by
  have hm : m ≤ Lad.K := hmn.le.trans hn
  have hle : ∀ φ : ℝ → ℝ, Chooser φ → ∀ b, C.expect φ (Lad.lay n) b ≤ C.expect φ (Lad.lay m) b := by
    intro φ hφ b
    by_cases hb : b ∈ Lad.parties
    · rw [expect_ite_phi φ (Lad.party n hn · b hb), expect_ite_phi φ (Lad.party m hm · b hb),
        Lad.wrong_mass n hn b hb, Lad.wrong_mass m hm b hb, hE]
    · by_cases hj : b ∈ Lad.payers
      · unfold Contract.expect
        refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hφ.1 ?_) (C.prob_pos s).le
        rw [Lad.payer n hn s b hj, Lad.payer m hm s b hj]
        have : (m : ℝ) * Lad.tax s b ≤ n * Lad.tax s b :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.2 hmn.le) (Lad.tax_nonneg s b)
        linarith
      · unfold Contract.expect
        refine le_of_eq (Finset.sum_congr rfl fun s _ => ?_)
        rw [Lad.other n hn s b hb hj, Lad.other m hm s b hb hj]
  refine ⟨Filter.Eventually.of_forall fun T φ hφ => ?_, id, chooser_id, ?_⟩
  · rw [Contract.value_eq, Contract.value_eq]
    exact Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hle φ hφ b) (C.chance_pos b).le
  · refine (Lad.reform m n hmn.le hn).eventually_value_id_sub.mono fun T hT => ?_
    rw [Courts.Ladder.reform_gain, Courts.Ladder.reform_burden, hE, sub_self, zero_mul] at hT
    have hd : (0 : ℝ) < (n : ℝ) - m := sub_pos.2 (Nat.cast_lt.2 hmn)
    have := mul_pos hd hB
    linarith

theorem one_judge_superior (Lad : Courts.Ladder C) {q : ℝ} (hE : Lad.E = corrErr 1 q) (hB : 0 < Lad.perRung)
    {n : ℕ} (hn0 : 0 < n) (hn : n ≤ Lad.K) : C.Superior (Lad.lay 0) (Lad.lay n) :=
  fewer_superior_of_eq Lad hB hn0 hn (by rw [hE, corrErr_one, corrErr_one])

theorem no_bench_beats_one (Lad : Courts.Ladder C) {q : ℝ} (hE : Lad.E = corrErr 1 q) (hB : 0 < Lad.perRung)
    {n : ℕ} (hn : n ≤ Lad.K) : ¬ C.Superior (Lad.lay n) (Lad.lay 0) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · exact Contract.superior_irrefl _
  · refine not_superior_corr Lad hE (Nat.zero_le n) hn ?_
    have hd : (0 : ℝ) < (n : ℝ) - (0 : ℕ) := by simp [hn0]
    have := mul_pos hd hB
    simp only [sub_self, zero_mul, mul_zero]
    linarith

theorem bench_size_copies (Lad : Courts.Ladder C) {q : ℝ} (hE : Lad.E = corrErr 1 q) (hB : 0 < Lad.perRung)
    {n : ℕ} (hn : n ≤ Lad.K) : C.Justified (Lad.lay n) ↔ n = 0 := by
  constructor
  · intro hj
    by_contra h0
    exact hj.2 _ (Lad.feasible_lay 0 (Nat.zero_le _))
      (one_judge_superior Lad hE hB (Nat.pos_of_ne_zero h0) hn)
  · rintro rfl
    refine ⟨Lad.feasible_lay 0 (Nat.zero_le _), fun l' hl' => ?_⟩
    obtain ⟨m, hm, rfl⟩ := Lad.only_lay l' hl'
    exact no_bench_beats_one Lad hE hB hm

section Model

open ThreeActors.Courts3 (court σB σB_nonneg disj01 eq_two court_badMinority)

noncomputable def luckC (ρ : ℝ) : Fin 3 → ℝ := ![1 / 4 - (1 - ρ) * (3 / 32), (1 - ρ) * (3 / 32), 3 / 4]

theorem luckC_pos {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ < 1) (z : Fin 3) : 0 < luckC ρ z := by
  obtain ⟨h0, h1⟩ := hρ
  fin_cases z <;> simp [luckC] <;> nlinarith

noncomputable abbrev CC (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ < 1) (τ : ℝ) (hτ : 0 ≤ τ) : Contract (Worlds.humans 3) :=
  court 2 (luckC ρ) (luckC_pos hρ) ℕ {m | m ≤ 1} (σB τ) (σB_nonneg hτ)

theorem model_badMinority {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ < 1) {τ : ℝ} (hτ : 0 ≤ τ) : BadMinority (CC ρ hρ τ hτ) :=
  court_badMinority _ _ _ _ _ _ _

theorem mass_corr {ρ : ℝ} {hρ : 0 ≤ ρ ∧ ρ < 1} {τ : ℝ} {hτ : 0 ≤ τ} {m : ℕ} (hm : m ≤ 1) (b : Fin 3) :
    Courts.mass (CC ρ hρ τ hτ) (fun s _ => (s.2 : ℕ) + m < 2) b = corrErr ρ (3 / 4) m := by
  interval_cases m <;>
    simp [Courts.mass, Fintype.sum_prod_type, Fin.sum_univ_three, luckC, corrErr, corrRight,
      Majority.jury_zero, Majority.jury_one] <;> ring

noncomputable def LC (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ < 1) (τ : ℝ) (hτ : 0 ≤ τ) : Courts.Ladder (CC ρ hρ τ hτ) where
  lay m := m
  K := 1
  feasible_lay _ hm := hm
  only_lay l hl := ⟨l, hl, rfl⟩
  parties := {0}
  payers := {1}
  disjoint := disj01
  t := -1
  w _ := -1
  L _ := 1
  w_le _ _ := le_rfl
  L_nonneg _ _ := zero_le_one
  case _ := 1
  case_nonneg _ _ := zero_le_one
  E := corrErr ρ (3 / 4)
  wrong m s _ := (s.2 : ℕ) + m < 2
  wrong_mass m hm b _ := (mass_corr hm b).trans (mul_one _).symm
  party m _ s b hb := by
    rw [Finset.mem_singleton.1 hb]
    show -σB τ m s 0 = _
    simp only [σB]
    split_ifs <;> norm_num at *
  tax _ _ := τ
  tax_nonneg _ _ := hτ
  payer m _ s j hj := by
    rw [Finset.mem_singleton.1 hj]
    show -σB τ m s 1 = -σB τ 0 s 1 - m * τ
    simp [σB]
  other m _ s b hb hj := by
    rw [eq_two hb hj]
    show -σB τ m s 2 = -σB τ 0 s 2
    simp [σB]

theorem LC_progressive {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ < 1) : (LC ρ hρ (1 / 50) (by norm_num)).Progressive := by
  intro s j hj
  rw [Finset.mem_singleton.1 hj]
  show (-1 : ℝ) ≤ -σB (1 / 50) 1 s 1
  simp only [σB]
  norm_num

theorem LC_stake {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ < 1) : (LC ρ hρ (1 / 50) (by norm_num)).stake = 1 := by
  simp [Courts.Ladder.stake, LC]

theorem LC_perRung {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ < 1) : (LC ρ hρ (1 / 50) (by norm_num)).perRung = 1 / 50 := by
  unfold Courts.Ladder.perRung
  rw [show (LC ρ hρ (1 / 50) (by norm_num)).payers = {1} from rfl, Finset.sum_singleton]
  show 1 * ∑ s : Fin 3 × Fin 3, luckC ρ s.2 / 3 * (1 / 50) = 1 / 50
  simp [Fintype.sum_prod_type, Fin.sum_univ_three, luckC]
  ring

theorem model_corr_bench {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ < 1) (n : ℕ) (hn : n ≤ 1) :
    (CC ρ hρ (1 / 50) (by norm_num)).Justified n ↔ min (floorPairs 1 (1 / 50) ρ (3 / 4)) 1 ≤ n := by
  have h := bench_size_corr (LC ρ hρ (1 / 50) (by norm_num)) (ρ := ρ) (q := 3 / 4) (by norm_num) (by norm_num)
    hρ.2 rfl (LC_progressive hρ) (by rw [LC_stake]; norm_num) (by rw [LC_perRung]; norm_num) (n := n) hn
  rw [LC_stake, LC_perRung] at h
  exact h

theorem model_three_iff (ρ : ℝ) : 1 ≤ floorPairs 1 (1 / 50) ρ (3 / 4) ↔ ρ ≤ 59 / 75 := by
  rw [one_le_floorPairs_iff (by norm_num) (by norm_num) (by norm_num)]
  constructor <;> intro h <;> linarith

theorem model_rho_zero (n : ℕ) (hn : n ≤ 1) :
    (CC 0 ⟨le_rfl, one_pos⟩ (1 / 50) (by norm_num)).Justified n ↔ 1 ≤ n := by
  rw [model_corr_bench _ n hn]
  have h1 : 1 ≤ floorPairs 1 (1 / 50) 0 (3 / 4) := (model_three_iff 0).2 (by norm_num)
  rw [min_eq_right h1]

theorem model_rho_nine_tenths :
    ¬ (CC (9 / 10) ⟨by norm_num, by norm_num⟩ (1 / 50) (by norm_num)).Superior 1 0 ∧
    (∀ᶠ T in Filter.atTop, (CC (9 / 10) ⟨by norm_num, by norm_num⟩ (1 / 50) (by norm_num)).value T id 1 <
      (CC (9 / 10) ⟨by norm_num, by norm_num⟩ (1 / 50) (by norm_num)).value T id 0) ∧
    ∀ n ≤ 1, (CC (9 / 10) ⟨by norm_num, by norm_num⟩ (1 / 50) (by norm_num)).Justified n := by
  have hρ : (0 : ℝ) ≤ 9 / 10 ∧ (9 : ℝ) / 10 < 1 := ⟨by norm_num, by norm_num⟩
  have hgain : (LC (9 / 10) hρ (1 / 50) (by norm_num)).stake *
      ((1 - 9 / 10) * (Majority.jury (3 / 4) 1 - Majority.jury (3 / 4) 0)) <
      ((1 : ℕ) - (0 : ℕ) : ℝ) * (LC (9 / 10) hρ (1 / 50) (by norm_num)).perRung := by
    rw [LC_stake, LC_perRung, Majority.jury_one, Majority.jury_zero]
    norm_num
  refine ⟨not_superior_corr (LC (9 / 10) hρ (1 / 50) (by norm_num)) rfl (Nat.zero_le 1) le_rfl hgain, ?_,
    fun n hn => ?_⟩
  · have hg := Courts.Ladder.reform_gain (Lad := LC (9 / 10) hρ (1 / 50) (by norm_num)) (Nat.zero_le 1) le_rfl
    have hb := Courts.Ladder.reform_burden (Lad := LC (9 / 10) hρ (1 / 50) (by norm_num)) (Nat.zero_le 1) le_rfl
    have h0 : corrErr (9 / 10) (3 / 4) 0 - corrErr (9 / 10) (3 / 4) 1 = 3 / 320 := by
      simp only [corrErr, corrRight, Majority.jury_one, Majority.jury_zero]
      norm_num
    have h0' : (LC (9 / 10) hρ (1 / 50) (by norm_num)).E 0 - (LC (9 / 10) hρ (1 / 50) (by norm_num)).E 1 =
        3 / 320 := h0
    rw [LC_stake, h0'] at hg
    rw [LC_perRung] at hb
    refine ((LC (9 / 10) hρ (1 / 50) (by norm_num)).reform 0 1 (Nat.zero_le 1) le_rfl).eventually_value_id_sub.mono
      fun T hT => ?_
    rw [hg, hb] at hT
    norm_num at hT
    show (CC (9 / 10) hρ (1 / 50) (by norm_num)).value T id ((LC (9 / 10) hρ (1 / 50) (by norm_num)).lay 1) <
      (CC (9 / 10) hρ (1 / 50) (by norm_num)).value T id ((LC (9 / 10) hρ (1 / 50) (by norm_num)).lay 0)
    linarith
  · rw [model_corr_bench hρ n hn]
    have h1 : floorPairs 1 (1 / 50) (9 / 10) (3 / 4) = 0 := by
      have := (model_three_iff (9 / 10)).not.2 (by norm_num)
      omega
    rw [h1]
    exact Nat.zero_le _

theorem floor_indep_model : floorPairs 1 (1 / 50) 0 (3 / 4) = 4 := by
  refine floorPairs_eq (fun j hj => ?_) ?_
  · interval_cases j <;> rw [drop_corrErr_eq] <;> norm_num [Nat.choose]
  · rw [drop_corrErr_eq]
    norm_num [Nat.choose]

theorem floor_corr_model : floorPairs 1 (1 / 50) (9 / 10) (3 / 4) = 0 := by
  have := (model_three_iff (9 / 10)).not.2 (by norm_num)
  omega

end Model

end Lex.CorrelatedBenches
