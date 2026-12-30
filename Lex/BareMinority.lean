import Lex.BareExposure
import Lex.BareChances
import Lex.Policing

namespace Lex.BareMinority

open Finset Contract Filter Classical

variable {W : World} {C : Contract W}

theorem badCount_le (S : Finset W.Being) (s : C.State) : badCount C S s ≤ S.card := by
  unfold badCount
  calc _ ≤ ∑ _b ∈ S, (1 : ℝ) := Finset.sum_le_sum fun b _ => by split_ifs <;> norm_num
    _ = S.card := by simp

theorem honestTotal_nonpos {o : W.Being} {S : Finset W.Being} {h c : ℝ} (hh : 0 ≤ h) (hhc : h ≤ c) {hon : C.State → ℝ}
    (e : ∀ s, ¬ C.bad s o → hon s = h * badCount C S s - c * S.card) : honestTotal C o hon ≤ 0 := by
  refine Finset.sum_nonpos fun s hs => ?_
  rw [e s (Finset.mem_filter.1 hs).2]
  have h1 := mul_le_mul_of_nonneg_left (badCount_le (C := C) S s) hh
  have h2 := mul_le_mul_of_nonneg_right hhc (Nat.cast_nonneg (α := ℝ) S.card)
  exact mul_nonpos_of_nonneg_of_nonpos (C.prob_pos s).le (by linarith)

theorem search_everyone_rejected {lS lR : C.Law} {o : W.Being} {G : Finset W.Being} {A : ℝ} {hon : C.State → ℝ}
    (hE : Contract.Exception C lS lR o G A hon) {lo hi : ℝ} (hB : Contract.Banded C lS lR lo hi) (hlh : lo < hi)
    (hA : 0 < A) {S : Finset W.Being} {h c : ℝ} (hh : 0 ≤ h) (hhc : h ≤ c)
    (e : ∀ s, ¬ C.bad s o → hon s = h * badCount C S s - c * S.card) (hR : lR ∈ C.feasible) :
    C.Superior lR lS ∧ ¬ C.Justified lS := by
  have hs : C.Superior lR lS := hE.rule_superior hB hlh
    ((honestTotal_nonpos hh hhc e).trans_lt (mul_pos (Contract.pBad_pos hE.official) hA))
  exact ⟨hs, fun hj => hj.2 lR hR hs⟩

theorem search_total (S : Finset W.Being) (h c : ℝ) :
    ∑ s ∈ C.states, C.prob s * (h * badCount C S s - c * S.card) =
      h * ∑ b ∈ S, C.pBad b - c * S.card * Contract.mass C := by
  have e := sum_badCount (C := C) S
  rw [← e, Finset.mul_sum]
  unfold Contract.mass
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun s _ => by ring

theorem panel_lt_iff {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) : Majority.panelErr ρ < ρ ↔ ρ < 1 / 2 := by
  rw [Majority.panelErr_eq]
  have e : ρ - (3 * ρ ^ 2 - 2 * ρ ^ 3) = ρ * (1 - ρ) * (1 - 2 * ρ) := by ring
  have hp : 0 < ρ * (1 - ρ) := mul_pos h0 (sub_pos.2 h1)
  constructor
  · intro h
    have h2 : 0 < ρ * (1 - ρ) * (1 - 2 * ρ) := by linarith
    have := (mul_pos_iff_of_pos_left hp).1 h2
    linarith
  · intro h
    have := mul_pos hp (show (0 : ℝ) < 1 - 2 * ρ by linarith)
    linarith

theorem jury_grows_iff {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (m : ℕ) :
    Majority.jury p m < Majority.jury p (m + 1) ↔ 1 / 2 < p := by
  have h := Majority.jury_succ_sub p m
  have hk : 0 < ((2 * m + 1).choose m : ℝ) * p ^ (m + 1) * (1 - p) ^ (m + 1) :=
    mul_pos (mul_pos (by exact_mod_cast Nat.choose_pos (by omega)) (pow_pos h0 _)) (pow_pos (sub_pos.2 h1) _)
  constructor
  · intro hlt
    have h2 : 0 < ((2 * m + 1).choose m : ℝ) * p ^ (m + 1) * (1 - p) ^ (m + 1) * (p - (1 - p)) := by linarith
    have := (mul_pos_iff_of_pos_left hk).1 h2
    linarith
  · intro hp
    have := mul_pos hk (show (0 : ℝ) < p - (1 - p) by linarith)
    linarith

theorem jury_strictMono_iff {p : ℝ} (h0 : 0 < p) (h1 : p < 1) : StrictMono (Majority.jury p) ↔ 1 / 2 < p :=
  ⟨fun h => (jury_grows_iff h0 h1 0).1 (h (Nat.lt_succ_self 0)), fun h => Majority.jury_strictMono h h1⟩

theorem right_half_of_justified {l l' : C.Law} {X X' : C.State → W.Being → Prop} {g w : ℝ} (hl : BareExposure.Two l X g w)
    (hl' : BareExposure.Two l' X' g w) (hS : Nonempty C.State) (hwg : w < g) (hj : C.Justified l) (hf : l' ∈ C.feasible)
    (hlot : ∀ᶠ T in atTop, BareExposure.mean C X' T = 1 / 2) : ∃ᶠ T in atTop, BareExposure.mean C X T ≤ 1 / 2 := by
  intro hn
  refine hj.2 l' hf (BareExposure.superior_of_fewer_errors hl' hl hS hwg ?_)
  filter_upwards [hlot, hn] with T h1 h2
  rw [h1]
  exact not_le.1 h2

theorem jury_mono_of_half {p : ℝ} (h : 1 / 2 ≤ p) (h1 : p ≤ 1) : Monotone (Majority.jury p) := Majority.jury_mono h h1

noncomputable def chanceOfDeed (C : Contract W) (P : C.State → W.Being → Prop) (b : W.Being) : ℝ :=
  ∑ s ∈ C.states.filter (P · b), C.prob s

theorem deed_sum_le (P : C.State → W.Being → Prop) (S : Finset W.Being) (k : ℕ)
    (hk : ∀ s, (S.filter (P s ·)).card ≤ k) : ∑ b ∈ S, chanceOfDeed C P b ≤ k * Contract.mass C := by
  unfold chanceOfDeed
  have e : ∑ b ∈ S, ∑ s ∈ C.states.filter (P · b), C.prob s =
      ∑ s ∈ C.states, C.prob s * (S.filter (P s ·)).card := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [e]
  unfold Contract.mass
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun s _ => by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk s) (C.prob_pos s).le

theorem few_likely (P : C.State → W.Being → Prop) (S : Finset W.Being) (k : ℕ) (hS : Nonempty C.State)
    (hk : ∀ s, (S.filter (P s ·)).card ≤ k) :
    (S.filter fun b => Contract.mass C ≤ 2 * chanceOfDeed C P b).card ≤ 2 * k := by
  have hm : 0 < Contract.mass C := by
    obtain ⟨s⟩ := hS
    exact Finset.sum_pos (fun s _ => C.prob_pos s) ⟨s, C.mem_states s⟩
  have h0 : ∀ b, 0 ≤ chanceOfDeed C P b := fun b => Finset.sum_nonneg fun s _ => (C.prob_pos s).le
  have h1 : ((S.filter fun b => Contract.mass C ≤ 2 * chanceOfDeed C P b).card : ℝ) * Contract.mass C ≤
      2 * ∑ b ∈ S, chanceOfDeed C P b := by
    rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.mul_sum]
    refine (Finset.sum_le_sum fun b hb => (Finset.mem_filter.1 hb).2).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun b _ _ =>
      mul_nonneg zero_le_two (h0 b)
  have h2 := deed_sum_le P S k hk
  have h3 : ((S.filter fun b => Contract.mass C ≤ 2 * chanceOfDeed C P b).card : ℝ) ≤ 2 * k := by
    refine le_of_mul_le_mul_right ?_ hm
    linarith
  exact_mod_cast h3

theorem deed_prior (P : C.State → W.Being → Prop) (S : Finset W.Being) (k : ℕ) (hne : S.Nonempty)
    (hk : ∀ s, (S.filter (P s ·)).card ≤ k) :
    (∑ b ∈ S, chanceOfDeed C P b) / S.card ≤ k / S.card * Contract.mass C := by
  have hc : (0 : ℝ) < S.card := by exact_mod_cast hne.card_pos
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (deed_sum_le P S k hk) hc.le

theorem ban_not_superior {lS lR : C.Law} {o : W.Being} {G : Finset W.Being} {A : ℝ} {hon : C.State → ℝ}
    (hE : Contract.Exception C lS lR o G A hon) {h : ℝ} (hh : ∀ s, ¬ C.bad s o → h ≤ hon s)
    (hlt : C.pBad o * A < (Contract.mass C - C.pBad o) * h) : ¬ C.Superior lR lS := by
  have h1 : (Contract.mass C - C.pBad o) * h ≤ honestTotal C o hon := by
    have hsplit := Finset.sum_filter_add_sum_filter_not C.states (fun s => C.bad s o) C.prob
    have e : Contract.mass C - C.pBad o = ∑ s ∈ C.states with ¬ C.bad s o, C.prob s := by
      unfold Contract.mass Contract.pBad
      linarith
    rw [e, Finset.sum_mul]
    exact Finset.sum_le_sum fun s hs =>
      mul_le_mul_of_nonneg_left (hh s (Finset.mem_filter.1 hs).2) (C.prob_pos s).le
  exact not_superior_of_lt chooser_id (hE.netGain_eq.mono fun T hT => by
    have := Contract.value_id_sub (C := C) lS lR T
    linarith)

section Model

open SmallTable
open Checks.TwoOffices (world)

theorem weight_tab : ∑ s ∈ (mk BareChances.Models.tab).states, (mk BareChances.Models.tab).prob s = 3 := by
  show ∑ _s : Fin 3, (1 : ℝ) = 3
  norm_num

theorem not_badMinority : ¬ BadMinority (mk BareChances.Models.tab) := by
  intro h
  have := h.lt_half (1 : Fin 5) trivial
  rw [BareChances.Models.pBad1, weight_tab] at this
  norm_num at this

theorem panel_worse : (mk BareChances.Models.tab).pBad (1 : Fin 5) / ∑ s ∈ (mk BareChances.Models.tab).states, (mk BareChances.Models.tab).prob s <
    Majority.panelErr ((mk BareChances.Models.tab).pBad (1 : Fin 5) / ∑ s ∈ (mk BareChances.Models.tab).states, (mk BareChances.Models.tab).prob s) := by
  rw [BareChances.Models.pBad1, weight_tab, Majority.panelErr_eq]
  norm_num

example : Majority.panelErr (1 / 5) < 1 / 5 := (panel_lt_iff (by norm_num) (by norm_num)).2 (by norm_num)

def deed (s : Fin 3) (b : Fin 5) : Prop := b = if s = 1 then 1 else 2

example : ((Finset.univ : Finset (Fin 5)).filter fun b => Contract.mass (mk BareChances.Models.tab) ≤
    2 * chanceOfDeed (mk BareChances.Models.tab) deed b).card ≤ 2 * 1 := by
  refine few_likely (C := mk BareChances.Models.tab) deed _ 1 ⟨(0 : Fin 3)⟩ fun s => ?_
  rw [Finset.card_le_one]
  intro a ha b hb
  exact ((Finset.mem_filter.1 ha).2 : a = _).trans ((Finset.mem_filter.1 hb).2 : b = _).symm

end Model

end Lex.BareMinority
