import Lex.Basic

namespace Lex.Synthesis

open Finset

structure Entry where
  s : Bool
  l : Bool
  r : Bool
  g : ℤ
deriving DecidableEq, Repr

def Entry.sub (a b : Entry) : Bool := (!a.s || b.s) && (!a.l || b.l) && (!a.r || b.r)

def Entry.meets (h : ℤ) (a : Entry) : Bool := decide (h ≤ a.g)

def le4 (h : ℤ) (a b : Entry) : Bool := a.sub b && (!a.meets h || b.meets h)

def Dominates (h : ℤ) (b a : Entry) : Bool := le4 h a b && !le4 h b a

def Permitted (h : ℤ) (J : List Entry) (a : Entry) : Bool := J.all fun b => !Dominates h b a

def Compliant (h : ℤ) (J : List Entry) : Prop := ∀ a ∈ J, Permitted h J a = true → h ≤ a.g

def Witnessed (h : ℤ) (J : List Entry) : Prop := ∀ a ∈ J, a.g < h → ∃ b ∈ J, a.sub b = true ∧ h ≤ b.g

instance (h : ℤ) (J : List Entry) : Decidable (Compliant h J) := by unfold Compliant; infer_instance

def rank (h : ℤ) (a : Entry) : ℕ := a.s.toNat + a.l.toNat + a.r.toNat + (a.meets h).toNat

theorem le4_refl (h : ℤ) (a : Entry) : le4 h a a = true := by
  obtain ⟨as, al, ar, ag⟩ := a
  simp only [le4, Entry.sub, Entry.meets]
  generalize decide (h ≤ ag) = x
  revert as al ar x; decide

theorem le4_trans {h : ℤ} {a b c : Entry} (hab : le4 h a b = true) (hbc : le4 h b c = true) : le4 h a c = true := by
  obtain ⟨as, al, ar, ag⟩ := a
  obtain ⟨bs, bl, br, bg⟩ := b
  obtain ⟨cs, cl, cr, cg⟩ := c
  simp only [le4, Entry.sub, Entry.meets] at *
  generalize decide (h ≤ ag) = x at *
  generalize decide (h ≤ bg) = y at *
  generalize decide (h ≤ cg) = z at *
  revert hab hbc as al ar bs bl br cs cl cr x y z; decide

theorem le4_of_dominates {h : ℤ} {a b : Entry} (hd : Dominates h b a = true) : le4 h a b = true := by
  simp only [Dominates, Bool.and_eq_true] at hd; exact hd.1

theorem sub_of_le4 {h : ℤ} {a b : Entry} (hab : le4 h a b = true) : a.sub b = true := by
  simp only [le4, Bool.and_eq_true] at hab; exact hab.1

theorem rank_lt {h : ℤ} {a b : Entry} (hd : Dominates h b a = true) : rank h a < rank h b := by
  obtain ⟨as, al, ar, ag⟩ := a
  obtain ⟨bs, bl, br, bg⟩ := b
  simp only [Dominates, le4, Entry.sub, Entry.meets, rank] at *
  generalize decide (h ≤ ag) = x at *
  generalize decide (h ≤ bg) = y at *
  revert hd as al ar bs bl br x y; decide

theorem dominates_of_witness {h : ℤ} {a b : Entry} (hsub : a.sub b = true) (ha : a.g < h) (hb : h ≤ b.g) :
    Dominates h b a = true := by
  have hma : a.meets h = false := by simp [Entry.meets]; exact ha
  have hmb : b.meets h = true := by simp [Entry.meets]; exact hb
  simp [Dominates, le4, hsub, hma, hmb]

theorem compliant_iff_witnessed (h : ℤ) (J : List Entry) : Compliant h J ↔ Witnessed h J := by
  classical
  constructor
  · intro hc a ha hlt
    let T := (J.filter fun b => le4 h a b).toFinset
    have hne : T.Nonempty := ⟨a, by simp [T, ha, le4_refl]⟩
    obtain ⟨b, hbT, hmax⟩ := T.exists_max_image (rank h) hne
    have hb : b ∈ J ∧ le4 h a b = true := by simpa [T] using hbT
    have hperm : Permitted h J b = true := by
      unfold Permitted
      rw [List.all_eq_true]
      intro c hcJ
      by_contra hdom
      simp only [Bool.not_eq_true, Bool.not_eq_false'] at hdom
      have hcT : c ∈ T := by simp [T, hcJ, le4_trans hb.2 (le4_of_dominates hdom)]
      exact absurd (hmax c hcT) (not_le.mpr (rank_lt hdom))
    exact ⟨b, hb.1, sub_of_le4 hb.2, hc b hb.1 hperm⟩
  · intro hw a ha hp
    rcases lt_or_ge a.g h with hlt | hge
    swap; · exact hge
    obtain ⟨b, hb, hsub, hg⟩ := hw a ha hlt
    have hd := dominates_of_witness hsub hlt hg
    unfold Permitted at hp
    rw [List.all_eq_true] at hp
    have := hp b hb
    simp [hd] at this

theorem not_compliant_of_unwitnessed {h : ℤ} {J : List Entry} {a : Entry} (ha : a ∈ J) (hlt : a.g < h)
    (hno : ∀ b ∈ J, a.sub b = true → b.g < h) : ¬ Compliant h J := by
  rw [compliant_iff_witnessed]
  intro hw
  obtain ⟨b, hb, hsub, hg⟩ := hw a ha hlt
  exact absurd hg (not_le.mpr (hno b hb hsub))

theorem compliant_append_iff {h : ℤ} {J E : List Entry} (hE : ∀ e ∈ E, h ≤ e.g) :
    Compliant h (J ++ E) ↔ ∀ a ∈ J, a.g < h → ∃ b ∈ J ++ E, a.sub b = true ∧ h ≤ b.g := by
  rw [compliant_iff_witnessed]
  constructor
  · intro hw a ha hlt; exact hw a (List.mem_append_left E ha) hlt
  · intro hw a ha hlt
    rcases List.mem_append.mp ha with ha | ha
    · exact hw a ha hlt
    · exact absurd (hE a ha) (not_le.mpr hlt)

section Pairs

variable {n : ℕ}

noncomputable def val (w : Fin n → ℝ) (u : ℝ → ℝ) (x : Fin n → ℝ) : ℝ := ∑ i, w i * u (x i)

def WeakAll (w : Fin n → ℝ) (x y : Fin n → ℝ) : Prop := ∀ u, Chooser u → val w u y ≤ val w u x

def Beats (w : Fin n → ℝ) (x y : Fin n → ℝ) : Prop :=
  WeakAll w x y ∧ ∃ u, Chooser u ∧ val w u y < val w u x

theorem weakAll_of_le {w x y : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (h : ∀ i, y i ≤ x i) : WeakAll w x y :=
  fun _ hu => Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hu.1 (h i)) (hw i)

theorem beats_of_le {w x y : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (h : ∀ i, y i ≤ x i)
    (hs : val w id y < val w id x) : Beats w x y :=
  ⟨weakAll_of_le hw h, id, chooser_id, hs⟩

theorem not_weakAll_of_cap {w x y : Fin n → ℝ} (t : ℝ)
    (h : val w (fun z => min z t) x < val w (fun z => min z t) y) : ¬ WeakAll w x y :=
  fun H => absurd (H _ (chooser_min t)) (not_le.mpr h)

theorem not_weakAll_of_id {w x y : Fin n → ℝ} (h : val w id x < val w id y) : ¬ WeakAll w x y :=
  fun H => absurd (H _ chooser_id) (not_le.mpr h)

theorem not_beats_of_cap {w x y : Fin n → ℝ} (t : ℝ)
    (h : val w (fun z => min z t) x < val w (fun z => min z t) y) : ¬ Beats w x y :=
  fun H => not_weakAll_of_cap t h H.1

theorem not_beats_of_eq {w x y : Fin n → ℝ} (h : x = y) : ¬ Beats w x y := by
  rintro ⟨-, _, -, hu⟩; subst h; exact lt_irrefl _ hu

theorem not_beats_of_le {w x y : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (h : ∀ i, x i ≤ y i) : ¬ Beats w x y := by
  rintro ⟨-, u, hu, hlt⟩
  exact absurd (weakAll_of_le hw h u hu) (not_le.mpr hlt)

def FailsAgainst (w : Fin n → ℝ) (wl wl' sl sl' : Fin n → ℝ) : Prop :=
  Beats w (fun i => - sl' i) (fun i => - sl i) ∧ ¬ WeakAll w wl wl'

end Pairs

namespace Design

noncomputable section

def w1 : Fin 4 → ℝ := fun _ => 1

def wA : Fin 4 → ℝ := ![3/2, 3/2, 1, 1]
def wB0 : Fin 4 → ℝ := ![4, 0, 1, 1]
def wB2 : Fin 4 → ℝ := ![2, 6/5, 1, 1]
def wC : Fin 4 → ℝ := ![7/4, 27/20, 1, 1]

def wX : Fin 4 → ℝ := ![3/2, 3/2, 1, 1]
def wQ : Fin 4 → ℝ := ![1, 1, 1, 1]

def sA : Fin 4 → ℝ := ![1, 0, 0, 0]
def s0 : Fin 4 → ℝ := ![0, 0, 0, 0]

theorem w1_nonneg : ∀ i, 0 ≤ w1 i := fun _ => zero_le_one

theorem A_fails_S : FailsAgainst w1 wA wB0 sA s0 := by
  refine ⟨beats_of_le w1_nonneg (by intro i; fin_cases i <;> norm_num [sA, s0])
    (by norm_num [val, w1, sA, s0, Fin.sum_univ_four]), not_weakAll_of_id ?_⟩
  norm_num [val, w1, wA, wB0, Fin.sum_univ_four]

theorem zero_passes_S (s' : Fin 4 → ℝ) (hs' : ∀ i, 0 ≤ s' i) :
    ¬ Beats w1 (fun i => - s' i) (fun i => - s0 i) :=
  not_beats_of_le w1_nonneg (by intro i; fin_cases i <;> simp [s0, hs'])

theorem notBeats_wA_wB0 : ¬ Beats w1 wA wB0 := not_beats_of_cap (4 : ℝ)
  (by norm_num [val, w1, wA, wB0, Fin.sum_univ_four, min_def])
theorem notBeats_wA_wB2 : ¬ Beats w1 wA wB2 := not_beats_of_cap (2 : ℝ)
  (by norm_num [val, w1, wA, wB2, Fin.sum_univ_four, min_def])
theorem notBeats_wA_wC : ¬ Beats w1 wA wC := not_beats_of_cap (7 / 4 : ℝ)
  (by norm_num [val, w1, wA, wC, Fin.sum_univ_four, min_def])
theorem beats_wA_wQ : Beats w1 wA wQ := beats_of_le w1_nonneg
  (by intro i; fin_cases i <;> norm_num [wA, wQ])
  (by norm_num [val, w1, wA, wQ, Fin.sum_univ_four])
theorem notBeats_wA_wX : ¬ Beats w1 wA wX := not_beats_of_eq rfl
theorem notBeats_wB0_wA : ¬ Beats w1 wB0 wA := not_beats_of_cap (1 : ℝ)
  (by norm_num [val, w1, wB0, wA, Fin.sum_univ_four, min_def])
theorem notBeats_wB0_wB2 : ¬ Beats w1 wB0 wB2 := not_beats_of_cap (1 : ℝ)
  (by norm_num [val, w1, wB0, wB2, Fin.sum_univ_four, min_def])
theorem notBeats_wB0_wC : ¬ Beats w1 wB0 wC := not_beats_of_cap (1 : ℝ)
  (by norm_num [val, w1, wB0, wC, Fin.sum_univ_four, min_def])
theorem notBeats_wB0_wQ : ¬ Beats w1 wB0 wQ := not_beats_of_cap (1 : ℝ)
  (by norm_num [val, w1, wB0, wQ, Fin.sum_univ_four, min_def])
theorem notBeats_wB0_wX : ¬ Beats w1 wB0 wX := not_beats_of_cap (1 : ℝ)
  (by norm_num [val, w1, wB0, wX, Fin.sum_univ_four, min_def])
theorem notBeats_wB2_wA : ¬ Beats w1 wB2 wA := not_beats_of_cap (3 / 2 : ℝ)
  (by norm_num [val, w1, wB2, wA, Fin.sum_univ_four, min_def])
theorem notBeats_wB2_wB0 : ¬ Beats w1 wB2 wB0 := not_beats_of_cap (4 : ℝ)
  (by norm_num [val, w1, wB2, wB0, Fin.sum_univ_four, min_def])
theorem notBeats_wB2_wC : ¬ Beats w1 wB2 wC := not_beats_of_cap (27 / 20 : ℝ)
  (by norm_num [val, w1, wB2, wC, Fin.sum_univ_four, min_def])
theorem beats_wB2_wQ : Beats w1 wB2 wQ := beats_of_le w1_nonneg
  (by intro i; fin_cases i <;> norm_num [wB2, wQ])
  (by norm_num [val, w1, wB2, wQ, Fin.sum_univ_four])
theorem notBeats_wB2_wX : ¬ Beats w1 wB2 wX := not_beats_of_cap (3 / 2 : ℝ)
  (by norm_num [val, w1, wB2, wX, Fin.sum_univ_four, min_def])
theorem notBeats_wC_wA : ¬ Beats w1 wC wA := not_beats_of_cap (3 / 2 : ℝ)
  (by norm_num [val, w1, wC, wA, Fin.sum_univ_four, min_def])
theorem notBeats_wC_wB0 : ¬ Beats w1 wC wB0 := not_beats_of_cap (4 : ℝ)
  (by norm_num [val, w1, wC, wB0, Fin.sum_univ_four, min_def])
theorem notBeats_wC_wB2 : ¬ Beats w1 wC wB2 := not_beats_of_cap (2 : ℝ)
  (by norm_num [val, w1, wC, wB2, Fin.sum_univ_four, min_def])
theorem beats_wC_wQ : Beats w1 wC wQ := beats_of_le w1_nonneg
  (by intro i; fin_cases i <;> norm_num [wC, wQ])
  (by norm_num [val, w1, wC, wQ, Fin.sum_univ_four])
theorem notBeats_wC_wX : ¬ Beats w1 wC wX := not_beats_of_cap (3 / 2 : ℝ)
  (by norm_num [val, w1, wC, wX, Fin.sum_univ_four, min_def])
theorem notBeats_wQ_wA : ¬ Beats w1 wQ wA := not_beats_of_cap (3 / 2 : ℝ)
  (by norm_num [val, w1, wQ, wA, Fin.sum_univ_four, min_def])
theorem notBeats_wQ_wB0 : ¬ Beats w1 wQ wB0 := not_beats_of_cap (4 : ℝ)
  (by norm_num [val, w1, wQ, wB0, Fin.sum_univ_four, min_def])
theorem notBeats_wQ_wB2 : ¬ Beats w1 wQ wB2 := not_beats_of_cap (6 / 5 : ℝ)
  (by norm_num [val, w1, wQ, wB2, Fin.sum_univ_four, min_def])
theorem notBeats_wQ_wC : ¬ Beats w1 wQ wC := not_beats_of_cap (27 / 20 : ℝ)
  (by norm_num [val, w1, wQ, wC, Fin.sum_univ_four, min_def])
theorem notBeats_wQ_wX : ¬ Beats w1 wQ wX := not_beats_of_cap (3 / 2 : ℝ)
  (by norm_num [val, w1, wQ, wX, Fin.sum_univ_four, min_def])
theorem notBeats_wX_wA : ¬ Beats w1 wX wA := not_beats_of_eq rfl
theorem notBeats_wX_wB0 : ¬ Beats w1 wX wB0 := not_beats_of_cap (4 : ℝ)
  (by norm_num [val, w1, wX, wB0, Fin.sum_univ_four, min_def])
theorem notBeats_wX_wB2 : ¬ Beats w1 wX wB2 := not_beats_of_cap (2 : ℝ)
  (by norm_num [val, w1, wX, wB2, Fin.sum_univ_four, min_def])
theorem notBeats_wX_wC : ¬ Beats w1 wX wC := not_beats_of_cap (7 / 4 : ℝ)
  (by norm_num [val, w1, wX, wC, Fin.sum_univ_four, min_def])
theorem beats_wX_wQ : Beats w1 wX wQ := beats_of_le w1_nonneg
  (by intro i; fin_cases i <;> norm_num [wX, wQ])
  (by norm_num [val, w1, wX, wQ, Fin.sum_univ_four])

theorem pkg_none : ¬ Compliant 10 [⟨false, true, true, 10⟩, ⟨true, true, false, 0⟩, ⟨true, true, false, 8⟩, ⟨true, false, true, 9⟩] := by decide

theorem pkg_Q : ¬ Compliant 10 [⟨false, true, true, 10⟩, ⟨true, true, false, 0⟩, ⟨true, true, false, 8⟩, ⟨true, false, true, 9⟩] := by decide

theorem pkg_X : ¬ Compliant 10 [⟨false, true, true, 10⟩, ⟨true, true, false, 0⟩, ⟨true, true, false, 8⟩, ⟨true, false, true, 9⟩, ⟨true, true, false, 10⟩] := by decide

theorem pkg_Y : ¬ Compliant 10 [⟨false, true, true, 10⟩, ⟨true, true, false, 0⟩, ⟨true, true, false, 8⟩, ⟨true, false, true, 9⟩, ⟨true, false, true, 10⟩] := by decide

theorem pkg_Z : Compliant 10 [⟨false, true, true, 10⟩, ⟨true, true, false, 0⟩, ⟨true, true, false, 8⟩, ⟨true, false, true, 9⟩, ⟨true, true, true, 10⟩] := by decide

theorem pkg_Q_X : ¬ Compliant 10 [⟨false, true, true, 10⟩, ⟨true, true, false, 0⟩, ⟨true, true, false, 8⟩, ⟨true, false, true, 9⟩, ⟨true, true, false, 10⟩] := by decide

theorem pkg_Q_Y : ¬ Compliant 10 [⟨false, true, true, 10⟩, ⟨true, true, false, 0⟩, ⟨true, true, false, 8⟩, ⟨true, false, true, 9⟩, ⟨true, false, true, 10⟩] := by decide

theorem pkg_Q_Z : Compliant 10 [⟨false, true, true, 10⟩, ⟨true, true, false, 0⟩, ⟨true, true, false, 8⟩, ⟨true, false, true, 9⟩, ⟨true, true, true, 10⟩] := by decide

theorem pkg_X_Y : Compliant 10 [⟨false, true, true, 10⟩, ⟨true, true, false, 0⟩, ⟨true, true, false, 8⟩, ⟨true, false, true, 9⟩, ⟨true, true, false, 10⟩, ⟨true, false, true, 10⟩] := by decide

theorem pkg_X_Z : Compliant 10 [⟨false, true, true, 10⟩, ⟨true, true, false, 0⟩, ⟨true, true, false, 8⟩, ⟨true, false, true, 9⟩, ⟨true, true, false, 10⟩, ⟨true, true, true, 10⟩] := by decide

theorem pkg_Y_Z : Compliant 10 [⟨false, true, true, 10⟩, ⟨true, true, false, 0⟩, ⟨true, true, false, 8⟩, ⟨true, false, true, 9⟩, ⟨true, false, true, 10⟩, ⟨true, true, true, 10⟩] := by decide

theorem pkg_Q_X_Y : Compliant 10 [⟨false, true, true, 10⟩, ⟨true, true, false, 0⟩, ⟨true, true, false, 8⟩, ⟨true, false, true, 9⟩, ⟨true, true, false, 10⟩, ⟨true, false, true, 10⟩] := by decide

theorem pkg_Q_X_Z : Compliant 10 [⟨false, true, true, 10⟩, ⟨true, true, false, 0⟩, ⟨true, true, false, 8⟩, ⟨true, false, true, 9⟩, ⟨true, true, false, 10⟩, ⟨true, true, true, 10⟩] := by decide

theorem pkg_Q_Y_Z : Compliant 10 [⟨false, true, true, 10⟩, ⟨true, true, false, 0⟩, ⟨true, true, false, 8⟩, ⟨true, false, true, 9⟩, ⟨true, false, true, 10⟩, ⟨true, true, true, 10⟩] := by decide

theorem pkg_X_Y_Z : Compliant 10 [⟨false, true, true, 10⟩, ⟨true, true, false, 0⟩, ⟨true, true, false, 8⟩, ⟨true, false, true, 9⟩, ⟨true, true, false, 10⟩, ⟨true, false, true, 10⟩, ⟨true, true, true, 10⟩] := by decide

theorem pkg_Q_X_Y_Z : Compliant 10 [⟨false, true, true, 10⟩, ⟨true, true, false, 0⟩, ⟨true, true, false, 8⟩, ⟨true, false, true, 9⟩, ⟨true, true, false, 10⟩, ⟨true, false, true, 10⟩, ⟨true, true, true, 10⟩] := by decide

end

end Design

namespace I13

noncomputable section

def wI : Fin 2 → ℝ := ![1, 3]
def ban : Fin 2 → ℝ := ![8, 10]
def act : Fin 2 → ℝ := ![10, 9]

def equal (r : ℝ) : Fin 2 → ℝ := ![r, r]

theorem wI_nonneg : ∀ i, 0 ≤ wI i := by intro i; fin_cases i <;> norm_num [wI]

theorem nine_lt_iff (c : ℝ) : 9 < (37 - c) / 4 ↔ c < 1 := by constructor <;> intro h <;> linarith

theorem r_half : (37 - (1 / 2 : ℝ)) / 4 = 73 / 8 := by norm_num

theorem act_beats_equal {r : ℝ} (hr : r ≤ 9) : Beats wI act (equal r) :=
  beats_of_le wI_nonneg (by intro i; fin_cases i <;> simp [act, equal] <;> linarith)
    (by simp [val, wI, act, equal, Fin.sum_univ_two]; linarith)

theorem not_weak_act {r : ℝ} (hr : 9 < r) : ¬ WeakAll wI act (equal r) := by
  apply not_weakAll_of_cap r
  have h1 : min (10 : ℝ) r ≤ r := min_le_right _ _
  have h2 : min (9 : ℝ) r = 9 := min_eq_left hr.le
  simp only [val, wI, act, equal, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    min_self, h2]
  linarith

theorem not_weak_ban {r : ℝ} (hr : 8 < r) : ¬ WeakAll wI ban (equal r) := by
  apply not_weakAll_of_cap r
  have h1 : min (10 : ℝ) r ≤ r := min_le_right _ _
  have h2 : min (8 : ℝ) r = 8 := min_eq_left hr.le
  simp only [val, wI, ban, equal, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    min_self, h2]
  linarith

theorem equal_justified_iff {r : ℝ} (h8 : 8 < r) :
    (¬ Beats wI act (equal r) ∧ ¬ Beats wI ban (equal r)) ↔ 9 < r := by
  constructor
  · rintro ⟨h, -⟩
    by_contra hle
    exact h (act_beats_equal (not_lt.mp hle))
  · intro hr
    exact ⟨fun H => not_weak_act hr H.1, fun H => not_weak_ban h8 H.1⟩

def sEq (s : ℝ) : Fin 2 → ℝ := ![0, s]
def sNone : Fin 2 → ℝ := ![0, 0]

theorem equal_fails_S {r s : ℝ} (hs : 0 < s) (hr : r < 19 / 2) :
    FailsAgainst wI (equal r) ban (sEq s) sNone := by
  refine ⟨beats_of_le wI_nonneg (by intro i; fin_cases i <;> simp [sEq, sNone]; linarith) ?_,
    not_weakAll_of_id ?_⟩
  · simp [val, wI, sEq, sNone, Fin.sum_univ_two]; linarith
  · simp [val, wI, ban, equal, Fin.sum_univ_two]; linarith

theorem equal_passes_S (s' : Fin 2 → ℝ) (hs' : ∀ i, 0 ≤ s' i) :
    ¬ Beats wI (fun i => - s' i) (fun i => - sEq 0 i) :=
  not_beats_of_le wI_nonneg (by intro i; fin_cases i <;> simp [sEq, hs'])

end

def ban8 : Entry := ⟨true, true, true, 64⟩
def actGoods : Entry := ⟨true, true, true, 72⟩
def actStrict : Entry := ⟨false, true, true, 72⟩
def eq0 : Entry := ⟨true, true, true, 73⟩
def eq1 : Entry := ⟨false, true, true, 73⟩

theorem s0_goods_8 : Compliant 64 [ban8, actGoods, eq0] := by decide
theorem s0_goods_9 : Compliant 72 [ban8, actGoods, eq0] := by decide
theorem s0_goods_sus : Compliant 73 [ban8, actGoods, eq0] := by decide
theorem s0_strict_8 : Compliant 64 [ban8, actStrict, eq0] := by decide
theorem s0_strict_9 : Compliant 72 [ban8, actStrict, eq0] := by decide
theorem s0_strict_sus : Compliant 73 [ban8, actStrict, eq0] := by decide

theorem above_fails (J : List Entry) (a : Entry) (ha : a ∈ J) (h : ℤ) (hJ : ∀ b ∈ J, b.g < h) :
    ¬ Compliant h J :=
  not_compliant_of_unwitnessed ha (hJ a ha) (fun b hb _ => hJ b hb)

theorem s1_strict_9 : ¬ Compliant 72 [ban8, actStrict, eq1] := by decide
theorem s1_strict_sus : ¬ Compliant 73 [ban8, actStrict, eq1] := by decide

end I13

end Lex.Synthesis
