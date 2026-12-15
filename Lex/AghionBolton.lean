import Mathlib
import Lex.Basic

namespace Lex.AghionBolton

inductive Pos

  | fortIn

  | harmIn

  | fortOut

  | harmOut
  deriving DecidableEq

instance : Fintype Pos :=
  ⟨{.fortIn, .harmIn, .fortOut, .harmOut}, fun x => by cases x <;> simp⟩

theorem sum_pos (f : Pos → ℝ) : ∑ p, f p = f .fortIn + f .harmIn + f .fortOut + f .harmOut := by
  show ∑ p ∈ ({.fortIn, .harmIn, .fortOut, .harmOut} : Finset Pos), f p = _
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  ring

structure Econ where
  m : ℝ
  B : ℝ
  b : ℝ
  w : ℝ
  c : ℝ
  lam : ℝ

namespace Econ

variable (E : Econ)

structure Hyp : Prop where
  m_nonneg : 0 ≤ E.m
  m_le_one : E.m ≤ 1
  B_pos : 0 < E.B
  b_pos : 0 < E.b
  w_pos : 0 < E.w
  c_pos : 0 < E.c
  lam_pos : 0 < E.lam
  lam_lt_one : E.lam < 1

def A1benefit : Prop := E.c ≤ E.B * E.m - E.b * (1 - E.m)

def A1budget : Prop := E.c ≤ E.w * E.m + E.w * (1 - E.m) * (1 - E.lam)

def A1 : Prop := E.A1benefit ∧ E.A1budget

def IC (l : ℝ) : Prop := E.c ≤ E.B * min E.m l - E.b * max (l - E.m) 0

def BC (l : ℝ) : Prop := E.c + E.b * max (l - E.m) 0 ≤ E.w * min E.m l + (1 - l) * E.w * (1 - E.lam)

noncomputable def pi1 (l : ℝ) : ℝ :=
  E.w + E.B - (max (l - E.m) 0 * E.b + E.c) / min E.m l + (1 - l) * E.w * (1 - E.lam) / min E.m l

noncomputable def pi0 (l : ℝ) : ℝ := E.w + (1 - l) * E.w * (1 - E.lam) / min E.m l

noncomputable def chance (l : ℝ) : Pos → ℝ
  | .fortIn => min E.m l
  | .harmIn => max (l - E.m) 0
  | .fortOut => max (E.m - l) 0
  | .harmOut => 1 - max E.m l

noncomputable def pay1 (l : ℝ) : Pos → ℝ
  | .fortIn => E.pi1 l
  | .harmIn => E.w
  | .fortOut => E.B
  | .harmOut => -E.b

noncomputable def pay0 (l : ℝ) : Pos → ℝ
  | .fortIn => E.pi0 l
  | .harmIn => E.w
  | .fortOut => 0
  | .harmOut => 0

noncomputable def val (φ : ℝ → ℝ) (l : ℝ) (f : Pos → ℝ) : ℝ := ∑ p, E.chance l p * φ (f p)

noncomputable def value1 (φ : ℝ → ℝ) (l : ℝ) : ℝ := E.val φ l (E.pay1 l)

noncomputable def value0 (φ : ℝ → ℝ) (l : ℝ) : ℝ := E.val φ l (E.pay0 l)

def P1 (l : ℝ) : ℝ := E.w + E.m * E.B - (1 - E.m) * E.b - E.c - E.lam * (1 - l) * E.w

def P0 (l : ℝ) : ℝ := E.w - E.lam * (1 - l) * E.w

open Classical in

noncomputable def P (l : ℝ) : ℝ := if E.BC l then E.P1 l else E.P0 l

open Classical in

noncomputable def Ptrue (l : ℝ) : ℝ := if E.BC l ∧ E.IC l then E.P1 l else E.P0 l

def K : ℝ := E.c + E.b * (1 - E.m) - E.w * E.m

def D : ℝ := E.w * (1 - E.lam) + E.b

noncomputable def r : ℝ := ((E.w + E.b) * E.m + E.w * (1 - E.lam) - E.c) / E.D

noncomputable def mstar : ℝ := min E.r 1

def S : ℝ := E.m * E.B - (1 - E.m) * E.b - E.c

noncomputable def T : ℝ := E.lam * E.w * E.K / E.D

noncomputable def Tprinted : ℝ := E.lam * E.w * (E.b * (1 - E.m) + E.w * E.m - E.c) / E.D

def cond4 : Prop := E.w * E.m ≤ E.c + E.b * (1 - E.m)

def cond5 : Prop := E.T < E.S

def cond5printed : Prop := E.Tprinted < E.S

def Opt (l : ℝ) : Prop := l ∈ Set.Ioc (0 : ℝ) 1 ∧ ∀ l' ∈ Set.Ioc (0 : ℝ) 1, E.P l' ≤ E.P l

def OptT (l : ℝ) : Prop := l ∈ Set.Ioc (0 : ℝ) 1 ∧ ∀ l' ∈ Set.Ioc (0 : ℝ) 1, E.Ptrue l' ≤ E.Ptrue l

open Classical in

noncomputable def optRule : ℝ := if 0 < E.K ∧ E.T < E.S then E.mstar else 1

variable {E}

theorem D_pos (h : E.Hyp) : 0 < E.D := by
  unfold D; have := mul_pos h.w_pos (sub_pos.2 h.lam_lt_one); linarith [h.b_pos]

theorem m_pos (h : E.Hyp) (hA : E.A1benefit) : 0 < E.m := by
  rcases h.m_nonneg.lt_or_eq with hm | hm
  · exact hm
  · unfold A1benefit at hA; rw [← hm] at hA; linarith [h.c_pos, h.b_pos]

theorem min_add_max (m l : ℝ) : min m l + max (l - m) 0 = l := by
  rcases le_total l m with h | h
  · rw [min_eq_right h, max_eq_right (by linarith)]; ring
  · rw [min_eq_left h, max_eq_left (by linarith)]; ring

theorem chance_sum (l : ℝ) : ∑ p, E.chance l p = 1 := by
  rw [sum_pos]; simp only [chance]
  rcases le_total l E.m with h | h
  · rw [min_eq_right h, max_eq_right (by linarith), max_eq_left (by linarith), max_eq_left h]; ring
  · rw [min_eq_left h, max_eq_left (by linarith), max_eq_right (by linarith), max_eq_right h]; ring

theorem chance_nonneg (h : E.Hyp) {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (p : Pos) : 0 ≤ E.chance l p := by
  cases p <;> simp only [chance]
  · exact le_min h.m_nonneg hl0
  · exact le_max_right _ _
  · exact le_max_right _ _
  · exact sub_nonneg.2 (max_le h.m_le_one hl1)

theorem value1_id (hm : 0 < E.m) {l : ℝ} (hl : 0 < l) : E.value1 id l = E.P1 l := by
  unfold value1 val P1
  rw [sum_pos]
  simp only [chance, pay1, pi1, id]
  rcases le_total l E.m with h | h
  · rw [min_eq_right h, max_eq_right (by linarith : l - E.m ≤ 0), max_eq_left (by linarith : 0 ≤ E.m - l),
      max_eq_left h]
    field_simp
    ring
  · rw [min_eq_left h, max_eq_left (by linarith : 0 ≤ l - E.m), max_eq_right (by linarith : E.m - l ≤ 0),
      max_eq_right h]
    field_simp
    ring

theorem value0_id (hm : 0 < E.m) {l : ℝ} (hl : 0 < l) : E.value0 id l = E.P0 l := by
  unfold value0 val P0
  rw [sum_pos]
  simp only [chance, pay0, pi0, id]
  rcases le_total l E.m with h | h
  · rw [min_eq_right h, max_eq_right (by linarith : l - E.m ≤ 0)]
    field_simp
    ring
  · rw [min_eq_left h, max_eq_left (by linarith : 0 ≤ l - E.m)]
    field_simp
    ring

open Classical in

theorem P_eq_veil (hm : 0 < E.m) {l : ℝ} (hl : 0 < l) :
    E.P l = if E.BC l then E.value1 id l else E.value0 id l := by
  unfold P; split_ifs <;> simp [value1_id hm hl, value0_id hm hl]

theorem harmIn_indifferent (l : ℝ) : E.pay1 l .harmIn = E.pay0 l .harmIn := rfl

theorem pi0_le_pi1_iff {l : ℝ} (hpos : 0 < min E.m l) : E.pi0 l ≤ E.pi1 l ↔ E.IC l := by
  have e : E.pi1 l = E.pi0 l + (E.B - (max (l - E.m) 0 * E.b + E.c) / min E.m l) := by
    unfold pi1 pi0; ring
  rw [e, le_add_iff_nonneg_right, sub_nonneg, div_le_iff₀ hpos]
  unfold IC; constructor <;> intro h <;> linarith

theorem r_eq (h : E.Hyp) : E.r = 1 - E.K / E.D := by
  have hD := D_pos h
  rw [eq_sub_iff_add_eq]; unfold Econ.r
  rw [← add_div, div_eq_one_iff_eq hD.ne']
  unfold K D; ring

theorem mstar_eq (h : E.Hyp) : E.mstar = 1 - max E.K 0 / E.D := by
  have hD := D_pos h
  unfold mstar; rw [r_eq h]
  rcases le_or_gt E.K 0 with hK | hK
  · rw [max_eq_right hK, zero_div, sub_zero]
    apply min_eq_right
    have : E.K / E.D ≤ 0 := (div_le_iff₀ hD).2 (by rw [zero_mul]; exact hK)
    linarith
  · rw [max_eq_left hK.le]
    apply min_eq_left
    have := div_pos hK hD
    linarith

theorem mstar_eq_r (h : E.Hyp) (hK : 0 < E.K) : E.mstar = E.r := by
  rw [mstar_eq h, r_eq h, max_eq_left hK.le]

theorem r_lt_one (h : E.Hyp) (hK : 0 < E.K) : E.r < 1 := by
  rw [r_eq h]; have := div_pos hK (D_pos h); linarith

theorem mstar_eq_one (h : E.Hyp) (hK : E.K ≤ 0) : E.mstar = 1 := by
  rw [mstar_eq h, max_eq_right hK, zero_div, sub_zero]

theorem mstar_le_one : E.mstar ≤ 1 := min_le_right _ _

theorem mstar_lt_one_iff (h : E.Hyp) : E.mstar < 1 ↔ 0 < E.K := by
  constructor
  · intro h1; by_contra hK; push Not at hK; rw [mstar_eq_one h hK] at h1; exact lt_irrefl _ h1
  · intro hK; rw [mstar_eq_r h hK]; exact r_lt_one h hK

theorem mstar_eq_one_of_cond4_eq (h : E.Hyp) (heq : E.w * E.m = E.c + E.b * (1 - E.m)) : E.mstar = 1 :=
  mstar_eq_one h (by unfold K; linarith)

theorem BC_iff_of_ge (h : E.Hyp) {l : ℝ} (hl : E.m ≤ l) : E.BC l ↔ l ≤ E.r := by
  unfold BC Econ.r
  rw [min_eq_left hl, max_eq_left (sub_nonneg.2 hl), le_div_iff₀ (D_pos h)]
  unfold D
  constructor <;> intro hh <;> linarith

theorem m_le_r (h : E.Hyp) (hB : E.A1budget) : E.m ≤ E.r := by
  unfold Econ.r; rw [le_div_iff₀ (D_pos h)]; unfold D; unfold A1budget at hB; linarith

theorem m_le_mstar (h : E.Hyp) (hB : E.A1budget) : E.m ≤ E.mstar := le_min (m_le_r h hB) h.m_le_one

theorem mstar_pos (h : E.Hyp) (hA : E.A1) : 0 < E.mstar := (m_pos h hA.1).trans_le (m_le_mstar h hA.2)

theorem mstar_mem (h : E.Hyp) (hA : E.A1) : E.mstar ∈ Set.Ioc (0 : ℝ) 1 := ⟨mstar_pos h hA, mstar_le_one⟩

theorem BC_le_r (h : E.Hyp) (hB : E.A1budget) {l : ℝ} (hl : E.BC l) : l ≤ E.r := by
  rcases le_total l E.m with h' | h'
  · exact h'.trans (m_le_r h hB)
  · exact (BC_iff_of_ge h h').1 hl

theorem BC_mstar (h : E.Hyp) (hB : E.A1budget) : E.BC E.mstar :=
  (BC_iff_of_ge h (m_le_mstar h hB)).2 (min_le_left _ _)

theorem BC_binds (h : E.Hyp) (hK : 0 < E.K) :
    E.c + E.b * (E.mstar - E.m) = E.w * E.m + (1 - E.mstar) * E.w * (1 - E.lam) := by
  rw [mstar_eq_r h hK]
  have hD := D_pos h
  have e : E.r * E.D = (E.w + E.b) * E.m + E.w * (1 - E.lam) - E.c := by
    unfold Econ.r; field_simp
  unfold D at e; linarith

theorem BC_one_iff (h : E.Hyp) : E.BC 1 ↔ E.K ≤ 0 := by
  unfold BC K
  rw [min_eq_left h.m_le_one, max_eq_left (by linarith [h.m_le_one])]
  constructor <;> intro hh <;> linarith

theorem IC_of_ge (h : E.Hyp) (hA : E.A1benefit) {l : ℝ} (hl : E.m ≤ l) (hl1 : l ≤ 1) : E.IC l := by
  unfold IC; rw [min_eq_left hl, max_eq_left (sub_nonneg.2 hl)]
  unfold A1benefit at hA
  have := mul_le_mul_of_nonneg_left hl1 h.b_pos.le
  linarith

theorem IC_mstar (h : E.Hyp) (hA : E.A1) : E.IC E.mstar :=
  IC_of_ge h hA.1 (m_le_mstar h hA.2) mstar_le_one

theorem S_nonneg (hA : E.A1benefit) : 0 ≤ E.S := by unfold S; unfold A1benefit at hA; linarith

theorem P0_le_P1 (hA : E.A1benefit) (l : ℝ) : E.P0 l ≤ E.P1 l := by
  have := S_nonneg hA; unfold P0 P1; unfold S at this; linarith

theorem P1_lt (h : E.Hyp) {l l' : ℝ} (hll : l < l') : E.P1 l < E.P1 l' := by
  unfold P1
  have := mul_pos (mul_pos h.lam_pos h.w_pos) (sub_pos.2 hll)
  linarith

theorem P1_le (h : E.Hyp) {l l' : ℝ} (hll : l ≤ l') : E.P1 l ≤ E.P1 l' := by
  rcases hll.lt_or_eq with hlt | rfl
  · exact (P1_lt h hlt).le
  · exact le_rfl

theorem P0_lt_w (h : E.Hyp) {l : ℝ} (hl : l < 1) : E.P0 l < E.w := by
  unfold P0; have := mul_pos (mul_pos h.lam_pos (sub_pos.2 hl)) h.w_pos; linarith

theorem P0_le_w (h : E.Hyp) {l : ℝ} (hl : l ≤ 1) : E.P0 l ≤ E.w := by
  unfold P0; have := mul_nonneg (mul_nonneg h.lam_pos.le (sub_nonneg.2 hl)) h.w_pos.le; linarith

theorem P0_one : E.P0 1 = E.w := by unfold P0; ring

theorem P_le_P1 (hA : E.A1benefit) (l : ℝ) : E.P l ≤ E.P1 l := by
  unfold P; split_ifs
  · exact le_rfl
  · exact P0_le_P1 hA l

theorem P1_mstar (h : E.Hyp) : E.P1 E.mstar = E.w + E.S - E.lam * E.w * max E.K 0 / E.D := by
  rw [P1, mstar_eq h]; unfold S; ring

theorem P1_mstar_of_pos (h : E.Hyp) (hK : 0 < E.K) : E.P1 E.mstar = E.w + E.S - E.T := by
  rw [P1_mstar h, max_eq_left hK.le]; rfl

theorem P_mstar (h : E.Hyp) (hA : E.A1) : E.P E.mstar = E.P1 E.mstar := ite_eq_left (BC_mstar h hA.2)

theorem P_one_of_pos (h : E.Hyp) (hK : 0 < E.K) : E.P 1 = E.w := by
  unfold P; rw [ite_eq_right (fun h1 => (not_le.2 hK) ((BC_one_iff h).1 h1)), P0_one]

theorem opt_iff (h : E.Hyp) (hA : E.A1) {l : ℝ} :
    E.Opt l ↔ (0 < E.K ∧ E.T ≤ E.S ∧ l = E.mstar) ∨ ((E.K ≤ 0 ∨ E.S ≤ E.T) ∧ l = 1) := by
  have one_mem : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨one_pos, le_rfl⟩
  rcases le_or_gt E.K 0 with hK | hK
  · have hBC1 : E.BC 1 := (BC_one_iff h).2 hK
    have hP1 : E.P 1 = E.P1 1 := ite_eq_left hBC1
    have key : ∀ l' ∈ Set.Ioc (0 : ℝ) 1, l' ≠ 1 → E.P l' < E.P 1 := by
      intro l' hl' hne
      rw [hP1]
      exact lt_of_le_of_lt (P_le_P1 hA.1 l') (P1_lt h (lt_of_le_of_ne hl'.2 hne))
    constructor
    · rintro ⟨hl, hmax⟩
      right; refine ⟨Or.inl hK, ?_⟩
      by_contra hne
      exact absurd (hmax 1 one_mem) (not_le.2 (key l hl hne))
    · rintro (⟨hK', -, -⟩ | ⟨-, rfl⟩)
      · exact absurd hK' (not_lt.2 hK)
      · refine ⟨one_mem, fun l' hl' => ?_⟩
        rcases eq_or_ne l' 1 with rfl | hne
        · exact le_rfl
        · exact (key l' hl' hne).le
  · have hr := mstar_eq_r h hK
    have hr1 := r_lt_one h hK
    have hmr := m_le_r h hA.2
    have hrmem : E.r ∈ Set.Ioc (0 : ℝ) 1 := ⟨(m_pos h hA.1).trans_le hmr, hr1.le⟩
    have hPr : E.P E.r = E.w + E.S - E.T := by rw [← hr, P_mstar h hA, P1_mstar_of_pos h hK]
    have hP1 : E.P 1 = E.w := P_one_of_pos h hK
    have hb1 : ∀ l', E.BC l' → l' ≠ E.r → E.P l' < E.P E.r := by
      intro l' hBC hne
      have hle := BC_le_r h hA.2 hBC
      rw [← hr, P_mstar h hA, hr]
      unfold P; rw [ite_eq_left hBC]
      exact P1_lt h (lt_of_le_of_ne hle hne)
    have hb0 : ∀ l' ∈ Set.Ioc (0 : ℝ) 1, ¬ E.BC l' → l' ≠ 1 → E.P l' < E.w := by
      intro l' hl' hBC hne
      unfold P; rw [ite_eq_right hBC]
      exact P0_lt_w h (lt_of_le_of_ne hl'.2 hne)
    have hb1' : ∀ l', E.BC l' → E.P l' ≤ E.P E.r := by
      intro l' hBC
      rcases eq_or_ne l' E.r with rfl | hne
      · exact le_rfl
      · exact (hb1 l' hBC hne).le
    have hb0' : ∀ l' ∈ Set.Ioc (0 : ℝ) 1, ¬ E.BC l' → E.P l' ≤ E.w := by
      intro l' hl' hBC
      unfold P; rw [ite_eq_right hBC]
      exact P0_le_w h hl'.2
    constructor
    · rintro ⟨hl, hmax⟩
      by_cases hBC : E.BC l
      · have hlr : l = E.r := by
          by_contra hne
          exact absurd (hmax E.r hrmem) (not_le.2 (hb1 l hBC hne))
        left
        refine ⟨hK, ?_, hlr.trans hr.symm⟩
        have := hmax 1 one_mem
        rw [hP1, hlr, hPr] at this
        linarith
      · have hl1 : l = 1 := by
          by_contra hne
          have := hmax 1 one_mem
          rw [hP1] at this
          exact absurd this (not_le.2 (hb0 l hl hBC hne))
        right
        refine ⟨Or.inr ?_, hl1⟩
        have := hmax E.r hrmem
        rw [hl1, hP1, hPr] at this
        linarith
    · rintro (⟨-, hTS, rfl⟩ | ⟨hKS, rfl⟩)
      · rw [hr]
        refine ⟨hrmem, fun l' hl' => ?_⟩
        by_cases hBC : E.BC l'
        · exact hb1' l' hBC
        · rw [hPr]; have := hb0' l' hl' hBC; linarith
      · have hST : E.S ≤ E.T := hKS.resolve_left (not_le.2 hK)
        refine ⟨one_mem, fun l' hl' => ?_⟩
        rw [hP1]
        by_cases hBC : E.BC l'
        · have := hb1' l' hBC; rw [hPr] at this; linarith
        · exact hb0' l' hl' hBC

theorem opt_iff_mstar (h : E.Hyp) (hA : E.A1) (h5 : E.cond5) (l : ℝ) : E.Opt l ↔ l = E.mstar := by
  rw [opt_iff h hA]
  unfold cond5 at h5
  rcases lt_or_ge 0 E.K with hK | hK
  · constructor
    · rintro (⟨-, -, hl⟩ | ⟨hKS, -⟩)
      · exact hl
      · rcases hKS with hK' | hST
        · exact absurd hK (not_lt.2 hK')
        · exact absurd h5 (not_lt.2 hST)
    · intro hl; exact Or.inl ⟨hK, h5.le, hl⟩
  · rw [mstar_eq_one h hK]
    constructor
    · rintro (⟨hK', -, -⟩ | ⟨-, hl⟩)
      · exact absurd hK' (not_lt.2 hK)
      · exact hl
    · intro hl; exact Or.inr ⟨Or.inl hK, hl⟩

theorem r_eq_mstar (h : E.Hyp) (h4 : E.cond4) : E.r = E.mstar := by
  rcases lt_or_eq_of_le (show 0 ≤ E.K by unfold cond4 at h4; unfold K; linarith) with hK | hK
  · exact (mstar_eq_r h hK).symm
  · rw [mstar_eq_one h hK.ge, r_eq h, ← hK, zero_div, sub_zero]

theorem prop1_interior (h : E.Hyp) (hA : E.A1) (h4 : E.cond4) (h5 : E.cond5) :
    (∀ l, E.Opt l ↔ l = E.r) ∧ E.BC E.r := by
  rw [r_eq_mstar h h4]
  exact ⟨opt_iff_mstar h hA h5, BC_mstar h hA.2⟩

theorem prop1_unanimity (h : E.Hyp) (hA : E.A1) (hn : ¬ (E.cond4 ∧ E.cond5)) :
    E.Opt 1 ∧ (E.BC 1 ↔ E.c + E.b * (1 - E.m) ≤ E.w * E.m) := by
  refine ⟨(opt_iff h hA).2 (Or.inr ⟨?_, rfl⟩), ?_⟩
  · by_cases h4 : E.cond4
    · right; have := not_and.1 hn h4; unfold cond5 at this; exact not_lt.1 this
    · left; unfold cond4 at h4; unfold K; linarith
  · rw [BC_one_iff h]; unfold K; constructor <;> intro hh <;> linarith

theorem prop1_unanimity_unique_iff (h : E.Hyp) (hA : E.A1) (hn : ¬ (E.cond4 ∧ E.cond5)) :
    (∀ l, E.Opt l → l = 1) ↔ ¬ (0 < E.K ∧ E.S = E.T) := by
  constructor
  · rintro hu ⟨hK, hST⟩
    have hopt : E.Opt E.mstar := (opt_iff h hA).2 (Or.inl ⟨hK, hST.ge, rfl⟩)
    have := hu _ hopt
    exact absurd this ((mstar_lt_one_iff h).2 hK).ne
  · intro hnt l hl
    rcases (opt_iff h hA).1 hl with ⟨hK, hTS, -⟩ | ⟨-, hl1⟩
    · exfalso
      have h4 : E.cond4 := by unfold cond4; unfold K at hK; linarith
      have hST : E.S ≤ E.T := by
        by_contra hlt; exact hn ⟨h4, lt_of_not_ge hlt⟩
      exact hnt ⟨hK, le_antisymm hST hTS⟩
    · exact hl1

theorem optRule_opt (h : E.Hyp) (hA : E.A1) : E.Opt E.optRule := by
  unfold optRule; split_ifs with hc
  · exact (opt_iff h hA).2 (Or.inl ⟨hc.1, hc.2.le, rfl⟩)
  · refine (opt_iff h hA).2 (Or.inr ⟨?_, rfl⟩)
    by_cases hK : 0 < E.K
    · exact Or.inr (not_lt.1 fun h5 => hc ⟨hK, h5⟩)
    · exact Or.inl (not_lt.1 hK)

theorem optRule_unique (h : E.Hyp) (hA : E.A1) (hnt : ¬ (0 < E.K ∧ E.S = E.T)) (l : ℝ) :
    E.Opt l ↔ l = E.optRule := by
  constructor
  · intro hl
    unfold optRule; split_ifs with hc
    · rcases (opt_iff h hA).1 hl with ⟨-, -, h'⟩ | ⟨hKS, -⟩
      · exact h'
      · rcases hKS with hK | hST
        · exact absurd hc.1 (not_lt.2 hK)
        · exact absurd hc.2 (not_lt.2 hST)
    · rcases (opt_iff h hA).1 hl with ⟨hK, hTS, -⟩ | ⟨-, h'⟩
      · exfalso
        rcases lt_or_eq_of_le hTS with hlt | heq
        · exact hc ⟨hK, hlt⟩
        · exact hnt ⟨hK, heq.symm⟩
      · exact h'
  · rintro rfl; exact optRule_opt h hA

theorem Ptrue_le_P (hA : E.A1benefit) (l : ℝ) : E.Ptrue l ≤ E.P l := by
  unfold Ptrue P
  by_cases hBC : E.BC l
  · by_cases hIC : E.IC l
    · rw [ite_eq_left ⟨hBC, hIC⟩, ite_eq_left hBC]
    · rw [ite_eq_right (fun hh => hIC hh.2), ite_eq_left hBC]; exact P0_le_P1 hA l
  · rw [ite_eq_right (fun hh => hBC hh.1), ite_eq_right hBC]

theorem Ptrue_eq_P (h : E.Hyp) (hA : E.A1benefit) {l : ℝ} (hl : E.m ≤ l) (hl1 : l ≤ 1) : E.Ptrue l = E.P l := by
  unfold Ptrue P
  have hIC := IC_of_ge h hA hl hl1
  by_cases hBC : E.BC l
  · rw [ite_eq_left ⟨hBC, hIC⟩, ite_eq_left hBC]
  · rw [ite_eq_right (fun hh => hBC hh.1), ite_eq_right hBC]

theorem opt_ge_m (h : E.Hyp) (hA : E.A1) {l : ℝ} (hl : E.Opt l) : E.m ≤ l := by
  rcases (opt_iff h hA).1 hl with ⟨-, -, rfl⟩ | ⟨-, rfl⟩
  · exact m_le_mstar h hA.2
  · exact h.m_le_one

theorem optT_iff_opt (h : E.Hyp) (hA : E.A1) {l : ℝ} : E.OptT l ↔ E.Opt l := by
  constructor
  · rintro ⟨hl, hmax⟩
    have h0 := optRule_opt h hA
    have e0 := Ptrue_eq_P h hA.1 (opt_ge_m h hA h0) h0.1.2
    refine ⟨hl, fun l' hl' => ?_⟩
    calc E.P l' ≤ E.P E.optRule := h0.2 l' hl'
      _ = E.Ptrue E.optRule := e0.symm
      _ ≤ E.Ptrue l := hmax _ h0.1
      _ ≤ E.P l := Ptrue_le_P hA.1 l
  · intro hl
    have e := Ptrue_eq_P h hA.1 (opt_ge_m h hA hl) hl.1.2
    refine ⟨hl.1, fun l' hl' => ?_⟩
    rw [e]; exact (Ptrue_le_P hA.1 l').trans (hl.2 l' hl')

theorem mstar_anti_lam (E : Econ) (h : E.Hyp) {l₁ l₂ : ℝ} (h0 : 0 < l₁) (h12 : l₁ ≤ l₂) (h2 : l₂ < 1) :
    ({E with lam := l₂} : Econ).mstar ≤ ({E with lam := l₁} : Econ).mstar := by
  have h₁ : ({E with lam := l₁} : Econ).Hyp := { h with lam_pos := h0, lam_lt_one := h12.trans_lt h2 }
  have h₂ : ({E with lam := l₂} : Econ).Hyp := { h with lam_pos := h0.trans_le h12, lam_lt_one := h2 }
  rw [mstar_eq h₁, mstar_eq h₂]
  have hD2 := D_pos h₂
  simp only [K, D] at hD2 ⊢
  have : E.w * (1 - l₂) + E.b ≤ E.w * (1 - l₁) + E.b := by nlinarith [h.w_pos]
  have := div_le_div_of_nonneg_left (le_max_right (E.c + E.b * (1 - E.m) - E.w * E.m) 0) hD2 this
  linarith

theorem mstar_strictAnti_lam (E : Econ) (h : E.Hyp) (hK : 0 < E.K) {l₁ l₂ : ℝ} (h0 : 0 < l₁) (h12 : l₁ < l₂)
    (h2 : l₂ < 1) : ({E with lam := l₂} : Econ).mstar < ({E with lam := l₁} : Econ).mstar := by
  have h₁ : ({E with lam := l₁} : Econ).Hyp := { h with lam_pos := h0, lam_lt_one := h12.trans h2 }
  have h₂ : ({E with lam := l₂} : Econ).Hyp := { h with lam_pos := h0.trans h12, lam_lt_one := h2 }
  rw [mstar_eq h₁, mstar_eq h₂]
  have hD2 := D_pos h₂
  simp only [K, D] at hD2 hK ⊢
  rw [max_eq_left hK.le]
  have : E.w * (1 - l₂) + E.b < E.w * (1 - l₁) + E.b := by nlinarith [h.w_pos]
  have := div_lt_div_of_pos_left hK hD2 this
  linarith

theorem mstar_anti_c (E : Econ) (h : E.Hyp) {c₁ c₂ : ℝ} (h0 : 0 < c₁) (h12 : c₁ ≤ c₂) :
    ({E with c := c₂} : Econ).mstar ≤ ({E with c := c₁} : Econ).mstar := by
  have h₁ : ({E with c := c₁} : Econ).Hyp := { h with c_pos := h0 }
  have h₂ : ({E with c := c₂} : Econ).Hyp := { h with c_pos := h0.trans_le h12 }
  rw [mstar_eq h₁, mstar_eq h₂]
  have hD := D_pos h
  simp only [K, D] at hD ⊢
  have hmax : max (c₁ + E.b * (1 - E.m) - E.w * E.m) 0 ≤ max (c₂ + E.b * (1 - E.m) - E.w * E.m) 0 :=
    max_le_max (by linarith) le_rfl
  have := div_le_div_of_nonneg_right hmax hD.le
  linarith

theorem mstar_mono_w (E : Econ) (h : E.Hyp) {w₁ w₂ : ℝ} (h0 : 0 < w₁) (h12 : w₁ ≤ w₂) :
    ({E with w := w₁} : Econ).mstar ≤ ({E with w := w₂} : Econ).mstar := by
  have h₁ : ({E with w := w₁} : Econ).Hyp := { h with w_pos := h0 }
  have h₂ : ({E with w := w₂} : Econ).Hyp := { h with w_pos := h0.trans_le h12 }
  rw [mstar_eq h₁, mstar_eq h₂]
  have hD1 := D_pos h₁
  simp only [K, D] at hD1 ⊢
  have hK : max (E.c + E.b * (1 - E.m) - w₂ * E.m) 0 ≤ max (E.c + E.b * (1 - E.m) - w₁ * E.m) 0 :=
    max_le_max (by nlinarith [h.m_nonneg]) le_rfl
  have hD : w₁ * (1 - E.lam) + E.b ≤ w₂ * (1 - E.lam) + E.b := by nlinarith [h.lam_lt_one]
  have e1 := div_le_div_of_nonneg_right hK (hD1.trans_le hD).le
  have e2 := div_le_div_of_nonneg_left (le_max_right (E.c + E.b * (1 - E.m) - w₁ * E.m) 0) hD1 hD
  linarith

theorem mstar_anti_b (E : Econ) (h : E.Hyp) (hB : E.A1budget) {b₁ b₂ : ℝ} (h0 : 0 < b₁) (h12 : b₁ ≤ b₂) :
    ({E with b := b₂} : Econ).mstar ≤ ({E with b := b₁} : Econ).mstar := by
  have h₁ : ({E with b := b₁} : Econ).Hyp := { h with b_pos := h0 }
  have h₂ : ({E with b := b₂} : Econ).Hyp := { h with b_pos := h0.trans_le h12 }
  rw [mstar_eq h₁, mstar_eq h₂]
  have hD1 := D_pos h₁
  have hD2 := D_pos h₂
  simp only [K, D] at hD1 hD2 ⊢
  unfold A1budget at hB
  rcases le_or_gt (E.c + b₁ * (1 - E.m) - E.w * E.m) 0 with hK | hK
  · rw [max_eq_right hK, zero_div]
    have := div_nonneg (le_max_right (E.c + b₂ * (1 - E.m) - E.w * E.m) 0) hD2.le
    linarith
  · have hK2 : 0 < E.c + b₂ * (1 - E.m) - E.w * E.m := by nlinarith [h.m_le_one]
    rw [max_eq_left hK.le, max_eq_left hK2.le]
    have : (E.c + b₁ * (1 - E.m) - E.w * E.m) / (E.w * (1 - E.lam) + b₁) ≤
        (E.c + b₂ * (1 - E.m) - E.w * E.m) / (E.w * (1 - E.lam) + b₂) := by
      rw [div_le_div_iff₀ hD1 hD2]
      have hx : 0 ≤ (b₂ - b₁) * ((1 - E.m) * (E.w * (1 - E.lam)) + E.w * E.m - E.c) :=
        mul_nonneg (sub_nonneg.2 h12) (by nlinarith)
      nlinarith
    linarith

theorem cond5_of_lam_le (E : Econ) (h : E.Hyp) (hK : 0 ≤ E.K) {l₁ l₂ : ℝ} (h0 : 0 < l₁) (h12 : l₁ ≤ l₂)
    (h2 : l₂ < 1) (h5 : ({E with lam := l₂} : Econ).cond5) : ({E with lam := l₁} : Econ).cond5 := by
  have h₁ : ({E with lam := l₁} : Econ).Hyp := { h with lam_pos := h0, lam_lt_one := h12.trans_lt h2 }
  have hD1 := D_pos h₁
  unfold cond5 T S at h5 ⊢
  simp only [K, D] at hD1 h5 hK ⊢
  have hD : E.w * (1 - l₂) + E.b ≤ E.w * (1 - l₁) + E.b := by nlinarith [h.w_pos]
  have hnum : l₁ * E.w * (E.c + E.b * (1 - E.m) - E.w * E.m) ≤ l₂ * E.w * (E.c + E.b * (1 - E.m) - E.w * E.m) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h12 h.w_pos.le) hK
  have hnn : 0 ≤ l₂ * E.w * (E.c + E.b * (1 - E.m) - E.w * E.m) :=
    mul_nonneg (mul_nonneg (h0.le.trans h12) h.w_pos.le) hK
  have hD2 : 0 < E.w * (1 - l₂) + E.b := by
    have := mul_pos h.w_pos (sub_pos.2 h2); linarith [h.b_pos]
  have e1 := div_le_div_of_nonneg_right hnum hD1.le
  have e2 := div_le_div_of_nonneg_left hnn hD2 hD
  linarith

noncomputable def exLam (lam : ℝ) : Econ := ⟨1 / 2, 5 / 2, 1, 1, 1 / 2, lam⟩

theorem exLam_hyp {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) : (exLam lam).Hyp :=
  ⟨by norm_num [exLam], by norm_num [exLam], by norm_num [exLam], by norm_num [exLam], by norm_num [exLam],
    by norm_num [exLam], h0, h1⟩

theorem exLam_A1 {lam : ℝ} (h1 : lam < 1) : (exLam lam).A1 := by
  refine ⟨by norm_num [A1benefit, exLam], ?_⟩
  unfold A1budget exLam; dsimp only; nlinarith

theorem nonmonotone_in_lam :
    (∀ l, (exLam (1 / 10)).Opt l ↔ l = 14 / 19) ∧ (∀ l, (exLam (1 / 2)).Opt l ↔ l = 2 / 3) ∧
      (∀ l, (exLam (9 / 10)).Opt l ↔ l = 1) := by
  refine ⟨fun l => ?_, fun l => ?_, fun l => ?_⟩
  · rw [optRule_unique (exLam_hyp (by norm_num) (by norm_num)) (exLam_A1 (by norm_num))
      (by norm_num [K, S, T, D, exLam])]
    have : (exLam (1 / 10)).optRule = 14 / 19 := by
      norm_num [optRule, K, S, T, D, mstar, Econ.r, exLam, min_def]
    rw [this]
  · rw [optRule_unique (exLam_hyp (by norm_num) (by norm_num)) (exLam_A1 (by norm_num))
      (by norm_num [K, S, T, D, exLam])]
    have : (exLam (1 / 2)).optRule = 2 / 3 := by
      norm_num [optRule, K, S, T, D, mstar, Econ.r, exLam, min_def]
    rw [this]
  · rw [optRule_unique (exLam_hyp (by norm_num) (by norm_num)) (exLam_A1 (by norm_num))
      (by norm_num [K, S, T, D, exLam])]
    have : (exLam (9 / 10)).optRule = 1 := by
      norm_num [optRule, K, S, T, D, exLam]
    rw [this]

theorem no_jump_example {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    let E : Econ := ⟨1 / 2, 3, 1, 1, 1 / 2, lam⟩
    E.Hyp ∧ E.A1 ∧ 0 < E.K ∧ E.cond5 ∧ ∀ l, E.Opt l ↔ l = E.mstar := by
  intro E
  have hE : E.Hyp := ⟨by norm_num [E], by norm_num [E], by norm_num [E], by norm_num [E], by norm_num [E],
    by norm_num [E], h0, h1⟩
  have hA : E.A1 := ⟨by norm_num [A1benefit, E], by unfold A1budget; simp only [E]; nlinarith⟩
  have hK : 0 < E.K := by norm_num [K, E]
  have h5 : E.cond5 := by
    unfold cond5 T S; simp only [K, D, E]
    rw [div_lt_iff₀ (by nlinarith)]
    nlinarith
  exact ⟨hE, hA, hK, h5, opt_iff_mstar hE hA h5⟩

theorem printed_prop1_fails :
    let E : Econ := ⟨1 / 2, 11 / 6, 1, 1, 1 / 4, 1 / 2⟩
    E.Hyp ∧ E.A1 ∧ E.cond4 ∧ ¬ E.cond5printed ∧ E.mstar = 5 / 6 ∧ E.P 1 < E.P E.mstar ∧
      ∀ l, E.Opt l ↔ l = E.mstar := by
  intro E
  have hE : E.Hyp := ⟨by norm_num [E], by norm_num [E], by norm_num [E], by norm_num [E], by norm_num [E],
    by norm_num [E], by norm_num [E], by norm_num [E]⟩
  have hA : E.A1 := ⟨by norm_num [A1benefit, E], by norm_num [A1budget, E]⟩
  have hK : 0 < E.K := by norm_num [K, E]
  have h5 : E.cond5 := by norm_num [cond5, T, S, K, D, E]
  have h4 : E.cond4 := by norm_num [cond4, E]
  refine ⟨hE, hA, h4, by norm_num [cond5printed, Tprinted, S, D, E], ?_, ?_, opt_iff_mstar hE hA h5⟩
  · norm_num [mstar, Econ.r, D, E, min_def]
  · rw [P_one_of_pos hE hK, P_mstar hE hA, P1_mstar_of_pos hE hK]
    unfold cond5 at h5; linarith

theorem printed_P1_mstar_wrong :
    let E : Econ := ⟨1 / 2, 11 / 6, 1, 1, 1 / 4, 1 / 2⟩
    E.P1 E.mstar ≠ E.w + E.S - E.lam * E.w * max (E.b * (1 - E.m) + E.w * E.m - E.c) 0 / E.D := by
  intro E
  have hm : E.mstar = 5 / 6 := by norm_num [mstar, Econ.r, D, E, min_def]
  rw [hm]; norm_num [P1, S, D, E, max_def]

theorem prop1_needs_budget :
    let E : Econ := ⟨1 / 2, 10, 1, 1, 1, 1 / 2⟩
    E.Hyp ∧ E.A1benefit ∧ ¬ E.A1budget ∧ E.cond4 ∧ E.cond5 ∧ E.mstar = 1 / 3 ∧ E.P E.mstar < E.P 1 := by
  intro E
  have hm : E.mstar = 1 / 3 := by norm_num [mstar, Econ.r, D, E, min_def]
  refine ⟨⟨by norm_num [E], by norm_num [E], by norm_num [E], by norm_num [E], by norm_num [E], by norm_num [E],
    by norm_num [E], by norm_num [E]⟩, by norm_num [A1benefit, E], by norm_num [A1budget, E],
    by norm_num [cond4, E], by norm_num [cond5, T, S, K, D, E], hm, ?_⟩
  rw [hm]
  have h1 : ¬ E.BC (1 / 3) := by norm_num [BC, E, min_def, max_def]
  have h2 : ¬ E.BC 1 := by norm_num [BC, E, min_def, max_def]
  unfold P; rw [ite_eq_right h1, ite_eq_right h2]; norm_num [P0, E]

theorem IC_fails_below :
    let E : Econ := ⟨1 / 2, 3, 1, 1, 1 / 2, 1 / 2⟩
    E.Hyp ∧ E.A1 ∧ E.BC (1 / 10) ∧ ¬ E.IC (1 / 10) := by
  intro E
  refine ⟨⟨by norm_num [E], by norm_num [E], by norm_num [E], by norm_num [E], by norm_num [E], by norm_num [E],
    by norm_num [E], by norm_num [E]⟩, ⟨by norm_num [A1benefit, E], by norm_num [A1budget, E]⟩,
    by norm_num [BC, E, min_def, max_def], by norm_num [IC, E, min_def, max_def]⟩

open Classical in

noncomputable def W (E : Econ) (φ : ℝ → ℝ) (l : ℝ) : ℝ := if E.BC l ∧ E.IC l then E.value1 φ l else E.value0 φ l

def Superior (E : Econ) (l' l : ℝ) : Prop :=
  (∀ φ, Chooser φ → E.W φ l ≤ E.W φ l') ∧ ∃ φ, Chooser φ ∧ E.W φ l < E.W φ l'

def Justified (E : Econ) (l : ℝ) : Prop := l ∈ Set.Ioc (0 : ℝ) 1 ∧ ∀ l' ∈ Set.Ioc (0 : ℝ) 1, ¬ E.Superior l' l

theorem W_id (hm : 0 < E.m) {l : ℝ} (hl : 0 < l) : E.W id l = E.Ptrue l := by
  unfold W Ptrue; split_ifs
  · exact value1_id hm hl
  · exact value0_id hm hl

theorem val_le (h : E.Hyp) {φ : ℝ → ℝ} (hφ : Chooser φ) {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (f : Pos → ℝ) :
    E.val φ l f ≤ φ (E.val id l f) := by
  unfold val
  have := hφ.2.le_map_sum (t := Finset.univ) (w := E.chance l) (p := f)
    (fun i _ => chance_nonneg h hl0 hl1 i) (chance_sum l) (fun i _ => Set.mem_univ _)
  simpa [smul_eq_mul] using this

theorem value1_of_ge {l : ℝ} (hl : E.m ≤ l) (φ : ℝ → ℝ) :
    E.value1 φ l = E.m * φ (E.pi1 l) + (l - E.m) * φ E.w + (1 - l) * φ (-E.b) := by
  unfold value1 val; rw [sum_pos]; simp only [chance, pay1]
  rw [min_eq_left hl, max_eq_left (sub_nonneg.2 hl), max_eq_right (by linarith : E.m - l ≤ 0), max_eq_right hl]
  ring

theorem value1_of_le {l : ℝ} (hl : l ≤ E.m) (φ : ℝ → ℝ) :
    E.value1 φ l = l * φ (E.pi1 l) + (E.m - l) * φ E.B + (1 - E.m) * φ (-E.b) := by
  unfold value1 val; rw [sum_pos]; simp only [chance, pay1]
  rw [min_eq_right hl, max_eq_right (by linarith : l - E.m ≤ 0), max_eq_left (by linarith : 0 ≤ E.m - l),
    max_eq_left hl]
  ring

theorem value0_one (h : E.Hyp) (φ : ℝ → ℝ) : E.value0 φ 1 = φ E.w := by
  unfold value0 val; rw [sum_pos]; simp only [chance, pay0, pi0]
  rw [min_eq_left h.m_le_one, max_eq_left (by linarith [h.m_le_one] : 0 ≤ 1 - E.m),
    max_eq_right (by linarith [h.m_le_one] : E.m - 1 ≤ 0), max_eq_right h.m_le_one]
  simp only [sub_self, zero_mul, zero_div, add_zero]
  ring

theorem pi1_of_ge {l : ℝ} (hl : E.m ≤ l) :
    E.pi1 l = E.w + E.B - ((l - E.m) * E.b + E.c) / E.m + (1 - l) * E.w * (1 - E.lam) / E.m := by
  unfold pi1; rw [min_eq_left hl, max_eq_left (sub_nonneg.2 hl)]

theorem pi1_of_le {l : ℝ} (hl : l ≤ E.m) :
    E.pi1 l = E.w + E.B - E.c / l + (1 - l) * E.w * (1 - E.lam) / l := by
  unfold pi1; rw [min_eq_right hl, max_eq_right (by linarith : l - E.m ≤ 0)]; ring

theorem pi1_ge_w (h : E.Hyp) (hm : 0 < E.m) {l : ℝ} (hl : E.m ≤ l) (hl1 : l ≤ 1) (hIC : E.IC l) :
    E.w ≤ E.pi1 l := by
  rw [pi1_of_ge hl]
  unfold IC at hIC; rw [min_eq_left hl, max_eq_left (sub_nonneg.2 hl)] at hIC
  have e1 : ((l - E.m) * E.b + E.c) / E.m ≤ E.B := by rw [div_le_iff₀ hm]; linarith
  have e2 : 0 ≤ (1 - l) * E.w * (1 - E.lam) / E.m :=
    div_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.2 hl1) h.w_pos.le) (sub_nonneg.2 h.lam_lt_one.le)) hm.le
  linarith

theorem pi1_diff (hm : 0 < E.m) {l l' : ℝ} (hl : E.m ≤ l) (hl' : E.m ≤ l') :
    E.m * (E.pi1 l - E.pi1 l') = (l' - l) * (E.b + E.w * (1 - E.lam)) := by
  rw [pi1_of_ge hl, pi1_of_ge hl']; field_simp; ring

theorem chord {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ Set.univ φ) {x₁ x₂ x₃ x₄ : ℝ} (h12 : x₁ < x₂) (h23 : x₂ ≤ x₃)
    (h34 : x₃ < x₄) : (φ x₄ - φ x₃) * (x₂ - x₁) ≤ (φ x₂ - φ x₁) * (x₄ - x₃) := by
  have key : (φ x₄ - φ x₃) / (x₄ - x₃) ≤ (φ x₂ - φ x₁) / (x₂ - x₁) := by
    rcases h23.lt_or_eq with h23 | rfl
    · exact (hφ.slope_anti_adjacent (Set.mem_univ _) (Set.mem_univ _) h23 h34).trans
        (hφ.slope_anti_adjacent (Set.mem_univ _) (Set.mem_univ _) h12 h23)
    · exact hφ.slope_anti_adjacent (Set.mem_univ _) (Set.mem_univ _) h12 h34
  rwa [div_le_div_iff₀ (sub_pos.2 h34) (sub_pos.2 h12)] at key

theorem value1_mono (h : E.Hyp) (hA : E.A1) {φ : ℝ → ℝ} (hφ : Chooser φ) {l l' : ℝ} (hl : E.m ≤ l)
    (hll' : l ≤ l') (hl'1 : l' ≤ 1) : E.value1 φ l ≤ E.value1 φ l' := by
  have hm := m_pos h hA.1
  rcases hll'.lt_or_eq with hlt | rfl
  swap; · exact le_rfl
  have hml' : E.m ≤ l' := hl.trans hll'
  rw [value1_of_ge hl, value1_of_ge hml']
  have hw : E.w ≤ E.pi1 l' := pi1_ge_w h hm hml' hl'1 (IC_of_ge h hA.1 hml' hl'1)
  have hdiff := pi1_diff hm hl hml'
  have hq : 0 < E.b + E.w * (1 - E.lam) := by
    have := mul_pos h.w_pos (sub_pos.2 h.lam_lt_one); linarith [h.b_pos]
  have hpos : 0 < (l' - l) * (E.b + E.w * (1 - E.lam)) := mul_pos (sub_pos.2 hlt) hq
  have h34 : E.pi1 l' < E.pi1 l := by
    by_contra hc; push Not at hc
    have := mul_nonpos_of_nonneg_of_nonpos hm.le (sub_nonpos.2 hc)
    linarith
  have hb : -E.b < E.w := by linarith [h.b_pos, h.w_pos]
  have hc := chord hφ.2 hb hw h34
  have hmono : 0 ≤ φ E.w - φ (-E.b) := sub_nonneg.2 (hφ.1 hb.le)
  have hwb : 0 < E.w + E.b := by linarith [h.b_pos, h.w_pos]
  have e1 := mul_le_mul_of_nonneg_left hc hm.le
  have e2 : (φ E.w - φ (-E.b)) * ((l' - l) * (E.b + E.w * (1 - E.lam))) ≤
      (φ E.w - φ (-E.b)) * ((l' - l) * (E.w + E.b)) := by
    apply mul_le_mul_of_nonneg_left _ hmono
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.2 hll')
    nlinarith [h.lam_pos, h.w_pos]
  have e3 : E.m * ((φ E.w - φ (-E.b)) * (E.pi1 l - E.pi1 l')) =
      (φ E.w - φ (-E.b)) * ((l' - l) * (E.b + E.w * (1 - E.lam))) := by
    rw [← hdiff]; ring
  have e4 : E.m * (φ (E.pi1 l) - φ (E.pi1 l')) * (E.w + E.b) ≤
      (l' - l) * (φ E.w - φ (-E.b)) * (E.w + E.b) := by
    have : E.m * ((φ (E.pi1 l) - φ (E.pi1 l')) * (E.w - -E.b)) =
        E.m * (φ (E.pi1 l) - φ (E.pi1 l')) * (E.w + E.b) := by ring
    have : (φ E.w - φ (-E.b)) * ((l' - l) * (E.w + E.b)) = (l' - l) * (φ E.w - φ (-E.b)) * (E.w + E.b) := by ring
    linarith
  have h3 := le_of_mul_le_mul_right e4 hwb
  linarith

theorem value1_le_m (h : E.Hyp) (hA : E.A1) {φ : ℝ → ℝ} (hφ : Chooser φ) {l : ℝ} (hl0 : 0 < l) (hlm : l ≤ E.m) :
    E.value1 φ l ≤ E.value1 φ E.m := by
  have hm := m_pos h hA.1
  rw [value1_of_le hlm, value1_of_ge le_rfl]
  have ha : 0 ≤ l / E.m := div_nonneg hl0.le hm.le
  have hb : 0 ≤ (E.m - l) / E.m := div_nonneg (sub_nonneg.2 hlm) hm.le
  have hab : l / E.m + (E.m - l) / E.m = 1 := by field_simp; ring
  have hcc := hφ.2.2 (Set.mem_univ (E.pi1 l)) (Set.mem_univ E.B) ha hb hab
  simp only [smul_eq_mul] at hcc
  have hmean : l / E.m * E.pi1 l + (E.m - l) / E.m * E.B =
      E.pi1 E.m - E.lam * (E.m - l) * E.w / E.m := by
    rw [pi1_of_le hlm, pi1_of_ge (le_refl E.m)]; field_simp; ring
  have hle : l / E.m * E.pi1 l + (E.m - l) / E.m * E.B ≤ E.pi1 E.m := by
    rw [hmean]
    have := div_nonneg (mul_nonneg (mul_nonneg h.lam_pos.le (sub_nonneg.2 hlm)) h.w_pos.le) hm.le
    linarith
  have hφm := hcc.trans (hφ.1 hle)
  have e : E.m * (l / E.m * φ (E.pi1 l) + (E.m - l) / E.m * φ E.B) = l * φ (E.pi1 l) + (E.m - l) * φ E.B := by
    field_simp
  have := mul_le_mul_of_nonneg_left hφm hm.le
  rw [e] at this
  linarith

theorem good_rejected (h : E.Hyp) (hA : E.A1) {l : ℝ} (hl : l ∈ Set.Ioc (0 : ℝ) 1) (hg : E.BC l ∧ E.IC l)
    (hne : l ≠ E.mstar) : E.Superior E.mstar l := by
  have hm := m_pos h hA.1
  have hlr : l ≤ E.mstar := le_min (BC_le_r h hA.2 hg.1) hl.2
  have hlt : l < E.mstar := lt_of_le_of_ne hlr hne
  have hgs : E.BC E.mstar ∧ E.IC E.mstar := ⟨BC_mstar h hA.2, IC_mstar h hA⟩
  have hW : ∀ φ, E.W φ l = E.value1 φ l := fun φ => ite_eq_left hg
  have hWs : ∀ φ, E.W φ E.mstar = E.value1 φ E.mstar := fun φ => ite_eq_left hgs
  refine ⟨fun φ hφ => ?_, id, chooser_id, ?_⟩
  · rw [hW, hWs]
    rcases le_or_gt E.m l with hml | hlm
    · exact value1_mono h hA hφ hml hlr mstar_le_one
    · exact (value1_le_m h hA hφ hl.1 hlm.le).trans
        (value1_mono h hA hφ le_rfl (m_le_mstar h hA.2) mstar_le_one)
  · rw [hW, hWs, value1_id hm hl.1, value1_id hm (mstar_pos h hA)]; exact P1_lt h hlt

theorem w_le_W_one (h : E.Hyp) (hA : E.A1) {φ : ℝ → ℝ} (hφ : Chooser φ) : φ E.w ≤ E.W φ 1 := by
  unfold W; split_ifs with hg
  · rw [value1_of_ge h.m_le_one]
    have hpi := pi1_ge_w h (m_pos h hA.1) h.m_le_one le_rfl hg.2
    have := mul_le_mul_of_nonneg_left (hφ.1 hpi) h.m_nonneg
    simp only [sub_self, zero_mul, add_zero]
    linarith
  · rw [value0_one h]

theorem nogood_rejected (h : E.Hyp) (hA : E.A1) {l : ℝ} (hl : l ∈ Set.Ioc (0 : ℝ) 1) (hg : ¬ (E.BC l ∧ E.IC l))
    (hl1 : l < 1) : E.Superior 1 l := by
  have hm := m_pos h hA.1
  have hW : ∀ φ, E.W φ l = E.value0 φ l := fun φ => ite_eq_right hg
  refine ⟨fun φ hφ => ?_, id, chooser_id, ?_⟩
  · rw [hW]
    calc E.value0 φ l ≤ φ (E.value0 id l) := val_le h hφ hl.1.le hl.2 _
      _ ≤ φ E.w := hφ.1 (by rw [value0_id hm hl.1]; exact (P0_lt_w h hl1).le)
      _ ≤ E.W φ 1 := w_le_W_one h hA hφ
  · rw [hW, value0_id hm hl.1]
    exact (P0_lt_w h hl1).trans_le (w_le_W_one h hA chooser_id)

theorem cautious_lt (h : E.Hyp) {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hmax : max E.m l < 1) {k : ℝ} (f : Pos → ℝ)
    (hf : f .harmOut < k) : E.val (fun x => min x k) l f < k := by
  unfold val; rw [sum_pos]
  have hs := chance_sum (E := E) l; rw [sum_pos] at hs
  have c1 := chance_nonneg h hl0 hl1 .fortIn
  have c2 := chance_nonneg h hl0 hl1 .harmIn
  have c3 := chance_nonneg h hl0 hl1 .fortOut
  have c4 : 0 < E.chance l .harmOut := by simp only [chance]; linarith
  have e1 := mul_le_mul_of_nonneg_left (min_le_right (f .fortIn) k) c1
  have e2 := mul_le_mul_of_nonneg_left (min_le_right (f .harmIn) k) c2
  have e3 := mul_le_mul_of_nonneg_left (min_le_right (f .fortOut) k) c3
  have e4 : E.chance l .harmOut * min (f .harmOut) k < E.chance l .harmOut * k := by
    rw [min_eq_left hf.le]; exact mul_lt_mul_of_pos_left hf c4
  have hk : (E.chance l .fortIn + E.chance l .harmIn + E.chance l .fortOut + E.chance l .harmOut) * k = k := by
    rw [hs, one_mul]
  linarith

theorem justified_of_unique (E : Econ) {φ₀ : ℝ → ℝ} (hφ₀ : Chooser φ₀) {l : ℝ} (hl : l ∈ Set.Ioc (0 : ℝ) 1)
    (hs : ∀ l' ∈ Set.Ioc (0 : ℝ) 1, l' ≠ l → E.W φ₀ l' < E.W φ₀ l) : E.Justified l := by
  refine ⟨hl, fun l' hl' hsup => ?_⟩
  rcases eq_or_ne l' l with rfl | hne
  · obtain ⟨φ, -, hφ⟩ := hsup.2; exact lt_irrefl _ hφ
  · exact absurd (hsup.1 φ₀ hφ₀) (not_le.2 (hs l' hl' hne))

theorem justified_of_unique_opt (h : E.Hyp) (hA : E.A1) {l : ℝ} (hu : ∀ l', E.Opt l' ↔ l' = l) : E.Justified l := by
  have hm := m_pos h hA.1
  have hl : E.Opt l := (hu l).2 rfl
  have hlT : E.OptT l := (optT_iff_opt h hA).2 hl
  refine justified_of_unique E chooser_id hl.1 fun l' hl' hne => ?_
  rw [W_id hm hl'.1, W_id hm hl.1.1]
  by_contra hle; push Not at hle
  have : E.OptT l' := ⟨hl', fun l'' hl'' => (hlT.2 l'' hl'').trans hle⟩
  exact hne ((hu l').1 ((optT_iff_opt h hA).1 this))

theorem W_one_of_pos (h : E.Hyp) (hK : 0 < E.K) (φ : ℝ → ℝ) : E.W φ 1 = φ E.w := by
  unfold W; rw [ite_eq_right (fun hg => (not_le.2 hK) ((BC_one_iff h).1 hg.1)), value0_one h]

theorem W_mstar (h : E.Hyp) (hA : E.A1) (φ : ℝ → ℝ) : E.W φ E.mstar = E.value1 φ E.mstar :=
  ite_eq_left ⟨BC_mstar h hA.2, IC_mstar h hA⟩

theorem unanimity_justified (h : E.Hyp) (hA : E.A1) : E.Justified 1 := by
  rcases le_or_gt E.K 0 with hK | hK
  · apply justified_of_unique_opt h hA
    intro l; rw [opt_iff h hA]; constructor
    · rintro (⟨hK', -, -⟩ | ⟨-, hl⟩)
      · exact absurd hK' (not_lt.2 hK)
      · exact hl
    · rintro rfl; exact Or.inr ⟨Or.inl hK, rfl⟩
  · apply justified_of_unique E (chooser_min E.w) ⟨one_pos, le_rfl⟩
    intro l' hl' hne
    have hl1 : l' < 1 := lt_of_le_of_ne hl'.2 hne
    have hm1 : E.m < 1 := (m_le_r h hA.2).trans_lt (r_lt_one h hK)
    have hmax : max E.m l' < 1 := max_lt hm1 hl1
    rw [W_one_of_pos h hK, min_self]
    unfold W; split_ifs
    · exact cautious_lt h hl'.1.le hl'.2 hmax _ (by simp only [pay1]; linarith [h.b_pos, h.w_pos])
    · exact cautious_lt h hl'.1.le hl'.2 hmax _ (by simp only [pay0]; exact h.w_pos)

theorem all_weakly_prefer_unanimity (h : E.Hyp) (hA : E.A1) (hK : 0 < E.K) (h5 : E.S ≤ E.T) {φ : ℝ → ℝ}
    (hφ : Chooser φ) : E.W φ E.mstar ≤ E.W φ 1 := by
  have hm := m_pos h hA.1
  rw [W_mstar h hA, W_one_of_pos h hK]
  calc E.value1 φ E.mstar ≤ φ (E.value1 id E.mstar) := val_le h hφ (mstar_pos h hA).le mstar_le_one _
    _ ≤ φ E.w := hφ.1 (by rw [value1_id hm (mstar_pos h hA), P1_mstar_of_pos h hK]; linarith)

theorem cautious_prefers_unanimity (h : E.Hyp) (hA : E.A1) (hK : 0 < E.K) {k : ℝ} (hk1 : -E.b < k)
    (hk2 : k ≤ E.w) : E.W (fun x => min x k) E.mstar < E.W (fun x => min x k) 1 := by
  rw [W_one_of_pos h hK, min_eq_right hk2, W_mstar h hA]
  have hmax : max E.m E.mstar < 1 := by
    rw [max_eq_right (m_le_mstar h hA.2)]; exact (mstar_lt_one_iff h).2 hK
  exact cautious_lt h (mstar_pos h hA).le mstar_le_one hmax _ (by simp only [pay1]; exact hk1)

theorem utilitarian_prefers_mstar_iff (h : E.Hyp) (hA : E.A1) (hK : 0 < E.K) :
    E.W id 1 < E.W id E.mstar ↔ E.cond5 := by
  have hm := m_pos h hA.1
  rw [W_one_of_pos h hK, W_mstar h hA, value1_id hm (mstar_pos h hA), P1_mstar_of_pos h hK]
  unfold cond5; simp only [id]; constructor <;> intro hh <;> linarith

theorem all_weakly_prefer_unanimity_iff (h : E.Hyp) (hA : E.A1) (hK : 0 < E.K) :
    (∀ φ, Chooser φ → E.W φ E.mstar ≤ E.W φ 1) ↔ ¬ E.cond5 := by
  constructor
  · intro hall h5
    exact absurd (hall id chooser_id) (not_le.2 ((utilitarian_prefers_mstar_iff h hA hK).2 h5))
  · intro h5 φ hφ
    exact all_weakly_prefer_unanimity h hA hK (not_lt.1 h5) hφ

theorem not_all_prefer_mstar (h : E.Hyp) (hA : E.A1) (hK : 0 < E.K) :
    ¬ ∀ φ, Chooser φ → E.W φ 1 ≤ E.W φ E.mstar := fun hall =>
  absurd (hall _ (chooser_min E.w))
    (not_le.2 (cautious_prefers_unanimity h hA hK (by linarith [h.b_pos, h.w_pos]) le_rfl))

theorem mstar_not_superior (h : E.Hyp) (hA : E.A1) : ¬ E.Superior E.mstar 1 :=
  (unanimity_justified h hA).2 _ (mstar_mem h hA)

theorem mstar_rejected (h : E.Hyp) (hA : E.A1) (hK : 0 < E.K) (h5 : E.S ≤ E.T) : E.Superior 1 E.mstar :=
  ⟨fun _ hφ => all_weakly_prefer_unanimity h hA hK h5 hφ, _, chooser_min E.w,
    cautious_prefers_unanimity h hA hK (by linarith [h.b_pos, h.w_pos]) le_rfl⟩

theorem mstar_justified (h : E.Hyp) (hA : E.A1) (h5 : E.cond5) : E.Justified E.mstar := by
  apply justified_of_unique_opt h hA
  exact opt_iff_mstar h hA h5

theorem justified_iff (h : E.Hyp) (hA : E.A1) {l : ℝ} :
    E.Justified l ↔ l = 1 ∨ (0 < E.K ∧ E.cond5 ∧ l = E.mstar) := by
  constructor
  · rintro ⟨hl, hns⟩
    by_contra hc; push Not at hc
    obtain ⟨hl1, hc2⟩ := hc
    have hl1' : l < 1 := lt_of_le_of_ne hl.2 hl1
    by_cases hg : E.BC l ∧ E.IC l
    · by_cases hne : l = E.mstar
      · subst hne
        have hK : 0 < E.K := (mstar_lt_one_iff h).1 hl1'
        have h5 : ¬ E.cond5 := fun h5 => hc2 hK h5 rfl
        exact hns 1 ⟨one_pos, le_rfl⟩ (mstar_rejected h hA hK (not_lt.1 h5))
      · exact hns _ (mstar_mem h hA) (good_rejected h hA hl hg hne)
    · exact hns 1 ⟨one_pos, le_rfl⟩ (nogood_rejected h hA hl hg hl1')
  · rintro (rfl | ⟨hK, h5, rfl⟩)
    · exact unanimity_justified h hA
    · exact mstar_justified h hA h5

end Econ

end Lex.AghionBolton
