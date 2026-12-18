import Lex.CostlyTwoGroup
import Lex.Axioms

namespace Lex.CostlyTwoGroupOrder

open CostlyTwoGroup MinCascade

def shift (lam s x y : ℝ) : ℝ × ℝ := (x + min s (lam * s), y - max (lam * s) s)

def guar (p : ℝ × ℝ) : ℝ := min p.1 p.2

noncomputable def eqLevel (lam x y : ℝ) : ℝ := (max x y + lam * min x y) / (1 + lam)

noncomputable def eqShift (lam x y : ℝ) : ℝ := (y - x) / (1 + lam)

section Guar

variable {lam : ℝ}

theorem shift_of_nonneg (hl : 1 < lam) {s : ℝ} (hs : 0 ≤ s) (x y : ℝ) :
    shift lam s x y = (x + s, y - lam * s) := by
  have h : s ≤ lam * s := by nlinarith
  simp only [shift, min_eq_left h, max_eq_left h]

theorem shift_of_nonpos (hl : 1 < lam) {s : ℝ} (hs : s ≤ 0) (x y : ℝ) :
    shift lam s x y = (x + lam * s, y - s) := by
  have h : lam * s ≤ s := by nlinarith
  simp only [shift, min_eq_right h, max_eq_right h]

theorem eqLevel_mul (hl : 1 < lam) (x y : ℝ) :
    (1 + lam) * eqLevel lam x y = max x y + lam * min x y := by
  have h : (1 : ℝ) + lam ≠ 0 := by linarith
  unfold eqLevel
  field_simp

theorem eqShift_mul (hl : 1 < lam) (x y : ℝ) : (1 + lam) * eqShift lam x y = y - x := by
  have h : (1 : ℝ) + lam ≠ 0 := by linarith
  unfold eqShift
  field_simp

theorem guar_shift_le (hl : 1 < lam) (s x y : ℝ) : guar (shift lam s x y) ≤ eqLevel lam x y := by
  have hE := eqLevel_mul hl x y
  have h1 : (0 : ℝ) < 1 + lam := by linarith
  unfold guar
  rcases le_total 0 s with hs | hs
  · rw [shift_of_nonneg hl hs]
    simp only
    have a1 := min_le_left (x + s) (y - lam * s)
    have a2 := min_le_right (x + s) (y - lam * s)
    rcases le_total x y with hp | hp
    · rw [max_eq_right hp, min_eq_left hp] at hE
      have b1 : lam * min (x + s) (y - lam * s) ≤ lam * (x + s) := mul_le_mul_of_nonneg_left a1 (by linarith)
      have : (1 + lam) * min (x + s) (y - lam * s) ≤ (1 + lam) * eqLevel lam x y := by nlinarith
      exact le_of_mul_le_mul_left this h1
    · rw [max_eq_left hp, min_eq_right hp] at hE
      have : (1 + lam) * y ≤ (1 + lam) * eqLevel lam x y := by nlinarith
      have hy := le_of_mul_le_mul_left this h1
      have : lam * s ≥ 0 := by nlinarith
      linarith
  · rw [shift_of_nonpos hl hs]
    simp only
    have a1 := min_le_left (x + lam * s) (y - s)
    have a2 := min_le_right (x + lam * s) (y - s)
    rcases le_total x y with hp | hp
    · rw [max_eq_right hp, min_eq_left hp] at hE
      have : (1 + lam) * x ≤ (1 + lam) * eqLevel lam x y := by nlinarith
      have hx := le_of_mul_le_mul_left this h1
      have : lam * s ≤ 0 := by nlinarith
      linarith
    · rw [max_eq_left hp, min_eq_right hp] at hE
      have b2 : lam * min (x + lam * s) (y - s) ≤ lam * (y - s) := mul_le_mul_of_nonneg_left a2 (by linarith)
      have : (1 + lam) * min (x + lam * s) (y - s) ≤ (1 + lam) * eqLevel lam x y := by nlinarith
      exact le_of_mul_le_mul_left this h1

theorem eq_of_le_guar (hl : 1 < lam) {s x y : ℝ} (h : eqLevel lam x y ≤ guar (shift lam s x y)) :
    s = eqShift lam x y := by
  have hE := eqLevel_mul hl x y
  have hS := eqShift_mul hl x y
  have h1 : (0 : ℝ) < 1 + lam := by linarith
  unfold guar at h
  rcases le_total 0 s with hs | hs
  · rw [shift_of_nonneg hl hs] at h
    simp only [le_min_iff] at h
    obtain ⟨ha, hb⟩ := h
    rcases le_total x y with hp | hp
    · rw [max_eq_right hp, min_eq_left hp] at hE
      have c1 : (1 + lam) * eqShift lam x y ≤ (1 + lam) * s := by
        nlinarith [mul_le_mul_of_nonneg_left ha h1.le]
      have c2 : lam * ((1 + lam) * s) ≤ lam * ((1 + lam) * eqShift lam x y) := by
        nlinarith [mul_le_mul_of_nonneg_left hb h1.le]
      have c2' : (1 + lam) * s ≤ (1 + lam) * eqShift lam x y := le_of_mul_le_mul_left c2 (by linarith)
      exact le_antisymm (le_of_mul_le_mul_left c2' h1) (le_of_mul_le_mul_left c1 h1)
    · rw [max_eq_left hp, min_eq_right hp] at hE

      have hy : (1 + lam) * y ≤ (1 + lam) * eqLevel lam x y := by nlinarith
      have hy' := le_of_mul_le_mul_left hy h1
      have hs0 : s = 0 := by nlinarith
      subst hs0
      have hxy : x = y := by nlinarith [mul_le_mul_of_nonneg_left hb h1.le]
      have : (1 + lam) * eqShift lam x y = 0 := by rw [hS, hxy]; ring
      have h0 : eqShift lam x y = 0 := by
        rcases mul_eq_zero.1 this with h | h
        · linarith
        · exact h
      rw [h0]
  · rw [shift_of_nonpos hl hs] at h
    simp only [le_min_iff] at h
    obtain ⟨ha, hb⟩ := h
    rcases le_total x y with hp | hp
    · rw [max_eq_right hp, min_eq_left hp] at hE
      have hx : (1 + lam) * x ≤ (1 + lam) * eqLevel lam x y := by nlinarith
      have hx' := le_of_mul_le_mul_left hx h1
      have hs0 : s = 0 := by nlinarith
      subst hs0
      have hxy : x = y := by nlinarith [mul_le_mul_of_nonneg_left ha h1.le]
      have : (1 + lam) * eqShift lam x y = 0 := by rw [hS, hxy]; ring
      have h0 : eqShift lam x y = 0 := by
        rcases mul_eq_zero.1 this with h | h
        · linarith
        · exact h
      rw [h0]
    · rw [max_eq_left hp, min_eq_right hp] at hE
      have c1 : (1 + lam) * s ≤ (1 + lam) * eqShift lam x y := by
        nlinarith [mul_le_mul_of_nonneg_left hb h1.le]
      have c2 : lam * ((1 + lam) * eqShift lam x y) ≤ lam * ((1 + lam) * s) := by
        nlinarith [mul_le_mul_of_nonneg_left ha h1.le]
      have c2' : (1 + lam) * eqShift lam x y ≤ (1 + lam) * s := le_of_mul_le_mul_left c2 (by linarith)
      exact le_antisymm (le_of_mul_le_mul_left c1 h1) (le_of_mul_le_mul_left c2' h1)

theorem shift_eqShift (hl : 1 < lam) (x y : ℝ) :
    shift lam (eqShift lam x y) x y = (eqLevel lam x y, eqLevel lam x y) := by
  have h1 : (1 : ℝ) + lam ≠ 0 := by linarith
  have h1' : (0 : ℝ) < 1 + lam := by linarith
  rcases le_total x y with hp | hp
  · have hs : 0 ≤ eqShift lam x y := by unfold eqShift; exact div_nonneg (by linarith) h1'.le
    rw [shift_of_nonneg hl hs]
    unfold eqLevel eqShift
    rw [max_eq_right hp, min_eq_left hp]
    rw [Prod.mk.injEq]
    constructor <;> field_simp <;> ring
  · have hs : eqShift lam x y ≤ 0 := by unfold eqShift; exact div_nonpos_of_nonpos_of_nonneg (by linarith) h1'.le
    rw [shift_of_nonpos hl hs]
    unfold eqLevel eqShift
    rw [max_eq_left hp, min_eq_right hp]
    rw [Prod.mk.injEq]
    constructor <;> field_simp <;> ring

theorem total_shift_le (hl : 1 < lam) (s x y : ℝ) : (shift lam s x y).1 + (shift lam s x y).2 ≤ x + y := by
  rcases le_total 0 s with hs | hs
  · rw [shift_of_nonneg hl hs]; simp only; nlinarith
  · rw [shift_of_nonpos hl hs]; simp only; nlinarith

theorem total_shift_lt (hl : 1 < lam) {s : ℝ} (hs0 : s ≠ 0) (x y : ℝ) :
    (shift lam s x y).1 + (shift lam s x y).2 < x + y := by
  rcases lt_or_gt_of_ne hs0 with hs | hs
  · rw [shift_of_nonpos hl hs.le]; simp only; nlinarith
  · rw [shift_of_nonneg hl hs.le]; simp only; nlinarith

end Guar

section Compare

variable (u v G L lam : ℝ)

noncomputable def gF : ℝ := eqLevel lam u v

noncomputable def gR : ℝ := eqLevel lam (u + G) (v - L)

variable {u v G L lam}

theorem gR_sub_gF (hl : 1 < lam) :
    (1 + lam) * (gR u v G L lam - gF u v lam) = (G - L) + (lam - 1) * (min (u + G) (v - L) - min u v) := by
  have hR := eqLevel_mul hl (u + G) (v - L)
  have hF := eqLevel_mul hl u v
  have h1 := min_add_max (u + G) (v - L)
  have h2 := min_add_max u v
  unfold gR gF
  linear_combination hR - hF + h1 - h2

theorem gF_lt_gR_iff (hl : 1 < lam) :
    gF u v lam < gR u v G L lam ↔ 0 < (G - L) + (lam - 1) * (min (u + G) (v - L) - min u v) := by
  rw [← gR_sub_gF hl]
  have h1 : (0 : ℝ) < 1 + lam := by linarith
  constructor
  · intro h; exact mul_pos h1 (by linarith)
  · intro h; by_contra hc; have hc' := not_lt.1 hc; nlinarith

theorem first_iff (hl : 1 < lam) (hG : 0 < G) (hL : 0 < L) (hvu : v ≤ u) :
    gF u v lam < gR u v G L lam ↔ lam * L < G := by
  rw [gF_lt_gR_iff hl, min_eq_right hvu, min_eq_right (by linarith : v - L ≤ u + G)]
  constructor <;> intro h <;> nlinarith

theorem middle_iff (hl : 1 < lam) (huv : u < v) (hmid : v - L ≤ u + G) :
    gF u v lam < gR u v G L lam ↔ (lam - 1) * (u - v + L) < G - L := by
  rw [gF_lt_gR_iff hl, min_eq_left huv.le, min_eq_right hmid]
  constructor <;> intro h <;> nlinarith

theorem third_iff (hl : 1 < lam) (h3 : u + G < v - L) (hG : 0 ≤ G) (hL : 0 ≤ L) :
    gF u v lam < gR u v G L lam ↔ L < lam * G := by
  rw [gF_lt_gR_iff hl, min_eq_left (by linarith : u ≤ v), min_eq_left h3.le]
  constructor <;> intro h <;> nlinarith

theorem gR_lt_gF_iff (hl : 1 < lam) :
    gR u v G L lam < gF u v lam ↔ (G - L) + (lam - 1) * (min (u + G) (v - L) - min u v) < 0 := by
  rw [← gR_sub_gF hl]
  have h1 : (0 : ℝ) < 1 + lam := by linarith
  constructor
  · intro h; nlinarith
  · intro h; by_contra hc; have hc' := not_lt.1 hc; nlinarith

theorem record_witness : gF 0 1 (11 / 4) = 4 / 15 ∧ gR 0 1 7 3 (11 / 4) = 2 / 5 := by
  constructor
  · unfold gF eqLevel
    rw [max_eq_right (by norm_num : (0 : ℝ) ≤ 1), min_eq_left (by norm_num : (0 : ℝ) ≤ 1)]
    norm_num
  · unfold gR eqLevel
    rw [max_eq_left (by norm_num : (1 : ℝ) - 3 ≤ 0 + 7), min_eq_right (by norm_num : (1 : ℝ) - 3 ≤ 0 + 7)]
    norm_num

theorem first_witness : gF 2 0 2 = 2 / 3 ∧ gR 2 0 3 2 2 = 1 / 3 := by
  constructor
  · unfold gF eqLevel
    rw [max_eq_left (by norm_num : (0 : ℝ) ≤ 2), min_eq_right (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  · unfold gR eqLevel
    rw [max_eq_left (by norm_num : (0 : ℝ) - 2 ≤ 2 + 3), min_eq_right (by norm_num : (0 : ℝ) - 2 ≤ 2 + 3)]
    norm_num

end Compare

section Generic

variable {α : Type*}

theorem mem_undom_iff (Ps : List (α → Prop)) (S : Set α) (a : α) :
    a ∈ undom Ps S ↔ a ∈ S ∧ ∀ b ∈ S, ¬ Dom Ps a b := Iff.rfl

theorem undom_eq_singleton (Ps : List (α → Prop)) {S : Set α} {a : α} (ha : a ∈ S)
    (hd : ∀ l ∈ S, l ≠ a → (∀ P ∈ Ps, P l → P a) ∧ ∃ P ∈ Ps, P a ∧ ¬ P l) : undom Ps S = {a} := by
  ext l
  rw [mem_undom_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hl, hnd⟩
    by_contra hne
    exact hnd a ha (hd l hl hne)
  · intro h
    rw [h]
    refine ⟨ha, fun b hb hdom => ?_⟩
    obtain ⟨-, P, hP, hPb, hPa⟩ := hdom
    by_cases hba : b = a
    · subst hba; exact hPa hPb
    · exact hPa ((hd b hb hba).1 P hP hPb)

end Generic

section Model

variable (u v G L lam : ℝ)

abbrev Law := Bool × ℝ

def base : Bool → ℝ × ℝ
  | false => (u, v)
  | true => (u + G, v - L)

def lev (l : Law) : ℝ × ℝ := shift lam l.2 (base u v G L l.1).1 (base u v G L l.1).2

def Jm : Set Law := {l | ∀ m : Law, ¬ CostlyTwoGroup.Beats (lev u v G L lam m) (lev u v G L lam l)}

noncomputable def tstar : ℝ := max (gF u v lam) (gR u v G L lam)

def tests (Suff Rights : Law → Prop) (phi : Prop) : List (Law → Prop) :=
  [Suff, fun l => l.1 = false ∨ phi, Rights, fun l => tstar u v G L lam ≤ guar (lev u v G L lam l)]

noncomputable def Fstar : Law := (false, eqShift lam u v)

noncomputable def Rstar : Law := (true, eqShift lam (u + G) (v - L))

variable {u v G L lam}

theorem eqLevel_base_false : eqLevel lam (base u v G L false).1 (base u v G L false).2 = gF u v lam := rfl

theorem eqLevel_base_true : eqLevel lam (base u v G L true).1 (base u v G L true).2 = gR u v G L lam := rfl

theorem top_le (hl : 1 < lam) (l : Law) : guar (lev u v G L lam l) ≤ tstar u v G L lam := by
  obtain ⟨b, s⟩ := l
  have h := guar_shift_le hl s (base u v G L b).1 (base u v G L b).2
  cases b
  · rw [eqLevel_base_false] at h; exact le_trans h (le_max_left _ _)
  · rw [eqLevel_base_true] at h; exact le_trans h (le_max_right _ _)

theorem lev_Fstar (hl : 1 < lam) : lev u v G L lam (Fstar u v lam) = (gF u v lam, gF u v lam) :=
  shift_eqShift hl u v

theorem lev_Rstar (hl : 1 < lam) : lev u v G L lam (Rstar u v G L lam) = (gR u v G L lam, gR u v G L lam) :=
  shift_eqShift hl (u + G) (v - L)

theorem top_cases (hl : 1 < lam) {l : Law} (h : tstar u v G L lam ≤ guar (lev u v G L lam l)) :
    (l.1 = false ∧ l = Fstar u v lam ∧ gF u v lam = tstar u v G L lam) ∨
      (l.1 = true ∧ l = Rstar u v G L lam ∧ gR u v G L lam = tstar u v G L lam) := by
  obtain ⟨b, s⟩ := l
  have hle := guar_shift_le hl s (base u v G L b).1 (base u v G L b).2
  cases b
  · rw [eqLevel_base_false] at hle
    have h2 : gF u v lam ≤ tstar u v G L lam := le_max_left _ _
    have e : gF u v lam = tstar u v G L lam := le_antisymm h2 (le_trans h hle)
    have hs : s = eqShift lam u v := by
      apply eq_of_le_guar hl
      show gF u v lam ≤ _
      exact le_trans (le_of_eq e) h
    left; exact ⟨rfl, Prod.ext rfl hs, e⟩
  · rw [eqLevel_base_true] at hle
    have h2 : gR u v G L lam ≤ tstar u v G L lam := le_max_right _ _
    have e : gR u v G L lam = tstar u v G L lam := le_antisymm h2 (le_trans h hle)
    have hs : s = eqShift lam (u + G) (v - L) := by
      apply eq_of_le_guar hl
      show gR u v G L lam ≤ _
      exact le_trans (le_of_eq e) h
    right; exact ⟨rfl, Prod.ext rfl hs, e⟩

theorem top_lev (hl : 1 < lam) {l : Law} (h : tstar u v G L lam ≤ guar (lev u v G L lam l)) :
    lev u v G L lam l = (tstar u v G L lam, tstar u v G L lam) := by
  rcases top_cases hl h with ⟨-, rfl, e⟩ | ⟨-, rfl, e⟩
  · rw [lev_Fstar hl, e]
  · rw [lev_Rstar hl, e]

theorem top_mem_J (hl : 1 < lam) {l : Law} (h : tstar u v G L lam ≤ guar (lev u v G L lam l)) :
    l ∈ Jm u v G L lam := by
  show ∀ m : Law, ¬ CostlyTwoGroup.Beats (lev u v G L lam m) (lev u v G L lam l)
  intro m hb
  rw [beats_iff] at hb
  obtain ⟨hm, -, hst⟩ := hb
  have hm' : tstar u v G L lam ≤ guar (lev u v G L lam m) := le_trans h hm
  rw [top_lev hl h, top_lev hl hm'] at hst
  simp at hst

theorem guar_Fstar (hl : 1 < lam) : guar (lev u v G L lam (Fstar u v lam)) = gF u v lam := by
  rw [lev_Fstar hl]; exact min_self _

theorem guar_Rstar (hl : 1 < lam) : guar (lev u v G L lam (Rstar u v G L lam)) = gR u v G L lam := by
  rw [lev_Rstar hl]; exact min_self _

theorem mem_tests {Suff Rights : Law → Prop} {phi : Prop} {P : Law → Prop} :
    P ∈ tests u v G L lam Suff Rights phi ↔
      P = Suff ∨ P = (fun l => l.1 = false ∨ phi) ∨ P = Rights ∨
        P = (fun l => tstar u v G L lam ≤ guar (lev u v G L lam l)) := by
  simp only [tests, List.mem_cons, List.not_mem_nil, or_false]

theorem od_R (hl : 1 < lam) (hlt : gF u v lam < gR u v G L lam) {Suff Rights : Law → Prop} {phi : Prop}
    (hphi : phi) (hS : ∀ a ∈ Jm u v G L lam, ∀ b ∈ Jm u v G L lam, (Suff a ↔ Suff b))
    (hRt : ∀ a ∈ Jm u v G L lam, ∀ b ∈ Jm u v G L lam, (Rights a ↔ Rights b)) :
    undom (tests u v G L lam Suff Rights phi) (Jm u v G L lam) = {Rstar u v G L lam} := by
  have ht : tstar u v G L lam = gR u v G L lam := max_eq_right hlt.le
  have hM : tstar u v G L lam ≤ guar (lev u v G L lam (Rstar u v G L lam)) := by
    rw [guar_Rstar hl]; exact le_of_eq ht
  have hMJ := top_mem_J hl hM
  refine undom_eq_singleton _ hMJ fun l hl' hne => ⟨fun P hP hPl => ?_, ?_⟩
  · rcases mem_tests.1 hP with rfl | rfl | rfl | rfl
    · exact (hS l hl' _ hMJ).1 hPl
    · exact Or.inr hphi
    · exact (hRt l hl' _ hMJ).1 hPl
    · exact hM
  · refine ⟨_, mem_tests.2 (Or.inr (Or.inr (Or.inr rfl))), hM, fun hfl => hne ?_⟩
    rcases top_cases hl hfl with ⟨-, -, e⟩ | ⟨-, rfl, -⟩
    · rw [ht] at e; exact absurd e (ne_of_lt hlt)
    · rfl

theorem od_F (hl : 1 < lam) (hlt : gR u v G L lam < gF u v lam) {Suff Rights : Law → Prop} {phi : Prop}
    (hS : ∀ a ∈ Jm u v G L lam, ∀ b ∈ Jm u v G L lam, (Suff a ↔ Suff b))
    (hRt : ∀ a ∈ Jm u v G L lam, ∀ b ∈ Jm u v G L lam, (Rights a ↔ Rights b)) :
    undom (tests u v G L lam Suff Rights phi) (Jm u v G L lam) = {Fstar u v lam} := by
  have ht : tstar u v G L lam = gF u v lam := max_eq_left hlt.le
  have hM : tstar u v G L lam ≤ guar (lev u v G L lam (Fstar u v lam)) := by
    rw [guar_Fstar hl]; exact le_of_eq ht
  have hMJ := top_mem_J hl hM
  refine undom_eq_singleton _ hMJ fun l hl' hne => ⟨fun P hP hPl => ?_, ?_⟩
  · rcases mem_tests.1 hP with rfl | rfl | rfl | rfl
    · exact (hS l hl' _ hMJ).1 hPl
    · exact Or.inl rfl
    · exact (hRt l hl' _ hMJ).1 hPl
    · exact hM
  · refine ⟨_, mem_tests.2 (Or.inr (Or.inr (Or.inr rfl))), hM, fun hfl => hne ?_⟩
    rcases top_cases hl hfl with ⟨-, rfl, -⟩ | ⟨-, -, e⟩
    · rfl
    · rw [ht] at e; exact absurd e (ne_of_lt hlt)

theorem od_some_F (hl : 1 < lam) (hGL : G < L) {Suff Rights : Law → Prop} {phi : Prop} (hphi : ¬ phi)
    (hS : ∀ a ∈ Jm u v G L lam, ∀ b ∈ Jm u v G L lam, (Suff a ↔ Suff b))
    (hRt : ∀ a ∈ Jm u v G L lam, ∀ b ∈ Jm u v G L lam, (Rights a ↔ Rights b)) :
    ∃ l ∈ undom (tests u v G L lam Suff Rights phi) (Jm u v G L lam), l.1 = false := by
  rcases le_or_gt (gR u v G L lam) (gF u v lam) with hle | hlt
  · have ht : tstar u v G L lam = gF u v lam := max_eq_left hle
    have hM : tstar u v G L lam ≤ guar (lev u v G L lam (Fstar u v lam)) := by
      rw [guar_Fstar hl]; exact le_of_eq ht
    have hMJ := top_mem_J hl hM
    refine ⟨Fstar u v lam, (mem_undom_iff _ _ _).2 ⟨hMJ, fun b hb hd => ?_⟩, rfl⟩
    obtain ⟨-, P, hP, hPb, hPa⟩ := hd
    rcases mem_tests.1 hP with rfl | rfl | rfl | rfl
    · exact hPa ((hS b hb _ hMJ).1 hPb)
    · exact hPa (Or.inl rfl)
    · exact hPa ((hRt b hb _ hMJ).1 hPb)
    · exact hPa hM
  ·
    have h0J : ((false, 0) : Law) ∈ Jm u v G L lam := by
      show ∀ m : Law, ¬ CostlyTwoGroup.Beats (lev u v G L lam m) (lev u v G L lam (false, 0))
      intro m hb
      rw [beats_iff] at hb
      obtain ⟨-, hs, hst⟩ := hb
      have e0 : lev u v G L lam (false, 0) = (u, v) := by
        simp [lev, base, shift]
      simp only [e0] at hs hst
      obtain ⟨b, s⟩ := m
      cases b
      · by_cases hs0 : s = 0
        · subst hs0; simp [e0] at hst
        · have := total_shift_lt hl hs0 u v
          simp only [lev, base] at hs
          linarith
      · have := total_shift_le hl s (u + G) (v - L)
        simp only [lev, base] at hs
        linarith
    refine ⟨(false, 0), (mem_undom_iff _ _ _).2 ⟨h0J, fun b hb hd => ?_⟩, rfl⟩
    obtain ⟨hall, P, hP, hPb, hPa⟩ := hd
    have hfb : b.1 = false ∨ phi := hall _ (mem_tests.2 (Or.inr (Or.inl rfl))) (Or.inl rfl)
    have hb1 : b.1 = false := hfb.resolve_right hphi
    rcases mem_tests.1 hP with rfl | rfl | rfl | rfl
    · exact hPa ((hS b hb _ h0J).1 hPb)
    · exact hPa (Or.inl rfl)
    · exact hPa ((hRt b hb _ h0J).1 hPb)
    · rcases top_cases hl hPb with ⟨-, -, e⟩ | ⟨h1, -, -⟩
      · have ht : tstar u v G L lam = gR u v G L lam := max_eq_right hlt.le
        rw [ht] at e; exact absurd e (ne_of_lt hlt)
      · rw [hb1] at h1; exact absurd h1 (by decide)

theorem Rstar_mem_iff (hl : 1 < lam) {Suff Rights : Law → Prop} {phi : Prop} (hphi : ¬ phi)
    (hS : ∀ a ∈ Jm u v G L lam, ∀ b ∈ Jm u v G L lam, (Suff a ↔ Suff b))
    (hRt : ∀ a ∈ Jm u v G L lam, ∀ b ∈ Jm u v G L lam, (Rights a ↔ Rights b)) :
    Rstar u v G L lam ∈ undom (tests u v G L lam Suff Rights phi) (Jm u v G L lam) ↔
      gF u v lam < gR u v G L lam := by
  constructor
  · intro hmem
    by_contra hc
    rcases lt_or_eq_of_le (not_lt.1 hc) with hlt | heq
    · rw [od_F hl hlt hS hRt] at hmem
      have := congrArg Prod.fst (Set.mem_singleton_iff.1 hmem)
      simp [Rstar, Fstar] at this
    ·
      have ht : tstar u v G L lam = gF u v lam := max_eq_left heq.le
      have hF : tstar u v G L lam ≤ guar (lev u v G L lam (Fstar u v lam)) := by
        rw [guar_Fstar hl]; exact le_of_eq ht
      have hFJ := top_mem_J hl hF
      have hRJ := ((mem_undom_iff _ _ _).1 hmem).1
      refine ((mem_undom_iff _ _ _).1 hmem).2 _ hFJ ⟨fun P hP hPR => ?_, _,
        mem_tests.2 (Or.inr (Or.inl rfl)), Or.inl rfl, fun h => hphi (h.resolve_left (by simp [Rstar]))⟩
      rcases mem_tests.1 hP with rfl | rfl | rfl | rfl
      · exact (hS _ hRJ _ hFJ).1 hPR
      · exact Or.inl rfl
      · exact (hRt _ hRJ _ hFJ).1 hPR
      · exact hF
  · intro hlt
    have ht : tstar u v G L lam = gR u v G L lam := max_eq_right hlt.le
    have hM : tstar u v G L lam ≤ guar (lev u v G L lam (Rstar u v G L lam)) := by
      rw [guar_Rstar hl]; exact le_of_eq ht
    refine (mem_undom_iff _ _ _).2 ⟨top_mem_J hl hM, fun b hb hd => ?_⟩
    obtain ⟨hall, P, hP, hPb, hPa⟩ := hd
    have hbf : tstar u v G L lam ≤ guar (lev u v G L lam b) :=
      hall _ (mem_tests.2 (Or.inr (Or.inr (Or.inr rfl)))) hM
    rcases top_cases hl hbf with ⟨-, -, e⟩ | ⟨-, rfl, -⟩
    · rw [ht] at e; exact absurd e (ne_of_lt hlt)
    · exact hPa hPb

end Model

end Lex.CostlyTwoGroupOrder
