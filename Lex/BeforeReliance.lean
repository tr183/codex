import Mathlib

namespace Lex
namespace BeforeReliance

def hHp (v : ℚ) : ℚ := 6 + v - 4 + 5 / 4
def hHr (d : ℚ) : ℚ := d - 4 + 5 / 4 + 1 / 12
def hLp : ℚ := 6 - 2
def hLr (w : ℚ) : ℚ := w - 2 + 1 / 12

def pHp (v ρ : ℚ) : ℚ := 41 / 4 - 2 - 1 - 1 / 24 - ρ * v
def pHr (d : ℚ) : ℚ := 41 / 4 - 1 - 1 / 24 - 3 / 2 * d
def pLp : ℚ := 9 - 2 - 1 - 1 / 24
def pLr (w : ℚ) : ℚ := 9 - 1 - 1 / 24 - 3 / 2 * w

def holderSep (v d u : ℚ) : ℚ :=
  1 / 2 * (1 / 2 * hHp v + 1 / 2 * hHr d) + 1 / 2 * (1 / 2 * hLp + 1 / 2 * hLr u)

def payerSep (v ρ d u q k : ℚ) : ℚ :=
  1 / 2 * (1 / 2 * pHp v ρ + 1 / 2 * pHr d) + 1 / 2 * (1 / 2 * pLp + 1 / 2 * (pLr u - q * k))

theorem holderSep_eq (v d u : ℚ) : holderSep v d u - 5 / 2 = 1 / 24 + (d + v + u - 15 / 2) / 4 := by
  unfold holderSep hHp hHr hLp hLr; ring

theorem totalSep_eq (v ρ d u q k : ℚ) :
    let h := holderSep v d u - 5 / 2
    let g := holderSep v d u + payerSep v ρ d u q k - 29 / 4
    g + h / 2 = 1 / 12 + (3 / 2 - ρ) * v / 4 - k * q / 4 := by
  simp only; unfold holderSep payerSep hHp hHr hLp hLr pHp pHr pLp pLr; ring

def holderPool (u e : ℚ) : ℚ := 1 / 2 * hLp + 1 / 4 * hLr u + 1 / 4 * hLr e
def payerPool (u e q k : ℚ) : ℚ := 1 / 2 * pLp + 1 / 4 * (pLr u - q * k) + 1 / 4 * (pLr e - q * k)

theorem holderPool_eq (u e : ℚ) : holderPool u e - 5 / 2 = 1 / 24 + (u + e - 6) / 4 := by
  unfold holderPool hLp hLr; ring

theorem totalPool_eq (u e q k : ℚ) :
    let h := holderPool u e - 5 / 2
    let g := holderPool u e + payerPool u e q k - 29 / 4
    g + h / 2 = 1 / 48 - k * q / 2 := by
  simp only; unfold holderPool payerPool hLp hLr pLp pLr; ring

def adv (d v e : ℚ) : ℚ := (d + v - e - 3 / 2) / 2

theorem adv_eq (v d e : ℚ) :
    (1 / 2 * hHp v + 1 / 2 * hHr d) - (1 / 2 * hLp + 1 / 2 * hLr e) = adv d v e := by
  unfold hHp hHr hLp hLr adv; ring

theorem funding : (8 : ℚ) + 4 * (1 / 24) + 3 * (43 / 9) = 45 / 2 := by norm_num

theorem floor_values :
    hHr (14 / 3) = 2 ∧ hLr (47 / 12) = 2 ∧ pLr (143 / 36) = 2 ∧ (143 / 36 : ℚ) < 14 / 3 ∧
      hLr 2 = 1 / 12 := by
  unfold hHr hLr pLr; norm_num

theorem q_ge (q n x d : ℚ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hn : 47 / 12 ≤ n) (hx : 2 ≤ x) (hd : d ≤ 43 / 9)
    (hI : 0 ≤ adv d 0 ((1 - q) * n + q * x)) : 1 / 3 ≤ q := by
  unfold adv at hI
  have h1 : (1 - q) * (47 / 12) ≤ (1 - q) * n := mul_le_mul_of_nonneg_left hn (by linarith)
  have h2 : q * 2 ≤ q * x := mul_le_mul_of_nonneg_left hx hq0
  nlinarith

theorem q_third : adv (43 / 9) 0 ((1 - 1 / 3) * (47 / 12) + 1 / 3 * 2) = 0 := by unfold adv; norm_num

theorem witness :
    let u0 : ℚ := (1 - 1 / 3) * (47 / 12) + 1 / 3 * (47 / 12)
    let u1 : ℚ := (1 - 23 / 98) * (2477 / 675) + 23 / 98 * (85 / 18)
    let e0 : ℚ := (1 - 1 / 3) * (47 / 12) + 1 / 3 * 2
    let e1 : ℚ := (1 - 23 / 98) * (2477 / 675) + 23 / 98 * 2
    u0 = u1 ∧ e0 = e1 ∧
      payerSep 0 1 (43 / 9) u1 (23 / 98) (1 / 12) - payerSep 0 1 (43 / 9) u0 (1 / 3) (1 / 12) = 29 / 14112 ∧
      pLr (85 / 18) - 1 / 12 = 19 / 24 ∧ hLr (2477 / 675) < 2 := by
  simp only; unfold payerSep pHp pHr pLp pLr hLr; norm_num

theorem exclusion_step (q n t z : ℚ) (hz : 0 < z) (hzq : z < q) (hq : q ≤ 1) :
    let n' := ((1 - q) * n + 2 * z) / (1 - q + z)
    let t' := (q * t - 2 * z) / (q - z)
    (1 - (q - z)) * n' + (q - z) * t' = (1 - q) * n + q * t ∧
      (1 - (q - z)) * n' + (q - z) * 2 = (1 - q) * n + q * 2 := by
  simp only
  have h1 : (1 - q + z) ≠ 0 := by linarith
  have h2 : (q - z) ≠ 0 := by linarith
  have e1 : (1 - (q - z)) = 1 - q + z := by ring
  rw [e1]
  constructor
  · field_simp; ring
  · field_simp; ring

theorem v_ge (v d n : ℚ) (hd : d ≤ 43 / 9) (hn : 47 / 12 ≤ n) (hI : 0 ≤ adv d v n) : 23 / 36 ≤ v := by
  unfold adv at hI; linarith

def hFix (d n : ℚ) : ℚ := holderSep (3 / 4) d n - 5 / 2
def gFix (d n : ℚ) : ℚ := holderSep (3 / 4) d n + payerSep (3 / 4) 1 d n 0 (1 / 12) - 29 / 4

theorem low_values : hFix (14 / 3) (47 / 12) = 1 / 2 ∧ gFix (14 / 3) (47 / 12) = -7 / 96 ∧
    adv (14 / 3) (3 / 4) (47 / 12) = 0 := by
  unfold hFix gFix holderSep payerSep hHp hHr hLp hLr pHp pHr pLp pLr adv; norm_num

theorem high_values : hFix (43 / 9) (143 / 36) = 13 / 24 ∧ gFix (43 / 9) (143 / 36) = -3 / 32 ∧
    adv (43 / 9) (3 / 4) (143 / 36) = 1 / 36 := by
  unfold hFix gFix holderSep payerSep hHp hHr hLp hLr pHp pHr pLp pLr adv; norm_num

theorem stakes :
    hFix (43 / 9) (143 / 36) - hFix (14 / 3) (47 / 12) = 1 / 24 ∧
      (gFix (14 / 3) (47 / 12) - hFix (14 / 3) (47 / 12)) -
        (gFix (43 / 9) (143 / 36) - hFix (43 / 9) (143 / 36)) = 1 / 16 ∧
      (1 / 24 : ℚ) / (1 / 24 + 1 / 16) = 2 / 5 := by
  unfold hFix gFix holderSep payerSep hHp hHr hLp hLr pHp pHr pLp pLr; norm_num

theorem reversal :
    adv (14 / 3) (3 / 4) (143 / 36) = -1 / 36 ∧
      holderPool (143 / 36) (143 / 36) - 5 / 2 = 19 / 36 ∧
      holderPool (143 / 36) (143 / 36) + payerPool (143 / 36) (143 / 36) 0 (1 / 12) - 29 / 4 = -35 / 144 := by
  unfold adv holderPool payerPool hLp hLr pLp pLr; norm_num

theorem fixed_beats :
    hFix (43 / 9) (47 / 12) = 19 / 36 ∧
      gFix (43 / 9) (47 / 12) - (-35 / 144) = 5 / 32 ∧ 0 < adv (43 / 9) (3 / 4) (47 / 12) ∧
      2 ≤ hHr (43 / 9) ∧ 2 ≤ hLr (47 / 12) ∧ 2 ≤ pLr (47 / 12) ∧ 2 ≤ pHr (43 / 9) ∧
      2 ≤ hHp (3 / 4) ∧ 2 ≤ pHp (3 / 4) 1 := by
  unfold hFix gFix holderSep payerSep hHp hHr hLp hLr pHp pHr pLp pLr adv; norm_num

section Reports

variable {ι : Type*} [Fintype ι]

def advMap (P Q : ι → ℚ) (r : ι → Bool) : ℚ :=
  (3 / 4 - 3 / 2 + ∑ s, (P s * (if r s then 43 / 9 else 14 / 3) - Q s * (if r s then 143 / 36 else 47 / 12))) / 2

theorem adv_map_eq (P Q : ι → ℚ) (hP : ∑ s, P s = 1) (hQ : ∑ s, Q s = 1) (r : ι → Bool) :
    advMap P Q r = ∑ s, (if r s then (2 * P s - Q s) / 36 else 0) := by
  unfold advMap
  have key : ∀ s, P s * (if r s then 43 / 9 else 14 / 3) - Q s * (if r s then 143 / 36 else 47 / 12) =
      (14 / 3 * P s - 47 / 12 * Q s) + 2 * (if r s then (2 * P s - Q s) / 36 else 0) := by
    intro s; split_ifs <;> ring
  simp only [key, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
  rw [hP, hQ]; ring

theorem robust_iff (P Q : ι → ℚ) (hP : ∑ s, P s = 1) (hQ : ∑ s, Q s = 1) :
    (∀ r : ι → Bool, 0 ≤ advMap P Q r) ↔ ∀ s, Q s ≤ 2 * P s := by
  classical
  constructor
  · intro h s
    have := h (fun s' => decide (s' = s))
    rw [adv_map_eq P Q hP hQ] at this
    simp only [decide_eq_true_eq] at this
    rw [Finset.sum_ite_eq'] at this
    simp at this
    linarith
  · intro h r
    rw [adv_map_eq P Q hP hQ]
    apply Finset.sum_nonneg
    intro s _
    split_ifs
    · have := h s; linarith
    · exact le_refl 0

end Reports

def P2 : Fin 3 → ℚ := ![4 / 25, 12 / 25, 9 / 25]
def Q2 : Fin 3 → ℚ := ![9 / 25, 12 / 25, 4 / 25]

theorem two_reports : advMap P2 Q2 ![true, false, false] = -1 / 900 ∧ ¬ ∀ s, Q2 s ≤ 2 * P2 s := by
  constructor
  · unfold advMap P2 Q2; simp [Fin.sum_univ_three]; norm_num
  · intro h; have := h 0; simp [P2, Q2] at this; norm_num at this

def adv2 (r : ℚ) (b0 b1 b2 : Bool) : ℚ :=
  (3 / 4 - 3 / 2 +
    (P2 0 * (if b0 then 43 / 9 else 14 / 3 + r) - Q2 0 * (if b0 then 143 / 36 else 47 / 12)) +
    (P2 1 * (if b1 then 43 / 9 else 14 / 3 + r) - Q2 1 * (if b1 then 143 / 36 else 47 / 12)) +
    (P2 2 * (if b2 then 43 / 9 else 14 / 3 + r) - Q2 2 * (if b2 then 143 / 36 else 47 / 12))) / 2

theorem two_reports_repair :
    (∀ b0 b1 b2 : Bool, 0 ≤ adv2 (1 / 378) b0 b1 b2) ∧ adv2 (1 / 378) true false false = 0 ∧
      ∀ r < 1 / 378, adv2 r true false false < 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro b0 b1 b2
    cases b0 <;> cases b1 <;> cases b2 <;> simp [adv2, P2, Q2] <;> norm_num
  · simp [adv2, P2, Q2]; norm_num
  · intro r hr; simp [adv2, P2, Q2]; linarith

def cohortWorst (lam r : ℚ) : ℚ :=
  (r - lam * (1 / 18) - (1 - lam) * max 0 (1 / 18 - 1 / 9 + r)) / 2

theorem cohort_iff (lam r : ℚ) (hr1 : r ≤ 1 / 18) :
    0 ≤ cohortWorst lam r ↔ lam / 18 ≤ r := by
  unfold cohortWorst
  have : max (0 : ℚ) (1 / 18 - 1 / 9 + r) = 0 := max_eq_left (by linarith)
  rw [this]; constructor <;> intro h <;> linarith

theorem cohort_width (lam X Y : ℚ) (hl1 : lam ≤ 1) (hY1 : Y ≤ 1 / 18)
    (hc : (1 - lam) * max X Y + lam * (X + Y) ≤ 1 / 9) : X + Y ≤ 1 / 9 + (1 - lam) / 18 := by
  rcases le_total X Y with h | h
  · rw [max_eq_right h] at hc; nlinarith
  · rw [max_eq_left h] at hc; nlinarith

theorem cohort_width_attained (lam : ℚ) (hl1 : lam ≤ 1) :
    (1 - lam) * max (1 / 9 - lam / 18) (1 / 18) + lam * ((1 / 9 - lam / 18) + 1 / 18) = 1 / 9 ∧
      (1 / 9 - lam / 18) + 1 / 18 = 1 / 9 + (1 - lam) / 18 := by
  rw [max_eq_left (by linarith)]
  constructor <;> ring

def possible (q h a : ℕ) : Bool :=
  if q = 0 then a == h / 3
  else if (q - 1) = h / 3 then (a != h % 3) && (a < 3)
  else a < 3

def compat (H : List ℕ) (qs as : List ℕ) : List ℕ :=
  H.filter fun h => (qs.zip as).all fun p => possible p.1 h p.2

def fixedOK (H qs : List ℕ) : Bool :=
  let vecs := (qs.map fun _ => [0, 1, 2]).sections
  vecs.all fun as => 1 + qs.length + 3 * (compat H qs as).length ≤ 9

def someFixed (H : List ℕ) : Bool :=
  [[], [0], [1], [2], [0, 1], [0, 2], [1, 2], [0, 0], [1, 1], [2, 2]].any fun qs => fixedOK H qs

def adaptiveOK (H : List ℕ) : Bool :=
  [0, 1, 2].all fun a => [0, 1, 2].all fun b => 1 + 2 + 3 * (compat H [0, a + 1] [a, b]).length ≤ 9

def six : List ℕ := [0, 1, 2, 3, 4, 5]

theorem six_fixed_fails : someFixed six = false := by decide

theorem five_fixed_ok : ∀ i ∈ six, someFixed (six.erase i) = true := by decide

theorem six_adaptive_ok : adaptiveOK six = true := by decide

end BeforeReliance
end Lex
