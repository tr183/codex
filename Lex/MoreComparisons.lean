import Lex.UnequalPayers
import Lex.ReadingsDerived
import Lex.Leftovers
import Lex.CareInsured
import Lex.LossesCompared
import Lex.TermAgeThreshold
import Lex.SmallTable

namespace Lex.MoreComparisons

open Finset Contract FiniteLots

section Transfer

variable {W : World} {C : Contract W}

theorem profile_superior (cap : W.Being → Prop) {x y : C.State → W.Being → ℝ} (hle : ∀ s b, y s b ≤ x s b) (hlt : ∃ s b, y s b < x s b) :
    C.SuperiorP (C.apgProfile cap x) (C.apgProfile cap y) := by
  classical
  obtain ⟨s₀, b₀, h₀⟩ := hlt
  have pos : ∀ s, 0 < ∑ s' ∈ C.states.filter (fun s' => C.conduct s' = C.conduct s), C.prob s' := fun s =>
    sum_pos (fun x _ => C.prob_pos x) ⟨s, mem_filter.2 ⟨C.mem_states s, rfl⟩⟩
  refine Contract.superiorP_of_le (fun s b => ?_) ⟨s₀, b₀, ?_⟩
  · unfold Contract.apgProfile Contract.conductPart
    split_ifs
    · exact div_le_div_of_nonneg_right (sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left (hle s' b) (C.prob_pos s').le) (pos s).le
    · exact hle s b
  · unfold Contract.apgProfile Contract.conductPart
    split_ifs
    · exact div_lt_div_of_pos_right (sum_lt_sum (fun s' _ => mul_le_mul_of_nonneg_left (hle s' b₀) (C.prob_pos s').le)
        ⟨s₀, mem_filter.2 ⟨C.mem_states s₀, rfl⟩, mul_lt_mul_of_pos_left h₀ (C.prob_pos s₀)⟩) (pos s₀)
    · exact h₀

theorem transfer_refused_in_force {cap : W.Being → Prop} {S : Set C.Law} {lT lD : C.Law} (hS : lD ∈ S) (hDM : ∀ s a, C.suffering lD s a ≤ C.suffering lT s a) {s : C.State} {b : W.Being}
    (hSpare : C.suffering lD s b < C.suffering lT s b) (hexc : ¬ C.PrefersAPG cap lT lD) : ¬ CoreOD.sufferingG C cap S lT := fun h =>
  hexc (h lD hS (profile_superior cap (fun s a => neg_le_neg (hDM s a)) ⟨s, b, neg_lt_neg hSpare⟩))

noncomputable def tabT (l : Bool) (_ : Fin 3) (i : Fin 5) : ℝ := if i = 0 then (if l then -1 else 0) else 4

example (cap : Fin 5 → Prop) : ¬ CoreOD.sufferingG (SmallTable.mk tabT) cap Set.univ true := by
  have better : (SmallTable.mk tabT).ParetoBetter false true :=
    ⟨fun s b => by
      show tabT true s b ≤ tabT false s b
      by_cases hb : (b : Fin 5) = 0
      · rw [hb]; norm_num [tabT]
      · simp [tabT, hb], (0 : Fin 3), (0 : Fin 5), by show tabT true 0 0 < tabT false 0 0; norm_num [tabT]⟩
  refine transfer_refused_in_force (C := SmallTable.mk tabT) (lD := false) (Set.mem_univ _) (fun s a => ?_) (s := (0 : Fin 3)) (b := (0 : Fin 5)) ?_ fun h => ?_
  · show max (-tabT false s a) 0 ≤ max (-tabT true s a) 0
    exact max_le_max_right _ (neg_le_neg (better.1 s a))
  · show max (-tabT false 0 0) 0 < max (-tabT true 0 0) 0
    norm_num [tabT]
  · obtain ⟨-, φ, hφ, hs⟩ := ReadingsDerived.superiorAPG_of_paretoBetter cap better
    obtain ⟨T, h1, h2⟩ := (hs.and h).exists
    exact absurd (h2 φ hφ) (not_le.2 h1)

end Transfer

section Blood

open CompelledDonation HybridRisk

variable {W : World} {C : Contract W} {cap : W.Being → Prop}

theorem compel_beats_part_iff (hcap : ∀ b, cap b) (b₀ : W.Being) (R : Regime) {qA cA lam P aP m : ℝ} {wA wC : C.State → W.Being → ℝ}
    (hA : ∀ b, ex C wA b = m + altNet R qA cA (aP + (lam - 1) * P * qA)) (hC : ∀ b, ex C wC b = m + R.net) (hb : R.b = 0) (hv : R.v = 0) :
    SuperiorH C cap wC wA ↔ qA * (R.g - cA) - (aP + (lam - 1) * P * qA) < R.q * (R.g - R.c) - (R.a + R.h + R.d) := by
  rw [alike_superior_iff hcap b₀ hC hA]
  unfold Regime.net altNet
  rw [hb, hv]
  constructor <;> intro h <;> nlinarith

end Blood

section Confine

variable {κ : Type*} {I : Finset κ} {w a e : κ → ℝ}

theorem confine_iff {W₀ u c : ℝ} (hW : 0 < W₀) (hc : 0 ≤ c) (hw : ∀ i ∈ I, 0 < w i) (he : ∀ i ∈ I, 0 ≤ e i) (free : ∀ i ∈ I, a i ≤ u) (confined : ∀ i ∈ I, a i - e i ≤ u - c) :
    (∀ φ, Chooser φ → W₀ * φ u + ∑ i ∈ I, w i * φ (a i - e i) ≤ W₀ * φ (u - c) + ∑ i ∈ I, w i * φ (a i)) ↔ W₀ * c ≤ ∑ i ∈ I, w i * e i := by
  have h := UnequalPayers.high_payers_iff (I := I) (J := (univ : Finset Unit)) (d := fun i => a i - e i) (g := e) (v := fun _ => W₀) (y := fun _ => u) (c := fun _ => c)
    hw (fun _ _ => hW) he (fun _ _ => hc) (fun i hi _ _ => ⟨confined i hi, by linarith [free i hi]⟩)
  simp only [univ_unique, sum_singleton] at h
  rw [← h]
  refine forall₂_congr fun φ _ => ?_
  have e1 : ∑ i ∈ I, w i * (φ (a i - e i + e i) - φ (a i - e i)) = ∑ i ∈ I, w i * φ (a i) - ∑ i ∈ I, w i * φ (a i - e i) := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun i _ => by rw [sub_add_cancel, mul_sub]
  rw [e1, sum_singleton]
  constructor <;> intro h <;> linarith

example (φ : ℝ → ℝ) (h : Chooser φ) : 1 * φ 10 + ∑ _i ∈ (univ : Finset (Fin 2)), (1 : ℝ) * φ (10 - 4) ≤ 1 * φ (10 - 3) + ∑ _i ∈ (univ : Finset (Fin 2)), (1 : ℝ) * φ 10 :=
  (confine_iff (I := (univ : Finset (Fin 2))) (w := fun _ => 1) (a := fun _ => 10) (e := fun _ => 4) one_pos (by norm_num) (fun _ _ => one_pos) (fun _ _ => by norm_num) (fun _ _ => by norm_num) (fun _ _ => by norm_num)).2
    (by norm_num) φ h

theorem hundred_exposed :
    (1 * min (10 - 3) (8 : ℝ) + 100 * min 10 8 < 1 * min 10 8 + 100 * min (10 - 1 / 10 * 4) 8) ∧
      ∀ φ, Chooser φ → 1 * φ 10 + ∑ _i ∈ (univ : Finset (Fin 100)), 1 / 10 * φ (10 - 4) ≤ 1 * φ (10 - 3) + ∑ _i ∈ (univ : Finset (Fin 100)), 1 / 10 * φ 10 :=
  ⟨by norm_num, (confine_iff (I := (univ : Finset (Fin 100))) (w := fun _ => 1 / 10) (a := fun _ => 10) (e := fun _ => 4) one_pos (by norm_num) (fun _ _ => by norm_num) (fun _ _ => by norm_num) (fun _ _ => by norm_num)
    (fun _ _ => by norm_num)).2 (by norm_num)⟩

end Confine

section Lots

def at3 (a u v d q c x : ℝ) : Fin 3 → ℝ := ![a + u * x, v - d * x, q - c * x]

theorem lots_left_iff {a u v d q c w₁ w₂ w₃ z : ℝ} (h1 : 0 < w₁) (h2 : 0 < w₂) (h3 : 0 < w₃) (hu : 0 < u) (hd : 0 < d) (hc : 0 ≤ c) (gain : w₂ * d + w₃ * c < w₁ * u)
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (level : z = 0 ∧ v ≤ a ∨ a + u * z = v - d * z ∨ z = 1 ∧ a + u ≤ v - d) (high : a + u ≤ q - c ∧ v ≤ q - c) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (¬ ∃ y, 0 ≤ y ∧ y ≤ 1 ∧ Sup (univ : Finset (Fin 3)) ![w₁, w₂, w₃] (at3 a u v d q c y) (at3 a u v d q c x)) ↔ z ≤ x := by
  have total : ∀ {s : ℝ} {φ : ℝ → ℝ}, ∑ i, ![w₁, w₂, w₃] i * φ (at3 a u v d q c s i) = w₁ * φ (a + u * s) + w₂ * φ (v - d * s) + w₃ * φ (q - c * s) := by
    intro s φ; simp [at3, Fin.sum_univ_three]
  constructor
  · intro none
    by_contra hlt
    have hlt := not_le.1 hlt
    refine none ⟨z, hz0, hz1, ?_, id, chooser_id, ?_⟩
    · intro φ hφ
      rw [total, total]
      have hz : a + u * z ≤ v - d * z := by
        rcases level with ⟨h, _⟩ | h | ⟨h, h'⟩
        · linarith
        · exact h.le
        · subst h; linarith
      have key := (UnequalPayers.high_payers_iff (I := (univ : Finset (Fin 1))) (J := (univ : Finset (Fin 2))) (w := fun _ => w₁) (d := fun _ => a + u * x) (g := fun _ => u * (z - x)) (v := ![w₂, w₃])
        (y := ![v - d * x, q - c * x]) (c := ![d * (z - x), c * (z - x)]) (fun _ _ => h1) (fun j _ => by fin_cases j <;> simpa) (fun _ _ => mul_nonneg hu.le (by linarith))
        (fun j _ => by fin_cases j <;> simp <;> nlinarith) (fun _ _ j _ => ?_)).2 ?_ φ hφ
      · simp only [Fin.sum_univ_two, univ_unique, sum_singleton, Matrix.cons_val_zero, Matrix.cons_val_one] at key
        rw [show a + u * x + u * (z - x) = a + u * z by ring, show v - d * x - d * (z - x) = v - d * z by ring, show q - c * x - c * (z - x) = q - c * z by ring] at key
        linarith
      · have hu1 : u * z ≤ u := mul_le_of_le_one_right hu.le hz1
        have hc1 : c * z ≤ c := mul_le_of_le_one_right hc hz1
        have hux : u * x ≤ u * z := mul_le_mul_of_nonneg_left hlt.le hu.le
        have hdx : d * x ≤ d * z := mul_le_mul_of_nonneg_left hlt.le hd.le
        have hcx : c * x ≤ c * z := mul_le_mul_of_nonneg_left hlt.le hc
        fin_cases j
        · constructor
          · show a + u * x ≤ v - d * x - d * (z - x); nlinarith
          · show a + u * x + u * (z - x) ≤ v - d * x; nlinarith
        · constructor
          · show a + u * x ≤ q - c * x - c * (z - x); nlinarith [high.1]
          · show a + u * x + u * (z - x) ≤ q - c * x; nlinarith [high.1]
      · simp only [Fin.sum_univ_two, univ_unique, sum_singleton, Matrix.cons_val_zero, Matrix.cons_val_one]
        nlinarith [mul_le_mul_of_nonneg_right gain.le (sub_pos.2 hlt).le]
    · rw [total, total]
      simp only [id]
      nlinarith [mul_lt_mul_of_pos_right gain (sub_pos.2 hlt)]
  · rintro hzx ⟨y, hy0, hy1, hW, φ₀, -, hS⟩
    rcases lt_trichotomy y x with h | h | h
    · have := hW id chooser_id
      rw [total, total] at this
      simp only [id] at this
      nlinarith [mul_lt_mul_of_pos_right gain (sub_pos.2 h)]
    · subst h
      exact absurd hS (lt_irrefl _)
    · have this : w₁ * min (a + u * x) (v - d * x) + w₂ * min (v - d * x) (v - d * x) + w₃ * min (q - c * x) (v - d * x) ≤
          w₁ * min (a + u * y) (v - d * x) + w₂ * min (v - d * y) (v - d * x) + w₃ * min (q - c * y) (v - d * x) := by
        have h0 := hW _ (chooser_min (v - d * x))
        have t1 := total (s := x) (φ := fun t => min t (v - d * x))
        have t2 := total (s := y) (φ := fun t => min t (v - d * x))
        exact t1 ▸ t2 ▸ h0
      have hdx : 0 ≤ d * x := mul_nonneg hd.le hx0
      have hcx : c * x ≤ c := mul_le_of_le_one_right hc hx1
      have hdy : d * x < d * y := mul_lt_mul_of_pos_left h hd
      have low : v - d * x ≤ a + u * x := by
        rcases level with ⟨h', h''⟩ | h' | ⟨h', _⟩
        · nlinarith [mul_nonneg hu.le hx0]
        · nlinarith [mul_le_mul_of_nonneg_left hzx hu.le, mul_le_mul_of_nonneg_left hzx hd.le]
        · exact absurd (h.trans_le hy1) (not_lt.2 (h' ▸ hzx))
      rw [min_eq_right low, min_self, min_eq_right (by linarith [high.2] : v - d * x ≤ q - c * x)] at this
      have m1 := mul_le_mul_of_nonneg_left (min_le_right (a + u * y) (v - d * x)) h1.le
      have m3 := mul_le_mul_of_nonneg_left (min_le_right (q - c * y) (v - d * x)) h3.le
      have m2 : w₂ * min (v - d * y) (v - d * x) < w₂ * (v - d * x) := mul_lt_mul_of_pos_left ((min_le_left _ _).trans_lt (by linarith)) h2
      linarith

example : (¬ ∃ y, 0 ≤ y ∧ y ≤ 1 ∧ Sup (univ : Finset (Fin 3)) ![1, 1, 1] (at3 8 6 9 2 15 1 y) (at3 8 6 9 2 15 1 (1 / 2))) ∧ ¬ ¬ ∃ y, 0 ≤ y ∧ y ≤ 1 ∧ Sup (univ : Finset (Fin 3)) ![1, 1, 1] (at3 8 6 9 2 15 1 y) (at3 8 6 9 2 15 1 (1 / 10)) :=
  ⟨(lots_left_iff (z := 1 / 8) one_pos one_pos one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inr (Or.inl (by norm_num))) (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num),
    fun h => absurd ((lots_left_iff (z := 1 / 8) one_pos one_pos one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inr (Or.inl (by norm_num))) (by norm_num) (by norm_num) (by norm_num)).1 h) (by norm_num)⟩

theorem low_payer {y : ℝ} (hy : 0 < y) (hy1 : y ≤ 1) : ¬ Weak (univ : Finset (Fin 3)) ![1, 1, 1] (at3 8 6 9 2 3 1 y) (at3 8 6 9 2 3 1 0) := by
  intro h
  have := h _ (chooser_min 3)
  simp only [at3, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at this
  rw [min_eq_right (by norm_num : (3 : ℝ) ≤ 8 + 6 * 0), min_eq_right (by norm_num : (3 : ℝ) ≤ 9 - 2 * 0), min_eq_right (by norm_num : (3 : ℝ) ≤ 3 - 1 * 0), min_eq_right (by linarith : (3 : ℝ) ≤ 8 + 6 * y),
    min_eq_right (by linarith : (3 : ℝ) ≤ 9 - 2 * y), min_eq_left (by linarith : 3 - 1 * y ≤ (3 : ℝ))] at this
  linarith

end Lots

section Bench

theorem bench_gain {p₁ p₂ p₃ V k : ℝ} (hp : 0 < p₁ + p₂) :
    p₂ + p₃ - (p₁ + 2 * p₂ + 3 * p₃) / 3 = 2 * (p₁ + p₂) / 3 * (2 * (p₂ / (p₁ + p₂)) - 1) / 2 ∧
      (V * (1 - (p₁ + 2 * p₂ + 3 * p₃) / 3) ≥ V * (1 - (p₂ + p₃)) + k ↔ k ≤ V * (2 * (p₁ + p₂) / 3 * (2 * (p₂ / (p₁ + p₂)) - 1) / 2)) := by
  have e : p₂ + p₃ - (p₁ + 2 * p₂ + 3 * p₃) / 3 = 2 * (p₁ + p₂) / 3 * (2 * (p₂ / (p₁ + p₂)) - 1) / 2 := by
    field_simp
    ring
  refine ⟨e, ?_⟩
  rw [← e]
  constructor <;> intro h <;> linarith

example : 1 / 10 * (3 * (11 / 20) * (9 / 20) ^ 2) + 2 * (1 / 10 * (3 * (11 / 20) ^ 2 * (9 / 20))) + 3 * (9 / 10 + 1 / 10 * (11 / 20) ^ 3) = 3 * (191 / 200 : ℝ) ∧
    200 * ((1 / 10 * (3 * (11 / 20) ^ 2 * (9 / 20)) - 1 / 10 * (3 * (11 / 20) * (9 / 20) ^ 2)) / 3) - 2 = (-(301 / 200) : ℝ) := by norm_num

theorem paid_by_owner {e h l p k : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1) (hk : 0 < k) (hl : l ≤ h) (low : p ≤ l) {φ : ℝ → ℝ} (hφ : Chooser φ) :
    (1 - e) * φ h + e * φ l + φ (p - k) ≤ (1 - e) * φ (h - k) + e * φ (l - k) + φ p := by
  have a1 := le_of_mul_le_mul_left (DueProcess.chord_le hφ (a := p) (v := h) hk hk (by linarith) (low.trans hl)) hk
  have a2 := le_of_mul_le_mul_left (DueProcess.chord_le hφ (a := p) (v := l) hk hk (by linarith) low) hk
  nlinarith [mul_le_mul_of_nonneg_left a1 (sub_nonneg.2 he1), mul_le_mul_of_nonneg_left a2 he0]

example : ((3 / 4 * 100 + 1 / 4 * 68 : ℝ) + 5 < 27 / 32 * 100 + 5 / 32 * 68 + 3) ∧ (3 / 4 * min (100 : ℝ) 5 + 1 / 4 * min 68 5) + min 5 5 > (27 / 32 * min 100 5 + 5 / 32 * min 68 5) + min 3 5 := by
  constructor <;> norm_num

end Bench

section Relevance

theorem idle_given_rest {a b A B k₁ k₂ : ℝ} (hab : 0 < a + b) (hAB : 0 < A + B) (idle : a * B = b * A) : k₁ * b < k₂ * a ↔ k₁ * B < k₂ * A := by
  have key : (A + B) * (k₂ * a - k₁ * b) = (a + b) * (k₂ * A - k₁ * B) := by linear_combination (k₂ + k₁) * idle
  constructor
  · intro h
    have : 0 < (a + b) * (k₂ * A - k₁ * B) := key ▸ mul_pos hAB (sub_pos.2 h)
    exact sub_pos.1 ((mul_pos_iff_of_pos_left hab).1 this)
  · intro h
    have : 0 < (A + B) * (k₂ * a - k₁ * b) := key ▸ mul_pos hab (sub_pos.2 h)
    exact sub_pos.1 ((mul_pos_iff_of_pos_left hAB).1 this)

example (k₁ k₂ : ℝ) : k₁ * (1 / 10 * (1 / 2)) < k₂ * (9 / 10 * (1 / 2)) ↔ k₁ * (1 / 10) < k₂ * (9 / 10) := idle_given_rest (by norm_num) (by norm_num) (by norm_num)

end Relevance

theorem bind_heard_only {h eF eD L k : ℝ} (hh : 0 ≤ h) (he : eF ≤ eD) (hL : 0 ≤ L) (hk : 0 ≤ k) :
    h * (eF * L) + (1 - h) * (eD * L + k) ≤ eD * L + k ∧ (0 < h → 0 < k → h * (eF * L) + (1 - h) * (eD * L + k) < eD * L + k) := by
  have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he hL) hh
  exact ⟨by nlinarith [mul_nonneg hh hk], fun h1 h2 => by nlinarith [mul_pos h1 h2]⟩

example : 1 / 2 * (1 / 10 * 100) + (1 - 1 / 2) * (1 / 5 * 100 + 4) < 1 / 5 * 100 + (4 : ℝ) := (bind_heard_only (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num) (by norm_num)

section Fault

open CareInsured

theorem short_at_zero {a L π β : ℝ} (hL : 0 < L) (hπ0 : 0 < π) (hπ1 : π ≤ 1) (hβ : β ≤ 1) :
    (max (a - π * L) 0 - (a - L)) ^ 2 ≤ (max (a - π * (β * L)) 0 - (a - L)) ^ 2 ∧
      ((max (a - π * L) 0 - (a - L)) ^ 2 < (max (a - π * (β * L)) 0 - (a - L)) ^ 2 ↔ β < 1 ∧ 0 < a - π * (β * L)) := by
  have base : 0 ≤ max (a - π * L) 0 - (a - L) := by
    have := le_max_left (a - π * L) 0
    nlinarith [mul_le_mul_of_nonneg_right hπ1 hL.le]
  have step : π * (β * L) ≤ π * L := mul_le_mul_of_nonneg_left (by nlinarith) hπ0.le
  have mono : max (a - π * L) 0 ≤ max (a - π * (β * L)) 0 := max_le_max_right _ (by linarith)
  refine ⟨pow_le_pow_left₀ base (by linarith) 2, ?_⟩
  rw [pow_lt_pow_iff_left₀ base (by linarith) two_ne_zero, sub_lt_sub_iff_right]
  constructor
  · intro h
    have pos : 0 < a - π * (β * L) := by
      by_contra hn
      rw [max_eq_right (not_lt.1 hn)] at h
      exact absurd h (not_lt.2 (le_max_right _ _))
    refine ⟨lt_of_le_of_ne hβ fun e => ?_, pos⟩
    subst e
    rw [one_mul] at h
    exact lt_irrefl _ h
  · rintro ⟨h1, h2⟩
    have : π * (β * L) < π * L := mul_lt_mul_of_pos_left (by nlinarith) hπ0
    rw [max_eq_left h2.le]
    exact max_lt (by linarith) h2

theorem fault_beats_share_at_zero {av ai L πv πi α : ℝ} (hL : 0 < L) (hv0 : 0 < πv) (hv1 : πv ≤ 1) (hi0 : 0 < πi) (hi1 : πi ≤ 1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    socialVI av ai L (max (av - πv * L) 0) (max (ai - πi * L) 0) ≤ socialVI av ai L (max (av - πv * (α * L)) 0) (max (ai - πi * ((1 - α) * L)) 0) ∧
      (socialVI av ai L (max (av - πv * L) 0) (max (ai - πi * L) 0) < socialVI av ai L (max (av - πv * (α * L)) 0) (max (ai - πi * ((1 - α) * L)) 0) ↔
        (α < 1 ∧ 0 < av - πv * (α * L)) ∨ (0 < α ∧ 0 < ai - πi * ((1 - α) * L))) := by
  have e1 := socialVI_excess av ai L (max (av - πv * L) 0) (max (ai - πi * L) 0)
  have e2 := socialVI_excess av ai L (max (av - πv * (α * L)) 0) (max (ai - πi * ((1 - α) * L)) 0)
  obtain ⟨v1, v2⟩ := short_at_zero (a := av) hL hv0 hv1 hα1
  obtain ⟨i1, i2⟩ := short_at_zero (a := ai) (β := 1 - α) hL hi0 hi1 (by linarith)
  refine ⟨by linarith, ?_⟩
  have hα : 1 - α < 1 ↔ 0 < α := by constructor <;> intro h <;> linarith
  rw [← hα, ← v2, ← i2]
  constructor
  · intro h
    by_contra hn
    rw [not_or, not_lt, not_lt] at hn
    linarith [hn.1, hn.2]
  · rintro (h | h) <;> linarith

end Fault

theorem level_fee {x y r u u' : ℝ} (hr : 0 < r) (near : u ≤ u' ∧ u' ≤ (x - y) / (1 + r) ∨ (x - y) / (1 + r) ≤ u' ∧ u' ≤ u) {φ : ℝ → ℝ} (hφ : Chooser φ) :
    x - (x - y) / (1 + r) = y + r * ((x - y) / (1 + r)) ∧ r * φ (x - u) + φ (y + r * u) ≤ r * φ (x - u') + φ (y + r * u') := by
  have hr' : (0 : ℝ) < 1 + r := by linarith
  have e : x - (x - y) / (1 + r) = y + r * ((x - y) / (1 + r)) := by field_simp; ring
  refine ⟨e, ?_⟩
  set u₀ := (x - y) / (1 + r) with hu₀
  rcases eq_or_ne u' u with rfl | hne
  · exact le_rfl
  have hr1 : r / (1 + r) + 1 / (1 + r) = 1 := by field_simp; ring
  have top : r * φ (x - u) + φ (y + r * u) ≤ (1 + r) * φ (x - u₀) := by
    have h : (r / (1 + r)) • φ (x - u) + (1 / (1 + r)) • φ (y + r * u) ≤ φ ((r / (1 + r)) • (x - u) + (1 / (1 + r)) • (y + r * u)) :=
      hφ.2.2 (Set.mem_univ _) (Set.mem_univ _) (by positivity) (by positivity) hr1
    simp only [smul_eq_mul] at h
    rw [show r / (1 + r) * (x - u) + 1 / (1 + r) * (y + r * u) = x - u₀ by rw [hu₀]; field_simp; ring] at h
    have h2 := mul_le_mul_of_nonneg_left h hr'.le
    rw [show (1 + r) * (r / (1 + r) * φ (x - u) + 1 / (1 + r) * φ (y + r * u)) = r * φ (x - u) + φ (y + r * u) by field_simp] at h2
    exact h2
  obtain ⟨t, ht0, ht1, ht⟩ : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ u' = (1 - t) * u + t * u₀ := by
    have hne' : u₀ - u ≠ 0 := by
      rcases near with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact (sub_pos.2 ((lt_of_le_of_ne h1 hne.symm).trans_le h2)).ne'
      · exact (sub_neg.2 (h1.trans_lt (lt_of_le_of_ne h2 hne))).ne
    refine ⟨(u' - u) / (u₀ - u), ?_, ?_, by field_simp; ring⟩
    · rcases near with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact div_nonneg (by linarith) (by linarith)
      · exact div_nonneg_of_nonpos (by linarith) (by linarith)
    · rcases near with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact div_le_one_of_le₀ (by linarith) (by linarith)
      · exact div_le_one_of_ge (by linarith) (by linarith)
  have c1 : (1 - t) • φ (x - u) + t • φ (x - u₀) ≤ φ ((1 - t) • (x - u) + t • (x - u₀)) := hφ.2.2 (Set.mem_univ _) (Set.mem_univ _) (by linarith) ht0 (by ring)
  have c2 : (1 - t) • φ (y + r * u) + t • φ (y + r * u₀) ≤ φ ((1 - t) • (y + r * u) + t • (y + r * u₀)) := hφ.2.2 (Set.mem_univ _) (Set.mem_univ _) (by linarith) ht0 (by ring)
  simp only [smul_eq_mul] at c1 c2
  rw [show (1 - t) * (x - u) + t * (x - u₀) = x - u' by rw [ht]; ring] at c1
  rw [show (1 - t) * (y + r * u) + t * (y + r * u₀) = y + r * u' by rw [ht]; ring, ← e] at c2
  nlinarith [mul_le_mul_of_nonneg_left c1 hr.le, mul_le_mul_of_nonneg_left top ht0]

example (φ : ℝ → ℝ) (h : Chooser φ) : 2 * φ (10 - 0) + φ (4 + 2 * 0) ≤ 2 * φ (10 - 1) + φ (4 + 2 * 1) := (level_fee (x := 10) (y := 4) (r := 2) (by norm_num) (Or.inl ⟨by norm_num, by norm_num⟩) h).2

theorem draw_or_auction (v₁ v₂ c d : ℝ) :
    (1 / 2 * v₁ + 1 / 2 * (v₁ - v₂) - d / 2) - (v₁ - v₂ + (v₂ - c) / 2) = (c - d) / 2 ∧ (1 / 2 * 0 + 1 / 2 * v₂ - d / 2) - (v₂ - c) / 2 = (c - d) / 2 ∧
      ((v₁ - v₂ + (v₂ - c) / 2 ≤ 1 / 2 * v₁ + 1 / 2 * (v₁ - v₂) - d / 2 ∧ (v₂ - c) / 2 ≤ 1 / 2 * 0 + 1 / 2 * v₂ - d / 2) ↔ d ≤ c) :=
  ⟨by ring, by ring, fun h => by linarith [h.2], fun h => ⟨by linarith, by linarith⟩⟩

section Damages

variable {X : Type*}

theorem multiplier_each {c π p : X → ℝ} {h : ℝ} (hp : ∀ y, 0 < p y) {x : X} : Minimizes (fun y => c y + π y * (p y * (h / p y))) x ↔ Torts.EfficientCare c π h x := by
  have e : (fun y => c y + π y * (p y * (h / p y))) = fun y => c y + π y * h := by
    funext y; rw [mul_div_cancel₀ _ (hp y).ne']
  rw [e]
  exact Iff.rfl

theorem only_multiplier {p h D : ℝ} (hp : 0 < p) (hD0 : 0 ≤ D) (hh : 0 < h) (hD : D ≠ h / p) : ∃ k, 0 < k ∧ (p * D < k ∧ k < h ∨ h < k ∧ k < p * D) := by
  have ne : p * D ≠ h := fun e => hD (by rw [← e, mul_div_cancel_left₀ _ hp.ne'])
  have := mul_nonneg hp.le hD0
  rcases lt_or_gt_of_ne ne with h1 | h1
  · exact ⟨(p * D + h) / 2, by linarith, Or.inl ⟨by linarith, by linarith⟩⟩
  · exact ⟨(p * D + h) / 2, by linarith, Or.inr ⟨by linarith, by linarith⟩⟩

end Damages

section Panel

theorem panel_unequal {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (ha2 : a < 1 / 2) (hb2 : b < 1 / 2) (hc2 : c < 1 / 2) :
    a * b * (1 - c) + a * c * (1 - b) + b * c * (1 - a) + a * b * c < (a + b + c) / 3 := by
  have h1 := mul_pos (mul_pos ha hb) hc
  have k1 := mul_pos ha (sub_pos.2 hb2)
  have k2 := mul_pos ha (sub_pos.2 hc2)
  have k3 := mul_pos hb (sub_pos.2 ha2)
  have k4 := mul_pos hb (sub_pos.2 hc2)
  have k5 := mul_pos hc (sub_pos.2 ha2)
  have k6 := mul_pos hc (sub_pos.2 hb2)
  have q1 := mul_pos (sub_pos.2 ha2) (mul_pos hb hc)
  have q2 := mul_pos (sub_pos.2 hb2) (mul_pos ha hc)
  have q3 := mul_pos (sub_pos.2 hc2) (mul_pos ha hb)
  have r1 := mul_pos ha (mul_pos (sub_pos.2 hb2) (sub_pos.2 hc2))
  have r2 := mul_pos hb (mul_pos (sub_pos.2 ha2) (sub_pos.2 hc2))
  have r3 := mul_pos hc (mul_pos (sub_pos.2 ha2) (sub_pos.2 hb2))
  nlinarith

theorem panel_from_pool {n b : ℝ} (hn : 3 ≤ n) (hb : 1 ≤ b) (hbn : 2 * b < n) :
    (3 * b * (b - 1) * (n - b) + b * (b - 1) * (b - 2)) / (n * (n - 1) * (n - 2)) < b / n := by
  have h0 : 0 < n * (n - 1) * (n - 2) := mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  rw [div_lt_div_iff₀ h0 (by linarith)]
  have key : (b - 1) * (3 * n - 2 * b - 2) < (n - 1) * (n - 2) := by nlinarith [mul_pos (sub_pos.2 hbn) (by linarith : (0 : ℝ) < n - b - 1 + 1), sq_nonneg (n - 2 * b)]
  have : 0 < b * n := mul_pos (by linarith) (by linarith)
  nlinarith [mul_lt_mul_of_pos_left key this]

example : ((Nat.choose 3 2 * 4 + Nat.choose 3 3 : ℕ) : ℝ) / (Nat.choose 7 3 : ℕ) = (3 * 3 * (3 - 1) * (7 - 3) + 3 * (3 - 1) * (3 - 2)) / (7 * (7 - 1) * (7 - 2)) ∧ (13 / 35 : ℝ) < 3 / 7 := by
  norm_num [Nat.choose]

theorem twelve_best_exactly {a c : ℝ} (ha : 0 ≤ a) : (∀ m, 1 ≤ m → TermAgeThreshold.termAvg a c m ≤ TermAgeThreshold.termAvg a c 12) ↔ 66 * a ≤ c ∧ c ≤ 78 * a :=
  ⟨fun h => TermAgeThreshold.twelve_band_of_best (h 11 (by norm_num)) (h 13 (by norm_num)), TermAgeThreshold.twelve_best_iff ha⟩

end Panel

example : Weak (univ : Finset (Fin 4)) (fun _ => 1 / 4) ![7 / 2, 7 / 2, 1 / 2, 1 / 2] ![4, 4, 0, 0] ∧ ¬ Weak (univ : Finset (Fin 4)) (fun _ => 1 / 4) ![7 / 2, 7 / 2, 1 / 2, 1 / 2] ![4, 2, 2, 0] ∧
    ¬ Weak (univ : Finset (Fin 4)) (fun _ => 1 / 4) ![4, 2, 2, 0] ![7 / 2, 7 / 2, 1 / 2, 1 / 2] := by
  refine ⟨weak_iff_caps.2 fun k => ?_, fun h => ?_, fun h => ?_⟩
  · simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    simp only [min_def]; split_ifs <;> linarith
  · have := h _ (chooser_min 2)
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at this
    norm_num at this
  · have := h _ (chooser_min (1 / 2))
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at this
    norm_num at this

example : ¬ Weak (univ : Finset (Fin 2)) (fun _ => 1) ![4, 9] ![6, 6] ∧ ¬ Weak (univ : Finset (Fin 2)) (fun _ => 1) ![6, 6] ![4, 9] := by
  constructor <;> intro h
  · have := h _ (chooser_min 6)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at this
    norm_num at this
  · have := h id chooser_id
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, id] at this
    norm_num at this

end Lex.MoreComparisons
