import Lex.LossForLoss
import Lex.UnequalPayers

namespace Lex.DangerMoved

open Finset Contract FiniteLots

variable {m n L L' x v p q a d y b h z k : ℝ}

theorem moved_iff (hn : 0 < n) (hm : 0 ≤ m) (hL' : 0 < L') (hL : 0 ≤ L) :
    (∀ φ, Chooser φ → m * φ (x - L) + n * φ v ≤ m * φ x + n * φ (v - L')) ↔
      x - L ≤ v - L' ∧ n * L' ≤ m * L ∧ n * L' ≤ m * (v - (x - L)) := by
  rw [← LossForLoss.loss_iff hn hm hL' hL]
  exact forall₂_congr fun φ _ => by constructor <;> intro H <;> linarith

theorem moved_up_iff (hn : 0 < n) (hm : 0 ≤ m) (hL' : 0 < L') (hL : 0 ≤ L) (up : x ≤ v) :
    (∀ φ, Chooser φ → m * φ (x - L) + n * φ v ≤ m * φ x + n * φ (v - L')) ↔ x - L ≤ v - L' ∧ n * L' ≤ m * L := by
  rw [moved_iff hn hm hL' hL]
  refine ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, h.2.trans ?_⟩⟩
  exact mul_le_mul_of_nonneg_left (by linarith) hm

theorem carried_out_iff (hq : 0 < q) (hp : 0 ≤ p) (loses : y < x) (gains : a ≤ d) :
    (∀ φ, Chooser φ → p * φ a + q * φ x ≤ p * φ d + q * φ y) ↔
      a ≤ y ∧ q * (x - y) ≤ p * (d - a) ∧ q * (x - y) ≤ p * (x - a) := by
  have key := moved_iff (x := d) (L := d - a) (v := x) (L' := x - y) hq hp (sub_pos.2 loses) (sub_nonneg.2 gains)
  simpa only [sub_sub_cancel] using key

theorem refused_iff (hp : 0 < p) (hq : 0 ≤ q) (gains : a < d) (loses : y ≤ x) :
    (∀ φ, Chooser φ → p * φ d + q * φ y ≤ p * φ a + q * φ x) ↔
      y ≤ a ∧ p * (d - a) ≤ q * (x - y) ∧ p * (d - a) ≤ q * (d - y) := by
  have key := moved_iff (x := x) (L := x - y) (v := d) (L' := d - a) hp hq (sub_pos.2 gains) (sub_nonneg.2 loses)
  simp only [sub_sub_cancel] at key
  rw [← key]
  exact forall₂_congr fun φ _ => by constructor <;> intro H <;> linarith

theorem refused_of_no_smaller (hp : 0 < p) (hpq : p ≤ q) (gains : a < d) (loses : y ≤ x) :
    (∀ φ, Chooser φ → p * φ d + q * φ y ≤ p * φ a + q * φ x) ↔ y ≤ a ∧ p * (d - a) ≤ q * (x - y) := by
  rw [refused_iff hp (hp.le.trans hpq) gains loses]
  refine ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, ?_⟩⟩
  calc p * (d - a) ≤ q * (d - a) := mul_le_mul_of_nonneg_right hpq (by linarith)
    _ ≤ q * (d - y) := mul_le_mul_of_nonneg_left (by linarith [h.1]) (hp.le.trans hpq)

theorem carried_out_many {κ : Type*} {J : Finset κ} {v x l : κ → ℝ} (hp : 0 < p) (gains : a ≤ d) (hv : ∀ j ∈ J, 0 < v j)
    (hl : ∀ j ∈ J, 0 < l j) (above : ∀ j ∈ J, d ≤ x j - l j) (less : ∑ j ∈ J, v j * l j ≤ p * (d - a)) :
    ∀ φ, Chooser φ → p * φ a + ∑ j ∈ J, v j * φ (x j) ≤ p * φ d + ∑ j ∈ J, v j * φ (x j - l j) := by
  have key := (UnequalPayers.one_protected_iff (J := J) (v := v) (y := x) (c := l) (p := p) (a := a) (G := d - a) hp
    (sub_nonneg.2 gains) hv hl).2 ⟨fun j hj => by linarith [above j hj], fun k hk => ?_⟩
  · intro φ hφ
    have := key φ hφ
    rw [show a + (d - a) = d by ring] at this
    simp only [mul_sub, sum_sub_distrib] at this
    linarith
  · rw [min_eq_left (by linarith [above k hk, hl k hk] : d - a ≤ x k - a)]
    exact (UnequalPayers.lostTo_le (fun j hj => (hv j hj).le) (fun j hj => (hl j hj).le) _).trans less

theorem refusal_superior_iff {W : World} {C : Contract W} {refuse obey : C.Law}
    (hL : OnLots C (C.welfare refuse) (C.welfare obey) (univ : Finset (Fin 2)) ![p, q] ![a, x] ![d, y]) (hp : 0 < p)
    (hq : 0 ≤ q) (gains : a < d) (loses : y ≤ x) :
    C.Superior refuse obey ↔ (y ≤ a ∧ p * (d - a) ≤ q * (x - y) ∧ p * (d - a) ≤ q * (d - y)) ∧
      ¬ (p = q ∧ d = x ∧ d - a = x - y) := by
  have key := LossForLoss.loss_sup_iff (p := p) (q := q) (a := d) (b := x) (c := d - a) (h := x - y) hp hq
    (sub_pos.2 gains) (sub_nonneg.2 loses)
  simp only [sub_sub_cancel] at key
  rw [superior_iff hL, ← key]
  unfold Sup Weak
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  refine and_congr (forall₂_congr fun φ _ => ?_) (exists_congr fun φ => and_congr_right fun _ => ?_)
  · constructor <;> intro H <;> linarith
  · constructor <;> intro H <;> linarith

theorem safeguard_iff {e : ℝ} (he : 0 ≤ e) (he1 : e < 1) {c : ℝ} (hc : 0 < c) (falls : d ≤ a) (up : a ≤ x) :
    (∀ φ, Chooser φ → e * φ d + (1 - e) * φ x ≤ e * φ a + (1 - e) * φ (x - c)) ↔
      d ≤ x - c ∧ (1 - e) * c ≤ e * (a - d) := by
  have key := moved_up_iff (m := e) (n := 1 - e) (x := a) (L := a - d) (v := x) (L' := c) (by linarith) he hc
    (sub_nonneg.2 falls) up
  simpa only [sub_sub_cancel] using key

section Standing

variable {ι κ : Type*} {O : Finset ι} {I : Finset κ} {w o o' : ι → ℝ} {v u u' : κ → ℝ} {α : ℝ}

theorem lower_standing (hv : ∀ i ∈ I, 0 ≤ v i) (worse : ∀ i ∈ I, u i ≤ u' i) (h1 : α ≤ 1)
    (full : ∀ φ, Chooser φ → ∑ i ∈ O, w i * φ (o' i) + ∑ i ∈ I, v i * φ (u' i) ≤
      ∑ i ∈ O, w i * φ (o i) + ∑ i ∈ I, v i * φ (u i)) :
    ∀ φ, Chooser φ → ∑ i ∈ O, w i * φ (o' i) + α * ∑ i ∈ I, v i * φ (u' i) ≤
      ∑ i ∈ O, w i * φ (o i) + α * ∑ i ∈ I, v i * φ (u i) := by
  intro φ hφ
  have h2 : ∑ i ∈ I, v i * φ (u i) ≤ ∑ i ∈ I, v i * φ (u' i) :=
    sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hφ.1 (worse i hi)) (hv i hi)
  have h3 := mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 h2)
  linarith [full φ hφ]

theorem protected_at_full (hv : ∀ i ∈ I, 0 ≤ v i) (worse : ∀ i ∈ I, u i ≤ u' i) (h1 : α ≤ 1)
    (lower : ∀ φ, Chooser φ → ∑ i ∈ O, w i * φ (o i) + α * ∑ i ∈ I, v i * φ (u i) ≤
      ∑ i ∈ O, w i * φ (o' i) + α * ∑ i ∈ I, v i * φ (u' i)) :
    ∀ φ, Chooser φ → ∑ i ∈ O, w i * φ (o i) + ∑ i ∈ I, v i * φ (u i) ≤
      ∑ i ∈ O, w i * φ (o' i) + ∑ i ∈ I, v i * φ (u' i) := by
  intro φ hφ
  have h2 : ∑ i ∈ I, v i * φ (u i) ≤ ∑ i ∈ I, v i * φ (u' i) :=
    sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hφ.1 (worse i hi)) (hv i hi)
  have h3 := mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 h2)
  linarith [lower φ hφ]

end Standing

example : (∀ φ, Chooser φ → 1 * φ (5 - 6) + 3 * φ 8 ≤ 1 * φ 5 + 3 * φ (8 - 2)) ∧
    ¬ ∀ φ, Chooser φ → 1 * φ (5 - 3) + 1 * φ 0 ≤ 1 * φ 5 + 1 * φ (0 - 2) :=
  ⟨(moved_up_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num), fun h => by
    have := ((moved_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1 h).1
    norm_num at this⟩

example : (∀ φ, Chooser φ → 1 * φ 4 + 1 * φ 3 ≤ 1 * φ (39 / 10) + 1 * φ 6) ∧
    ∀ φ, Chooser φ → 1 * φ (-5) + 1 * φ 6 ≤ 1 * φ 0 + 1 * φ 4 :=
  ⟨(refused_of_no_smaller (by norm_num) le_rfl (by norm_num) (by norm_num)).2 (by norm_num),
    (carried_out_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num)⟩

example : ∀ φ, Chooser φ → 1 * φ (-5) + ∑ j : Fin 2, 1 * φ (![6, 3] j) ≤ 1 * φ 0 + ∑ j : Fin 2, 1 * φ (![6, 3] j - ![2, 1] j) :=
  carried_out_many (J := univ) (v := fun _ : Fin 2 => 1) (by norm_num) (by norm_num) (fun _ _ => one_pos)
    (fun j _ => by fin_cases j <;> norm_num) (fun j _ => by fin_cases j <;> norm_num)
    (by norm_num [Fin.sum_univ_two])

example : (∀ φ, Chooser φ → 1 / 20 * φ (-27) + (1 - 1 / 20) * φ 5 ≤ 1 / 20 * φ 5 + (1 - 1 / 20) * φ (5 - 1)) ∧
    ¬ ∀ φ, Chooser φ → 1 / 100 * φ (-27) + (1 - 1 / 100) * φ 5 ≤ 1 / 100 * φ 5 + (1 - 1 / 100) * φ (5 - 1) :=
  ⟨(safeguard_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl).2 (by norm_num), fun h => by
    have := ((safeguard_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl).1 h).2
    norm_num at this⟩

def exDirective (l : Bool) (_ : Fin 3) (b : Fin 5) : ℝ :=
  if b = 0 then (if l then 4 else 3) else if b = 1 then (if l then 3 else 6) else 9

example : (SmallTable.mk exDirective).Superior false true := by
  have hL : OnLots (SmallTable.mk exDirective) ((SmallTable.mk exDirective).welfare false)
      ((SmallTable.mk exDirective).welfare true) (univ : Finset (Fin 2)) ![1, 1] ![3, 6] ![4, 3] := by
    refine ⟨fun _ => 3, fun _ φ => 9 * φ 9, Filter.Eventually.of_forall fun T => ⟨by norm_num, fun φ => ?_⟩⟩
    rw [SmallTable.valueP_eq, SmallTable.valueP_eq]
    show ∑ s : Fin 3, ∑ b : Fin 5, φ (exDirective false s b) = _ ∧ ∑ s : Fin 3, ∑ b : Fin 5, φ (exDirective true s b) = _
    constructor <;> simp [Fin.sum_univ_succ, exDirective] <;> ring
  exact (refusal_superior_iff hL (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
    ⟨⟨by norm_num, by norm_num, by norm_num⟩, by norm_num⟩

example : ∀ φ, Chooser φ → ∑ _i : Fin 1, 1 * φ ((0 : ℝ) - 4) + 1 / 10 * ∑ _i : Fin 1, 1 * φ (5 : ℝ) ≤
    ∑ _i : Fin 1, 1 * φ (0 : ℝ) + 1 / 10 * ∑ _i : Fin 1, 1 * φ ((5 : ℝ) - 1) :=
  lower_standing (fun _ _ => zero_le_one) (fun _ _ => by norm_num) (by norm_num) (by
    intro φ hφ
    have := (moved_up_iff (m := 1) (n := 1) (x := 0) (L := 4) (v := 5) (L' := 1) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).2 (by norm_num) φ hφ
    simpa using this)

example : ∀ φ, Chooser φ → 1 * φ 5 + 1 * φ 1 ≤ 1 * φ 2 + 1 * φ 9 :=
  (refused_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num)

example : ∀ φ, Chooser φ → ∑ _i : Fin 1, 1 * φ 9 + ∑ _i : Fin 1, 1 * φ 0 ≤ ∑ _i : Fin 1, 1 * φ 8 + ∑ _i : Fin 1, 1 * φ 5 :=
  protected_at_full (O := univ) (I := univ) (w := fun _ => 1) (v := fun _ => 1) (o := fun _ => 9) (o' := fun _ => 8) (u := fun _ => 0)
    (u' := fun _ => 5) (α := 1 / 2) (fun _ _ => zero_le_one) (fun _ _ => by norm_num) (by norm_num) fun φ hφ => by
      have := (LossForLoss.loss_iff (p := 1) (q := 1 / 2) (a := 9) (c := 1) (b := 5) (h := 5) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)).2 (by norm_num) φ hφ
      norm_num at this
      simp only [univ_unique, sum_singleton]
      linarith

end Lex.DangerMoved
