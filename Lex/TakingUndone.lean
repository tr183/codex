import Lex.ForceFormula

namespace Lex.TakingUndone

open Finset FiniteLots Contract AttackersLoss ForceFormula

section Contract

variable {W : World} {C : Contract W} {taker victim : W.Being} {L : ℝ} {stays undone : C.Law}

theorem undo_superior (h : Abuse C taker victim 0 L stays undone) (ht : W.actor taker) (hL : 0 < L) : C.Superior undone stays :=
  superior_of_paretoBetter (h.paretoBetter ht le_rfl hL)

theorem undo_stands (h : Abuse C taker victim 0 L stays undone) (ht : W.actor taker) (hL : 0 < L) (hf : undone ∈ C.feasible) : ¬ C.Justified stays :=
  h.not_justified ht le_rfl hL hf

theorem undo_superior_full (N : NeededForce C) (h : Abuse C taker victim 0 L stays undone) (ht : W.actor taker) (hL : 0 < L)
    (h1 : ∀ s b, N.loss undone s b = 0) (h2 : ∀ s b, N.loss stays s b = 0) : SuperiorP C (N.full undone) (N.full stays) :=
  (AttackersLoss.superior_iff_full N h1 h2).1 (undo_superior h ht hL)

theorem undo_part (c : Count C) (hle : ∀ s b, c stays s b ≤ c undone s b) (hv : ∃ s, c stays s victim < c undone s victim) : SuperiorP C (c undone) (c stays) :=
  superiorP_of_le hle ⟨hv.choose, victim, hv.choose_spec⟩

end Contract

variable {p q x y z g L c : ℝ}

theorem undo_if_counted_iff (hp : 0 < p) (hq : 0 < q) (hg : 0 < g) (hL : 0 < L) :
    Weak univ ![p, q] ![y, x] ![y - L, x + g] ↔ y - L ≤ x ∧ q * g ≤ p * (min y (x + g) - (y - L)) := by
  rw [trade_weak hp hq (by linarith) (by linarith), add_sub_cancel_left]

theorem undo_if_counted_rich (hg : 0 < g) (hL : 0 < L) (h : y ≤ x) : Weak univ ![1, 1] ![y, x] ![y - L, x + g] ↔ g ≤ L := by
  rw [undo_if_counted_iff one_pos one_pos hg hL, min_eq_left (by linarith)]
  constructor
  · rintro ⟨-, h'⟩; linarith
  · intro h'; constructor <;> linarith

theorem undo_cost_iff (hp : 0 < p) (hq : 0 < q) (hL : 0 < L) (hc : 0 < c) :
    Weak univ ![p, q] ![y, z - c] ![y - L, z] ↔ y - L ≤ z - c ∧ q * c ≤ p * (min y z - (y - L)) := by
  rw [trade_weak hp hq (by linarith) (by linarith), sub_sub_cancel]

theorem undo_cost_level (hL : 0 < L) (hc : 0 < c) : Weak univ ![1, 1] ![y, y - c] ![y - L, y] ↔ c ≤ L := by
  rw [undo_cost_iff one_pos one_pos hL hc, min_self]
  constructor
  · rintro ⟨h, -⟩; linarith
  · intro h; constructor <;> linarith

theorem leave_iff (hp : 0 < p) (hq : 0 < q) (hL : 0 < L) (hc : 0 < c) :
    Weak univ ![p, q] ![y - L, z] ![y, z - c] ↔ z - c ≤ y - L ∧ p * L ≤ q * (min z y - (z - c)) := by
  have e : Weak univ ![p, q] ![y - L, z] ![y, z - c] ↔ Weak univ ![q, p] ![z, y - L] ![z - c, y] := by
    refine forall₂_congr fun φ _ => ?_
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor <;> intro h <;> linarith
  rw [e, trade_weak hq hp (by linarith) (by linarith), sub_sub_cancel]

theorem leave_cost (hp : 0 < p) (hq : 0 < q) (hL : 0 < L) (hc : 0 < c) (h : Weak univ ![p, q] ![y - L, z] ![y, z - c]) : p * L ≤ q * c :=
  ((leave_iff hp hq hL hc).1 h).2.trans (mul_le_mul_of_nonneg_left (by linarith [min_le_left z y]) hq.le)

theorem undo_divided (hp : 0 < p) (hq : 0 < q) (hL : 0 < L) (hc : 0 < c) (h : z - c < y - L) (h' : q * c < p * L) :
    ¬ Weak univ ![p, q] ![y, z - c] ![y - L, z] ∧ ¬ Weak univ ![p, q] ![y - L, z] ![y, z - c] :=
  ⟨fun hw => absurd ((undo_cost_iff hp hq hL hc).1 hw).1 (not_le.2 h), fun hw => absurd (leave_cost hp hq hL hc hw) (not_le.2 h')⟩

example : ¬ Weak univ ![1, 1] ![(10 : ℝ), 5 - 1] ![10 - 2, 5] ∧ ¬ Weak univ ![1, 1] ![(10 : ℝ) - 2, 5] ![10, 5 - 1] :=
  undo_divided one_pos one_pos two_pos one_pos (by norm_num) (by norm_num)

end Lex.TakingUndone
