import Lex.BareCourtTax
import Lex.BareDuties

namespace Lex.BareTaxAsPrinted

open Finset Contract BareAnyTwo BareReform BareTaxByClass BareCourtTax

variable {W : World} {C : Contract W} {l l' : C.Law}

theorem tax_of_K3_1 (R : Courts.Reform C l l') (hp : R.Progressive) (hlow : R.Lowers) (hg : 0 < R.gain) : C.Superior l' l ↔ R.burden ≤ R.gain := by
  classical
  have hS : ∀ {x}, x ∈ R.parties.disjUnion R.payers R.disjoint ↔ x ∈ R.parties ∨ x ∈ R.payers := fun {x} => Finset.mem_disjUnion
  let a : C.State → W.Being → ℝ := fun s x => if x ∈ R.payers then C.welfare l s x else C.welfare l' s x
  have aP : ∀ s, ∀ x ∈ R.parties, a s x = C.welfare l' s x := fun s x hx => ite_eq_right (Finset.disjoint_left.1 R.disjoint hx)
  have aQ : ∀ s, ∀ x ∈ R.payers, a s x = C.welfare l s x := fun s x hx => ite_eq_left hx
  have m : ∀ (E : C.State → W.Being → Prop) x, Courts.mass C E x = ∑ s ∈ C.states, C.prob s * if E s x then (1 : ℝ) else 0 := fun E x => by
    unfold Courts.mass; exact Finset.sum_congr rfl fun s _ => by split_ifs <;> simp
  have ownP : ∀ x ∈ R.parties, own C a (C.welfare l) x = R.L x * (Courts.mass C R.wrong x - Courts.mass C R.wrong' x) := fun x hx => by
    rw [m, m, ← Finset.sum_sub_distrib, Finset.mul_sum]
    unfold own
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [aP s x hx, R.party_l s x hx, R.party_l' s x hx]; split_ifs <;> ring
  have hW : Within C (R.parties.disjUnion R.payers R.disjoint) (fun _ : Unit => R.t) (fun _ => R.t) (fun _ => ()) (fun _ _ => ()) (fun _ _ => ())
      (C.welfare l) a a (C.welfare l') := by
    refine ⟨fun x hx => ?_, fun s x _ => ⟨le_rfl, fun h => absurd h (lt_irrefl _)⟩, fun s x hx => ?_⟩
    · rcases hS.1 hx with hx | hx
      · refine Or.inr ⟨R.w x - R.L x, R.w x, by linarith [R.L_nonneg x hx], fun s => ⟨?_, ?_⟩,
          Or.inl ⟨by linarith [R.L_nonneg x hx, R.w_le x hx], R.w_le x hx, ?_⟩⟩
        · rw [R.party_l s x hx]; split_ifs <;> simp
        · rw [aP s x hx, R.party_l' s x hx]; split_ifs <;> simp
        · rw [ownP x hx]; exact mul_nonneg (R.L_nonneg x hx) (sub_nonneg.2 (hlow x hx))
      · exact Or.inl fun s => by rw [aQ s x hx]; exact ⟨fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _)⟩
    · rcases hS.1 hx with hx | hx
      · rw [aP s x hx]; exact ⟨le_rfl, fun h => absurd h (lt_irrefl _)⟩
      · rw [aQ s x hx]; exact ⟨R.payer_le hx, fun h => ⟨hp s x hx, (hp s x hx).trans h.le⟩⟩
  have e1 : ∀ n : Unit, spared C (R.parties.disjUnion R.payers R.disjoint) (fun _ => ()) (fun _ _ => ()) (C.welfare l) a a n = R.gain := fun n => by
    unfold spared Courts.Reform.gain
    rw [Finset.sum_eq_zero (s := (C.states ×ˢ _).filter _) fun i _ => by simp, add_zero, Finset.filter_true_of_mem fun _ _ => rfl,
      Finset.sum_disjUnion, Finset.sum_eq_zero (s := R.payers) fun x hx => by
        unfold own; rw [Finset.sum_eq_zero fun s _ => by rw [aQ s x hx, sub_self, mul_zero], mul_zero], add_zero]
    exact Finset.sum_congr rfl fun x hx => by rw [ownP x hx]; ring
  have e2 : ∀ n : Unit, paid C (R.parties.disjUnion R.payers R.disjoint) (fun _ _ => ()) a (C.welfare l') n = R.burden := fun n => by
    unfold paid Courts.Reform.burden
    rw [Finset.filter_true_of_mem fun _ _ => rfl, Finset.sum_product_right, Finset.sum_disjUnion,
      Finset.sum_eq_zero (s := R.parties) fun x hx => Finset.sum_eq_zero fun s _ => by rw [aP s x hx, sub_self, mul_zero], zero_add]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [aQ s x hx, R.payer_l' s x hx]; ring
  have lev : ∀ s, ∀ x ∈ R.parties, C.welfare l s x ≤ R.t ∧ C.welfare l' s x ≤ R.t := fun s x hx => by
    rw [R.party_l s x hx, R.party_l' s x hx]
    constructor <;> split_ifs <;> linarith [R.L_nonneg x hx, R.w_le x hx]
  have low : 0 < ∑ i ∈ C.states ×ˢ (R.parties.disjUnion R.payers R.disjoint), C.prob i.1 * C.chance i.2 * (min (a i.1 i.2) R.t - min (C.welfare l i.1 i.2) R.t) := by
    refine lt_of_lt_of_eq hg ?_
    rw [Finset.sum_product_right, Finset.sum_disjUnion, Finset.sum_eq_zero (s := R.payers) fun x hx => Finset.sum_eq_zero fun s _ => by rw [aQ s x hx, sub_self, mul_zero], add_zero]
    unfold Courts.Reform.gain
    refine Finset.sum_congr rfl fun x hx => ?_
    have := ownP x hx
    unfold own at this
    rw [show C.chance x * R.L x * (Courts.mass C R.wrong x - Courts.mass C R.wrong' x) = C.chance x * (R.L x * (Courts.mass C R.wrong x - Courts.mass C R.wrong' x)) by ring,
      ← this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [aP s x hx, min_eq_left (lev s x hx).1, min_eq_left (lev s x hx).2]; ring
  have key := one_class_iff (C := C) (l := l) (l' := l') (S := R.parties.disjUnion R.payers R.disjoint) (lo := R.t) (hi := R.t) (a := a) (r := a)
    (fun s x hx => by rw [hS, not_or] at hx; exact R.other s x hx.1 hx.2) hW (by rw [e1]; exact hg)
    ⟨R.t, fun s x hx hlt => by
      rcases hS.1 hx with hx | hx
      · rw [aP s x hx] at hlt; exact absurd hlt (lt_irrefl _)
      · exact hp s x hx, low⟩
  rwa [e1, e2] at key

open SmallTable BareDuties in

theorem rise_must_count : (∀ s, rec4 true s 3 = 9 ∧ rec4 false s 3 = 10) ∧ (∀ k s b, b ≠ 3 → b ≠ 4 → rec4 k s b ≤ 5) ∧
    (∀ s, rec4 false s 1 = 2 ∧ rec4 true s 1 = 5 ∧ rec4 false s 2 = 2 ∧ rec4 true s 2 = 5 ∧ rec4 false s 0 = 1 ∧ rec4 true s 0 = 0 ∧ rec4 false s 4 = rec4 true s 4) ∧
      0 < net (mk rec4) Finset.univ ((mk rec4).welfare true) ((mk rec4).welfare false) ∧ ¬ (mk rec4).Prefers true false := by
  refine ⟨fun s => ?_, fun k s b h3 h4 => ?_, fun s => ?_, rise_blocks.1, rise_blocks.2⟩
  · constructor <;> simp [rec4]
  · unfold rec4; rw [ite_eq_right h3, ite_eq_right h4]; split_ifs <;> norm_num
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [rec4]

end Lex.BareTaxAsPrinted

#print axioms Lex.BareTaxAsPrinted.tax_of_K3_1
#print axioms Lex.BareTaxAsPrinted.rise_must_count
