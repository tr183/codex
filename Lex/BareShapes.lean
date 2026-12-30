import Lex.BareAnyTwo
import Lex.PersonalRights
import Lex.SmallTable

namespace Lex.BareShapes

open Finset Contract BareAnyTwo

variable {W : World} {C : Contract W} {lS lR : C.Law} {G : Finset W.Being} {o : W.Being}

open Classical in

noncomputable def used (C : Contract W) (G : Finset W.Being) (o : W.Being) (lS lR : C.Law) : ℝ :=
  ∑ s ∈ C.states with ¬ C.bad s o, C.prob s * ∑ b ∈ G, C.chance b * (C.welfare lS s b - C.welfare lR s b)

open Classical in

noncomputable def abused (C : Contract W) (G : Finset W.Being) (o : W.Being) (lS lR : C.Law) : ℝ :=
  ∑ s ∈ C.states with C.bad s o, C.prob s * ∑ b ∈ G, C.chance b * (C.welfare lR s b - C.welfare lS s b)

theorem net_rule : net C G (C.welfare lR) (C.welfare lS) = abused C G o lS lR - used C G o lS lR := by
  classical
  unfold net used abused
  rw [Finset.sum_product, ← Finset.sum_filter_add_sum_filter_not C.states (fun s => C.bad s o), sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  congr 1 <;> refine Finset.sum_congr rfl fun s _ => ?_
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  · rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring

theorem rule_prefers_iff (ho : ∀ s b, b ∉ G → C.welfare lR s b = C.welfare lS s b)
    (hb : Borne (C := C) (C.welfare lR) (C.welfare lS)) :
    C.Prefers lR lS ↔ used C G o lS lR ≤ abused C G o lS lR := by
  rw [prefers_iff_net ho hb, net_rule (o := o), sub_nonneg]

theorem rule_superior (ho : ∀ s b, b ∉ G → C.welfare lR s b = C.welfare lS s b)
    (hb : Borne (C := C) (C.welfare lR) (C.welfare lS)) (h : used C G o lS lR < abused C G o lS lR) : C.Superior lR lS :=
  superior_of_net ho hb (by rw [net_rule (o := o)]; linarith)

theorem rule_superior_of_bound (ho : ∀ s b, b ∉ G → C.welfare lR s b = C.welfare lS s b)
    (hb : Borne (C := C) (C.welfare lR) (C.welfare lS)) (hact : W.actor o) {u a : ℝ} (hu : 0 ≤ u) (ha : 0 < a)
    (h1 : used C G o lS lR ≤ (mass C - pBad C o) * u) (h2 : pBad C o * a ≤ abused C G o lS lR)
    (hp : u / (u + a) < pBad C o / mass C) : C.Superior lR lS := by
  refine rule_superior (o := o) ho hb ?_
  have hm : 0 < mass C := (pBad_pos (C := C) hact).trans_le (Contract.pBad_le_mass (C := C) o)
  rw [div_lt_div_iff₀ (by linarith) hm] at hp
  nlinarith

theorem of_exception {A : ℝ} {hon : C.State → ℝ} (hE : Exception C lS lR o G A hon) :
    used C G o lS lR = honestTotal C o hon ∧ abused C G o lS lR = pBad C o * A := by
  classical
  constructor
  · unfold used honestTotal
    refine Finset.sum_congr (by congr) fun s hs => ?_
    rw [hE.good_net s (Finset.mem_filter.1 hs).2]
  · unfold abused pBad
    rw [Finset.sum_mul]
    refine Finset.sum_congr (by congr) fun s hs => ?_
    have h := hE.bad_net s (Finset.mem_filter.1 hs).2
    have e : ∑ b ∈ G, C.chance b * (C.welfare lR s b - C.welfare lS s b) =
        -∑ b ∈ G, C.chance b * (C.welfare lS s b - C.welfare lR s b) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [e, h, neg_neg]

variable {l l' : C.Law}

theorem borne_of_regressive {m : ℝ} (h : Regressive C l l' m) : Borne (C := C) (C.welfare l') (C.welfare l) := by
  intro s b s' b' h1 h2
  have a1 := (h s b).2 h1
  have a2 := (h s' b').1 h2
  exact ⟨by linarith, by linarith⟩

theorem superior_iff_net (ho : ∀ s b, b ∉ G → C.welfare l' s b = C.welfare l s b)
    (hb : Borne (C := C) (C.welfare l') (C.welfare l)) {s : C.State} {b : W.Being} (hbG : b ∈ G)
    (h1 : C.welfare l s b < C.welfare l' s b)
    (h2 : ∀ s' b', C.welfare l' s' b' < C.welfare l s' b' → C.welfare l s b < C.welfare l' s' b') :
    C.Superior l' l ↔ 0 ≤ net C G (C.welfare l') (C.welfare l) :=
  ⟨fun h => (prefers_iff_net ho hb).1 h.1, fun h => superior_of_balance ho hb h hbG h1 h2⟩

theorem not_superior_of_loser {s : C.State} {b : W.Being} {k : ℝ} (h1 : C.welfare l s b < C.welfare l' s b)
    (hk : C.welfare l s b < k) (h2 : ∀ s' b', C.welfare l' s' b' < C.welfare l s' b' → k ≤ C.welfare l' s' b') :
    ¬ C.Superior l l' := by
  classical
  intro hs
  have hle : ∀ s' b', min (C.welfare l s' b') k ≤ min (C.welfare l' s' b') k := fun s' b' => by
    rcases le_or_gt (C.welfare l s' b') (C.welfare l' s' b') with h | h
    · exact min_le_min_right _ h
    · rw [min_eq_right (h2 s' b' h)]
      exact min_le_right _ _
  obtain ⟨T, hT, hg⟩ := (hs.1.and (Filter.eventually_ge_atTop (W.gen b))).exists
  refine absurd (hT (fun x => min x k) (chooser_min k)) (not_le.2 ?_)
  unfold Contract.value
  refine Finset.sum_lt_sum (fun s' _ => Finset.sum_le_sum fun b' _ =>
    mul_le_mul_of_nonneg_left (hle s' b') (C.weight_pos s' b').le) ⟨s, C.mem_states s, ?_⟩
  refine Finset.sum_lt_sum (fun b' _ => mul_le_mul_of_nonneg_left (hle s b') (C.weight_pos s b').le)
    ⟨b, W.mem_upto.2 hg, mul_lt_mul_of_pos_left ?_ (C.weight_pos s b)⟩
  exact (min_le_left _ _).trans_lt (lt_min h1 hk)

theorem not_superior_of_regressive {m : ℝ} (h : Regressive C l l' m) (hl : ∃ s b, C.welfare l s b < C.welfare l' s b) :
    ¬ C.Superior l l' := by
  obtain ⟨s, b, h1⟩ := hl
  exact not_superior_of_loser h1 h1 fun s' b' h2 => ((h s b).2 h1).trans ((h s' b').1 h2)

section Examples

open SmallTable

def ex (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ :=
  if l then (if b = 2 then (if s = 0 then 0 else 5) else if b = 3 then ![6, 7, 8] s else 0)
  else (if b = 2 then 5 else if b = 3 then 6 else 0)

theorem ex_out (s : Fin 3) (b : Fin 5) (hb : b ∉ ({2, 3} : Finset (Fin 5))) :
    (mk ex).welfare false s b = (mk ex).welfare true s b := by
  show ex false s b = ex true s b
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
  simp [ex, hb.1, hb.2]

theorem ex_borne : Borne (C := mk ex) ((mk ex).welfare false) ((mk ex).welfare true) := by
  intro s b s' b' h1 h2
  change ex true s b < ex false s b at h1
  change ex false s' b' < ex true s' b' at h2
  show ex true s b ≤ ex false s' b' ∧ ex false s b ≤ ex true s' b'
  revert h1 h2
  fin_cases s <;> fin_cases b <;> norm_num [ex]
  fin_cases s' <;> fin_cases b' <;> norm_num [ex]

example : (mk ex).Superior false true := by
  classical
  refine rule_superior (o := (0 : Fin 5)) (G := {2, 3}) ex_out ex_borne ?_
  have b0 : GroupLift.Example.badE 0 0 := by decide
  have b1 : ¬ GroupLift.Example.badE 1 0 := by decide
  have b2 : ¬ GroupLift.Example.badE 2 0 := by decide
  have h1 : used (mk ex) {2, 3} (0 : Fin 5) true false = 3 := by
    unfold used
    rw [Finset.sum_filter]
    simp only
    refine (Fin.sum_univ_three _).trans ?_
    rw [ite_eq_right (not_not.2 b0), ite_eq_left b1, ite_eq_left b2]
    show (0 : ℝ) + 1 * ∑ b ∈ ({2, 3} : Finset (Fin 5)), 1 * (ex true 1 b - ex false 1 b) +
      1 * ∑ b ∈ ({2, 3} : Finset (Fin 5)), 1 * (ex true 2 b - ex false 2 b) = 3
    norm_num [ex]
  have h2 : abused (mk ex) {2, 3} (0 : Fin 5) true false = 5 := by
    unfold abused
    rw [Finset.sum_filter]
    simp only
    refine (Fin.sum_univ_three _).trans ?_
    rw [ite_eq_left b0, ite_eq_right b1, ite_eq_right b2]
    show (1 : ℝ) * ∑ b ∈ ({2, 3} : Finset (Fin 5)), 1 * (ex false 0 b - ex true 0 b) + 0 + 0 = 5
    norm_num [ex]
  rw [h1, h2]; norm_num

example : ¬ (mk ex).Superior true false := by
  have h0 : ex true 0 2 < ex false 0 2 := by norm_num [ex]
  refine not_superior_of_loser (s := (0 : Fin 3)) (b := (2 : Fin 5)) (k := ex false 0 2) h0 h0 fun s' b' h => ?_
  · change ex false s' b' < ex true s' b' at h
    show ex false 0 2 ≤ ex false s' b'
    revert h
    fin_cases s' <;> fin_cases b' <;> norm_num [ex]

end Examples

end Lex.BareShapes

#print axioms Lex.BareShapes.net_rule
#print axioms Lex.BareShapes.rule_prefers_iff
#print axioms Lex.BareShapes.rule_superior
#print axioms Lex.BareShapes.rule_superior_of_bound
#print axioms Lex.BareShapes.of_exception
#print axioms Lex.BareShapes.borne_of_regressive
#print axioms Lex.BareShapes.superior_iff_net
#print axioms Lex.BareShapes.not_superior_of_loser
#print axioms Lex.BareShapes.not_superior_of_regressive
