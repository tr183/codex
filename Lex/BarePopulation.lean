import Lex.Population
import Lex.Representation
import Lex.ConstPremises
import Lex.Freedom
import Lex.BareHazard

namespace Lex.BarePopulation

open Finset Filter Contract Lex.Representation

variable {W : World} {C : Contract W}

theorem neverCreated_always (C : Contract W) (z : ℝ) : Nonempty (Population.NeverCreated C z) :=
  ⟨⟨fun _ _ => True, fun _ _ _ h => absurd trivial h⟩⟩

theorem created_of_ne {z : ℝ} (N : Population.NeverCreated C z) {l : C.Law} {s : C.State} {b : W.Being}
    (h : C.welfare l s b ≠ z) : N.created l b := by_contra fun hn => h (N.absent l s b hn)

theorem value_eq_cl_all (z : ℝ) (T : ℕ) (φ : ℝ → ℝ) (l : C.Law) :
    C.value T φ l = (∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * (φ (C.welfare l s b) - φ z)) +
      (∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b) * φ z := by
  unfold Contract.value
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b _ => by ring

theorem creation_rejected {lC lN : C.Law} {b : W.Being} (hN : lN ∈ C.feasible)
    (hle : ∀ s, C.welfare lC s b ≤ C.welfare lN s b) (hlt : ∃ s, C.welfare lC s b < C.welfare lN s b)
    (hrest : ∀ s c, c ≠ b → C.welfare lC s c ≤ C.welfare lN s c) : C.Superior lN lC ∧ ¬ C.Justified lC := by
  have hs := superior_of_paretoBetter (Contract.paretoBetter_of_one hrest hle hlt)
  exact ⟨hs, fun h => h.2 lN hN hs⟩

theorem extinction_rejected {lK lE : C.Law} {S : Finset W.Being} (hK : lK ∈ C.feasible)
    (hge : ∀ s, ∀ b ∈ S, C.welfare lE s b ≤ C.welfare lK s b)
    (hgt : ∃ s, ∃ b ∈ S, C.welfare lE s b < C.welfare lK s b)
    (hrest : ∀ s b, b ∉ S → C.welfare lE s b ≤ C.welfare lK s b) : ¬ C.Justified lE := by
  classical
  obtain ⟨s, b, -, h⟩ := hgt
  exact Contract.not_justified_of_better hK
    (fun s b => if hb : b ∈ S then hge s b hb else hrest s b hb) ⟨s, b, h⟩

theorem wOut_mono (P : W.Being → Prop) : Monotone (wOut C P) := by
  classical
  intro T T' h
  unfold wOut
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun b hb => ?_) fun b _ _ => (C.chance_pos b).le
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hb
  exact Finset.mem_filter.2 ⟨W.mem_upto.2 ((W.mem_upto.1 h1).trans h), h2⟩

theorem permanent_loss_iff [Nonempty C.State] {l l' : C.Law} {a c g L : ℝ} (h : TwoGroup C (Present W) l l' a c g L)
    (hQ : ∃ b, ¬ Present W b) :
    C.Superior l' l ↔ ∃ T, g * wIn C (Present W) 0 ≤ L * wOut C (Present W) T := by
  rw [h.superior_iff hQ]
  constructor
  · intro hev
    obtain ⟨T, hT⟩ := hev.exists
    exact ⟨T, by rwa [wIn_present] at hT⟩
  · rintro ⟨T, hT⟩
    refine eventually_atTop.2 ⟨T, fun T' h' => ?_⟩
    rw [wIn_present]
    exact hT.trans (mul_le_mul_of_nonneg_left (wOut_mono _ h') h.loss.le)

theorem span_of_everyLater (hW : EveryLaterHuman W) {g L : ℝ} (hL : 0 < L) :
    ∃ T, g * wIn C (Present W) 0 ≤ L * wOut C (Present W) T := by
  obtain ⟨T, hT⟩ := (wOut_unbounded (C := C) hW (g * wIn C (Present W) 0 / L)).exists
  exact ⟨T, by rw [div_lt_iff₀ hL] at hT; linarith⟩

theorem repeal_rejected_of_span {lR lK : C.Law} {m : ℝ} {T₀ : ℕ} (hR : Regressive C lR lK m)
    (hlater : ∀ s b, T₀ < W.gen b → C.welfare lR s b ≤ C.welfare lK s b)
    (hloss : ∃ s b, C.welfare lR s b < C.welfare lK s b) (hnet : netGain C lR lK T₀ ≤ 0) : C.Superior lK lR := by
  classical
  refine (superior_iff_of_regressive hR hloss).2 (eventually_atTop.2 ⟨T₀, fun T hT => ?_⟩)
  refine le_trans ?_ hnet
  unfold netGain
  refine Finset.sum_le_sum fun s _ => ?_
  have hsub : W.upto T₀ ⊆ W.upto T := fun b hb => W.mem_upto.2 ((W.mem_upto.1 hb).trans hT)
  rw [← Finset.sum_sdiff hsub]
  refine add_le_of_nonpos_left (Finset.sum_nonpos fun b hb => ?_)
  have hg : T₀ < W.gen b := by
    have := (Finset.mem_sdiff.1 hb).2
    rw [W.mem_upto] at this
    exact not_le.1 this
  exact mul_nonpos_of_nonneg_of_nonpos (C.weight_pos s b).le (by linarith [hlater s b hg])

theorem repeal_not_justified_of_span {lR lK : C.Law} {m : ℝ} {T₀ : ℕ} (hK : lK ∈ C.feasible)
    (hR : Regressive C lR lK m) (hlater : ∀ s b, T₀ < W.gen b → C.welfare lR s b ≤ C.welfare lK s b)
    (hloss : ∃ s b, C.welfare lR s b < C.welfare lK s b) (hnet : netGain C lR lK T₀ ≤ 0) : ¬ C.Justified lR :=
  fun h => h.2 lK hK (repeal_rejected_of_span hR hlater hloss hnet)

theorem discounting_iff [Nonempty C.State] {l l' : C.Law} {a c g L : ℝ} (h : TwoGroup C (Present W) l l' a c g L)
    (δ : ℝ) (T : ℕ) :
    0 < discGain C δ l l' T ↔ L * laterDisc C δ T < g * wIn C (Present W) 0 := by
  rw [h.discGain_eq, wIn_present, mul_pos_iff_of_pos_left Contract.mass_pos, sub_pos]

theorem disc_of_perGen {κ δ g L : ℝ} (hκ : PerGen C κ) (h0 : 0 ≤ δ) (h1 : δ < 1) (hL : 0 ≤ L)
    (hbig : L * (κ / (1 - δ)) < g * wIn C (Present W) 0) (T : ℕ) :
    L * laterDisc C δ T < g * wIn C (Present W) 0 :=
  (mul_le_mul_of_nonneg_left (laterDisc_le hκ h0 h1 T) hL).trans_lt hbig

theorem underprovides_iff [Nonempty C.State] {l l' : C.Law} {a c g L : ℝ} (h : TwoGroup C (Present W) l l' a c g L)
    (hQ : ∃ b, ¬ Present W b) (δ : ℝ) :
    ((∀ T, 0 < discGain C δ l l' T) ∧ C.Superior l' l) ↔
      (∀ T, L * laterDisc C δ T < g * wIn C (Present W) 0) ∧
        ∃ T, g * wIn C (Present W) 0 ≤ L * wOut C (Present W) T := by
  rw [permanent_loss_iff h hQ]
  exact and_congr_left fun _ => forall_congr' fun T => discounting_iff h δ T

namespace Models

open Representation.Models

theorem no_everyLater_B : ¬ EveryLaterHuman worldB := by
  intro h
  obtain ⟨b, hb, -⟩ := h 2 (by norm_num)
  fin_cases b <;> simp [genB] at hb

noncomputable def oneB (l : Bool) (_ : Fin 2) (b : Fin 2) : ℝ := if l = true then (if b = 0 then 2 else 0) else 1

theorem oneB_bounds : (∀ l s b, 0 ≤ oneB l s b) ∧ ∀ l s b, oneB l s b ≤ 4 := by
  constructor <;> intro l s b <;> unfold oneB <;> split_ifs <;> norm_num

noncomputable abbrev contractOne : Contract worldB := (specB oneB oneB_bounds.1 oneB_bounds.2).contract

theorem wOutOne {T : ℕ} (hT : 1 ≤ T) : wOut contractOne (Present worldB) T = 1 := by
  unfold wOut
  rw [uptoB hT, Finset.sum_filter, Fin.sum_univ_two]
  norm_num [Present, genB]

theorem wInOne {T : ℕ} (hT : 1 ≤ T) : wIn contractOne (Present worldB) T = 1 := by
  unfold wIn
  rw [uptoB hT, Finset.sum_filter, Fin.sum_univ_two]
  norm_num [Present, genB]

open Classical in
theorem one_twoGroup : TwoGroup contractOne (Present worldB) true false 1 1 1 1 where
  le := le_rfl
  gain := zero_le_one
  loss := one_pos
  law s b := by
    show oneB true s b = _
    fin_cases b <;> norm_num [oneB, Present, genB]
  alt s b := by
    show oneB false s b = _
    fin_cases b <;> norm_num [oneB, Present, genB]

theorem one_later_enough : ¬ EveryLaterHuman worldB ∧ contractOne.Superior false true := by
  refine ⟨no_everyLater_B, (permanent_loss_iff one_twoGroup ⟨(1 : Fin 2), by simp [Present, genB]⟩).2 ⟨1, ?_⟩⟩
  rw [← wIn_present (C := contractOne) 1, wInOne le_rfl, wOutOne le_rfl]

noncomputable def tipB (l : Bool) (_ : Fin 2) (b : Fin 2) : ℝ := if l = true then (if b = 0 then 3 / 2 else 0) else 1

theorem tipB_bounds : (∀ l s b, 0 ≤ tipB l s b) ∧ ∀ l s b, tipB l s b ≤ 4 := by
  constructor <;> intro l s b <;> unfold tipB <;> split_ifs <;> norm_num

noncomputable abbrev contractTip : Contract worldB := (specB tipB tipB_bounds.1 tipB_bounds.2).contract

theorem uptoB0 : worldB.upto 0 = {(0 : Fin 2)} := by
  ext b
  rw [World.mem_upto, Finset.mem_singleton]
  fin_cases b <;> simp [genB]

theorem tip_rejected : contractTip.Superior false true := by
  refine BareHazard.late_loss_superior (C := contractTip) (t := 1) (a := 1) (L := 2) (N := 0) (T₀ := 1) (by norm_num)
    zero_le_one (fun s b => le_of_eq rfl) (fun b hb => ?_) (fun b hb => ?_) ?_
  · show ∑ s : Fin 2, (1 : ℝ) * (tipB true s b - 1) ≤ 1
    fin_cases b
    · norm_num [tipB]
    · exact absurd hb (by simp [genB])
  · show ∑ s : Fin 2, (1 : ℝ) * (tipB true s b - 1) ≤ -2
    fin_cases b
    · exact absurd hb (by simp [genB])
    · norm_num [tipB]
  · rw [uptoB0, uptoB le_rfl, Finset.sum_singleton, Fin.sum_univ_two]
    show (1 : ℝ) * 1 < 2 * (1 + 1 - 1)
    norm_num

example : 0 < discGain contractOne (1 / 2) true false 1 := by
  rw [discounting_iff one_twoGroup, ← wIn_present (C := contractOne) 1, wInOne le_rfl]
  have e : laterDisc contractOne (1 / 2) 1 = 1 / 2 := by
    unfold laterDisc
    rw [uptoB le_rfl, Finset.sum_filter, Fin.sum_univ_two]
    norm_num [Present, genB]
  rw [e]; norm_num

example : ¬ ∃ T, (3 : ℝ) * 1 ≤ 1 * wOut contractFinite (Present worldB) T := by
  rintro ⟨T, hT⟩
  have h1 : wOut contractFinite (Present worldB) T ≤ 1 := by
    rw [← wOutFinite (T := max T 1) (le_max_right _ _)]
    exact wOut_mono _ (le_max_left _ _)
  linarith

example (T : ℕ) (l : Population.CoreModel.CC.Law) : Population.CoreModel.CC.value T id l =
    (∑ s ∈ Population.CoreModel.CC.states, ∑ b ∈ World.upto _ T,
      Population.CoreModel.CC.prob s * Population.CoreModel.CC.chance b * (id (Population.CoreModel.CC.welfare l s b) - id 2)) +
      (∑ s ∈ Population.CoreModel.CC.states, ∑ b ∈ World.upto _ T,
        Population.CoreModel.CC.prob s * Population.CoreModel.CC.chance b) * id 2 := value_eq_cl_all 2 T id l

end Models

end Lex.BarePopulation
