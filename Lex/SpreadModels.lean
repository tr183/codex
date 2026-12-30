import Lex.TransportMeans
import Lex.AbuseBound
import Lex.AveragedSureLevel

namespace Lex.SpreadModels

open Finset Filter Contract FiniteLots TransportMeans AbuseBound AveragedSureLevel
open Worlds.Four (mk mk_upto)
open HumanRights.Models (frAll)

example : ∀ φ, Chooser φ → ∑ i, (![1/2, 1/2] : Fin 2 → ℝ) i * φ ((![0, -4] : Fin 2 → ℝ) i) ≤
    ∑ j, (![1] : Fin 1 → ℝ) j * φ ((![-2] : Fin 1 → ℝ) j) :=
  weak_of_plan (π := fun _ _ => 1/2) (fun _ _ _ _ => by norm_num)
    (fun i _ => by fin_cases i <;> norm_num) (fun j _ => by fin_cases j; norm_num)
    (fun j _ => by fin_cases j; norm_num)

example : ∀ φ, Chooser φ → ∑ i, (1 : ℝ) * φ ((![-1, 3] : Fin 2 → ℝ) i + 2) + ∑ j, (1 : ℝ) * φ ((![-4, 0] : Fin 2 → ℝ) j) ≤
    ∑ i, (1 : ℝ) * φ ((![-1, 3] : Fin 2 → ℝ) i) + ∑ j, (1 : ℝ) * φ ((![-4, 0] : Fin 2 → ℝ) j + 4) :=
  alike_weak (v := fun _ => 1) (w := fun _ => 1) (f := fun _ => 2) (A := fun _ => 4) (m := 3) (fun _ _ => by norm_num)
    (fun _ _ => by norm_num) (by norm_num) (fun _ _ => by norm_num) (fun _ _ => by norm_num) fun z => by
    simp only [Finset.sum_filter, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    by_cases h0 : (-1 : ℝ) ≤ z <;> by_cases h1 : (3 : ℝ) ≤ z <;> by_cases h2 : (-4 : ℝ) ≤ z <;> by_cases h3 : (0 : ℝ) ≤ z
    all_goals simp only [h0, h1, h2, h3, ite_true, ite_false]
    all_goals linarith

theorem alike_needs_one_size : ¬ ∀ φ, Chooser φ →
    (φ (0 + 10) + φ (100 + 1)) + (φ 100 + φ 0) ≤ (φ 0 + φ 100) + (φ (100 + 10) + φ (0 + 1)) := by
  intro h
  have := h _ (chooser_min 10)
  norm_num at this

example : ∀ φ, Chooser φ → ∑ i, (2 : ℝ) * φ ((![0, 5] : Fin 2 → ℝ) i) + ∑ j, (1 : ℝ) * φ ((![0, 5] : Fin 2 → ℝ) j - 3) ≤
    ∑ i, (2 : ℝ) * φ ((![0, 5] : Fin 2 → ℝ) i - 1) + ∑ j, (1 : ℝ) * φ ((![0, 5] : Fin 2 → ℝ) j) :=
  class_weak (v := fun _ => 2) (w := fun _ => 1) (c := fun _ => 1) (H := fun _ => 3) (ρ := 2) (m := 1) (h := 3)
    (fun _ _ => by norm_num) (fun _ _ => by norm_num) (by norm_num) (fun _ _ => by norm_num) (fun _ _ => by norm_num)
    (by norm_num) (by norm_num) fun z => by
    simp only [Finset.sum_filter, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    by_cases h0 : (0 : ℝ) ≤ z <;> by_cases h1 : (5 : ℝ) ≤ z
    all_goals simp only [h0, h1, ite_true, ite_false]
    all_goals linarith

example : ¬ ∀ φ, Chooser φ → ∑ i, (4 : ℝ) * (1/2) * φ ((![0, 5] : Fin 2 → ℝ) i) +
      ∑ i, (1 : ℝ) * (1/2) * φ ((![0, 5] : Fin 2 → ℝ) i - 3) ≤
    ∑ i, (4 : ℝ) * (1/2) * φ ((![0, 5] : Fin 2 → ℝ) i - 1) + ∑ i, (1 : ℝ) * (1/2) * φ ((![0, 5] : Fin 2 → ℝ) i) := by
  rw [class_iff (I := univ) (u := fun _ : Fin 2 => (1/2 : ℝ)) (fun _ _ => by norm_num)
    ⟨0, Finset.mem_univ _, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num)]
  norm_num

example : ∀ φ, Chooser φ → ∑ i, (1 : ℝ) * φ ((![0, 4] : Fin 2 → ℝ) i - (10 - 8)) +
      ∑ j, (1 : ℝ) * φ ((![4, 0] : Fin 2 → ℝ) j - 8) ≤
    ∑ i, (1 : ℝ) * φ ((![0, 4] : Fin 2 → ℝ) i - (10 - 5)) + ∑ j, (1 : ℝ) * φ ((![4, 0] : Fin 2 → ℝ) j - 5) :=
  nearer_half_weak (v := fun _ => 1) (w := fun _ => 1) (fun _ _ => by norm_num) (fun z => by
    simp only [Finset.sum_filter, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    by_cases h0 : (0 : ℝ) ≤ z <;> by_cases h1 : (4 : ℝ) ≤ z
    all_goals simp only [h0, h1, ite_true, ite_false]
    all_goals linarith) (by norm_num)

example : Weak univ (fun _ : Fin 3 => (1 : ℝ)) (fun i => (![0, 0, 5] : Fin 3 → ℝ) i - 1)
    (fun i => (![0, 0, 5] : Fin 3 → ℝ) i - (![2, 0, 1] : Fin 3 → ℝ) i) :=
  common_charge_weak (by norm_num [Fin.sum_univ_three]) (fun z => by
    simp only [Finset.sum_filter, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    by_cases h0 : z ≤ 0 <;> by_cases h1 : z ≤ 5
    all_goals simp only [h0, h1, ite_true, ite_false]
    all_goals linarith) (fun _ _ => by norm_num)

example : Weak univ (fun _ : Fin 2 => (1 : ℝ)) (fun i => (![0, 5] : Fin 2 → ℝ) i + 2)
    (fun i => (![0, 5] : Fin 2 → ℝ) i + (![1, 3] : Fin 2 → ℝ) i) :=
  common_level_weak (by norm_num [Fin.sum_univ_two]) (by
    simp only [Fin.forall_fin_two, Finset.mem_univ, forall_const, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num) (fun _ _ => by norm_num)

example : Weak univ (fun _ : Fin 2 => (1 : ℝ)) (fun i => (![10, 30] : Fin 2 → ℝ) i - (![1, 3] : Fin 2 → ℝ) i)
    (fun i => (![10, 30] : Fin 2 → ℝ) i - 2) :=
  rising_charge_weak (by norm_num [Fin.sum_univ_two]) (by
    simp only [Fin.forall_fin_two, Finset.mem_univ, forall_const, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num) (by
    simp only [Fin.forall_fin_two, Finset.mem_univ, forall_const, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num) (fun _ _ => by norm_num)

example : Sup univ (fun _ : Fin 4 => (1 : ℝ)) (fun i => (![-1, 4] : Fin 2 → ℝ) ((![0, 0, 1, 1] : Fin 4 → Fin 2) i))
    (![-2, 0, 3, 5] : Fin 4 → ℝ) :=
  (sure_mean_sup_iff (![0, 0, 1, 1] : Fin 4 → Fin 2) ![-1, 4] (fun _ _ => by norm_num) (fun k => by
    fin_cases k <;> rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_four, Fin.sum_univ_four] <;>
      simp +decide <;> norm_num)).2.2
    ⟨0, Finset.mem_univ _, by simp⟩

example : (∀ φ, Chooser φ → 1/2 * φ (0 - 10) + (1 - 1/2) * φ 0 ≤ 1/5 * φ (0 - 10) + (1 - 1/5) * φ (0 - 3)) ∧
    ((1/5 : ℝ) < 1 → (3 : ℝ) ≤ 10) :=
  proportional_control_weak (t := 4/5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

example : ¬ Sup univ ![1/8, 1/4 - 1/8, 1 - 1/4] ![-(4 : ℝ), -4, 0] ![-(4 + 1), -1, -1] ∧
    Sup univ ![1/8, 1/4 - 1/8, 1 - 1/4] ![-(4 : ℝ), -4, 0] ![-(4 + 3), -3, -3] := by
  constructor
  · rw [(two_offices (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2
      (by norm_num)]
    norm_num
  · rw [(two_offices (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2
      (by norm_num)]
    norm_num

def wPaid (l : Bool) (s b : Fin 4) : ℝ := if l then -1 else if b = s + 1 then -4 else 0

example : (mk wPaid frAll).Superior true false :=
  ((sure_law_superior_iff (C := mk wPaid frAll) (l := true) (l' := false) (G := (univ : Finset (Fin 4)))
    (Y := fun _ => -1) (fun s b _ => by change wPaid true s b = -1; simp [wPaid])
    (fun s b hb => absurd (Finset.mem_univ b) hb) (fun b _ => by
      change ∑ s : Fin 4, (1 : ℝ) * wPaid false s b ≤ -1 * ∑ _s : Fin 4, (1 : ℝ)
      fin_cases b <;> simp +decide [wPaid, Fin.sum_univ_four])).2).2
    ⟨(0 : Fin 4), (0 : Fin 4), Finset.mem_univ _, by change wPaid false 0 0 ≠ -1; simp +decide [wPaid]⟩

def wExc (l : Bool) (s b : Fin 4) : ℝ :=
  if l then (if s = 0 ∧ b = 3 then -12 else 0) else if s = 2 ∧ b = 3 then -3 else 0

theorem wExc_good (y : ℝ) : shortMore (mk wExc frAll) false true (univ : Finset (Fin 4))
    (fun s => ¬ (mk wExc frAll).bad s (0 : Fin 4)) y = max (y - -3) 0 - max y 0 := by
  classical
  have e : shortMore (mk wExc frAll) false true (univ : Finset (Fin 4))
      (fun s => ¬ (mk wExc frAll).bad s (0 : Fin 4)) y =
      ∑ s : Fin 4, if ¬ (0 : Fin 4) = s then (1 : ℝ) *
        ∑ b : Fin 4, 1 * (max (y - wExc false s b) 0 - max (y - wExc true s b) 0) else 0 := by
    unfold shortMore
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h : (0 : Fin 4) = s
    · rw [ite_eq_right (not_not.2 h)]; exact ite_eq_right (not_not.2 h)
    · rw [ite_eq_left h]; exact ite_eq_left h
  rw [e]
  simp +decide [Fin.sum_univ_four, wExc]

theorem wExc_bad (y : ℝ) : shortMore (mk wExc frAll) true false (univ : Finset (Fin 4))
    (fun s => (mk wExc frAll).bad s (0 : Fin 4)) y = max (y - -12) 0 - max y 0 := by
  classical
  have e : shortMore (mk wExc frAll) true false (univ : Finset (Fin 4))
      (fun s => (mk wExc frAll).bad s (0 : Fin 4)) y =
      ∑ s : Fin 4, if (0 : Fin 4) = s then (1 : ℝ) *
        ∑ b : Fin 4, 1 * (max (y - wExc true s b) 0 - max (y - wExc false s b) 0) else 0 := by
    unfold shortMore
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h : (0 : Fin 4) = s
    · rw [ite_eq_left h]; exact ite_eq_left h
    · rw [ite_eq_right h]; exact ite_eq_right h
  rw [e]
  simp +decide [Fin.sum_univ_four, wExc]

example : (mk wExc frAll).Superior false true := by
  rw [exception_superior_iff (o := (0 : Fin 4)) (G := (univ : Finset (Fin 4)))
    fun s b hb => absurd (Finset.mem_univ b) hb]
  refine ⟨fun y => ?_, 0, ?_⟩
  · rw [wExc_good, wExc_bad]
    exact sub_le_sub_right (max_le_max_right 0 (by linarith)) _
  · rw [wExc_good, wExc_bad]; norm_num

example : ∀ y : ℝ, 0 < (max (y - -3) 0 - max y 0) / 3 →
    (max (y - -3) 0 - max y 0) / 3 / ((max (y - -3) 0 - max y 0) / 3 + (max (y - -12) 0 - max y 0)) ≤ 1/4 := by
  have hp : pBad (mk wExc frAll) (0 : Fin 4) = 1 := Worlds.Four.mk_pBad 0
  have hm : Contract.mass (mk wExc frAll) = 4 := by
    change ∑ _s : Fin 4, (1 : ℝ) = 4; simp
  refine (exception_bound_iff (C := mk wExc frAll) (lR := false) (lS := true) (o := (0 : Fin 4))
    (G := (univ : Finset (Fin 4))) trivial (fun s b hb => absurd (Finset.mem_univ b) hb) (by rw [hp, hm])
    (fun y => by rw [wExc_good, hp, hm]; norm_num) (fun y => by rw [wExc_bad, hp, div_one])
    (fun y => sub_nonneg.2 (max_le_max_right 0 (by linarith)))).1 ?_
  rw [exception_prefers_iff (o := (0 : Fin 4)) (G := (univ : Finset (Fin 4)))
    fun s b hb => absurd (Finset.mem_univ b) hb]
  intro y
  rw [wExc_good, wExc_bad]
  exact sub_le_sub_right (max_le_max_right 0 (by linarith)) _

example : (mk (HumanRights.Models.wDer true) frAll).Superior false true := by
  have hD : Derogation (mk (HumanRights.Models.wDer true) frAll) true false (0 : Fin 4) (1 : Fin 4)
      (fun s : Fin 4 => s = 0 ∨ s = 2) univ 4 HumanRights.Models.honDer := by
    refine ⟨trivial, fun s b hb => absurd (Finset.mem_univ b) hb, fun s hs => ?_, fun s hs => ?_⟩
    · have hs0 : s = 0 := hs.symm
      subst hs0
      simp only [Fin.sum_univ_four]
      simp +decide [HumanRights.Models.wDer]
    · have hs0 : s ≠ 0 := fun h => hs h.symm
      fin_cases s
      · exact absurd rfl hs0
      all_goals (simp only [Fin.sum_univ_four]; simp +decide [HumanRights.Models.wDer, HumanRights.Models.honDer])
  refine (derogation_superior_iff hD (lo := -3) (hi := 0) (fun s b => ?_) (by norm_num) ⟨(0 : Fin 4), (3 : Fin 4), ?_⟩).2 ?_
  · change (HumanRights.Models.wDer true true s b < HumanRights.Models.wDer true false s b →
        HumanRights.Models.wDer true true s b ≤ -3 ∧ HumanRights.Models.wDer true false s b ≤ 0) ∧
      (HumanRights.Models.wDer true false s b < HumanRights.Models.wDer true true s b →
        -3 ≤ HumanRights.Models.wDer true false s b ∧ 0 ≤ HumanRights.Models.wDer true true s b)
    fin_cases s <;> fin_cases b <;> norm_num [HumanRights.Models.wDer]
  · change HumanRights.Models.wDer true true 0 3 < -3 ∧
      HumanRights.Models.wDer true true 0 3 < HumanRights.Models.wDer true false 0 3
    simp +decide [HumanRights.Models.wDer]
    norm_num
  · classical
    have e1 : honestE (mk (HumanRights.Models.wDer true) frAll) (0 : Fin 4) (fun s : Fin 4 => s = 0 ∨ s = 2)
        HumanRights.Models.honDer =
        ∑ s : Fin 4, if ¬ (0 : Fin 4) = s ∧ (s = 0 ∨ s = 2) then (1 : ℝ) * HumanRights.Models.honDer s else 0 := by
      unfold honestE
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases h : ¬ (0 : Fin 4) = s ∧ (s = 0 ∨ s = 2)
      · rw [ite_eq_left h]; exact ite_eq_left h
      · rw [ite_eq_right h]; exact ite_eq_right h
    have e2 : abuseMass (mk (HumanRights.Models.wDer true) frAll) (0 : Fin 4) (1 : Fin 4)
        (fun s : Fin 4 => s = 0 ∨ s = 2) =
        ∑ s : Fin 4, if (0 : Fin 4) = s ∧ ((s = 0 ∨ s = 2) ∨ (1 : Fin 4) = s) then (1 : ℝ) else 0 := by
      unfold abuseMass
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases h : (0 : Fin 4) = s ∧ ((s = 0 ∨ s = 2) ∨ (1 : Fin 4) = s)
      · rw [ite_eq_left h]; exact ite_eq_left h
      · rw [ite_eq_right h]; exact ite_eq_right h
    rw [e1, e2, Fin.sum_univ_four, Fin.sum_univ_four]
    simp +decide [HumanRights.Models.honDer]
    norm_num

def wLot (l : Bool) (s : Fin 3 × Bool) (_ : Fin 3) : ℝ := if l then -1 else if s.2 then -4 else 0

example {kd : Fin 3 → Kind} {hna : ∀ b, kd b ≠ .animal} :
    (Worlds.mk3 (kd := kd) (hna := hna) Bool Bool Unit wLot (fun _ _ _ => ()) (fun _ _ => True)).SuperiorAPG
      (fun b : Fin 3 => b = 0) true false := by
  classical
  set C := Worlds.mk3 (kd := kd) (hna := hna) Bool Bool Unit wLot (fun _ _ _ => ()) (fun _ _ => True) with hC
  have hc : ∀ (s : Fin 3 × Bool) (b : Fin 3), C.conductPart (C.welfare false) s b = -2 := fun s b => by
    have hf : C.conductClass s = {s.1} ×ˢ (univ : Finset Bool) := by
      ext ⟨i, z⟩
      constructor
      · intro h
        have h1 := (C.bad_iff_of_conduct (C.mem_conductClass.1 h) i).1 (show i = i from rfl)
        exact Finset.mem_product.2 ⟨Finset.mem_singleton.2 h1, Finset.mem_univ _⟩
      · intro h
        have h1 : i = s.1 := Finset.mem_singleton.1 (Finset.mem_product.1 h).1
        refine C.mem_conductClass.2 (C.conduct_eq_of_bad fun a => ?_)
        change a = i ↔ a = s.1
        rw [h1]
    rw [conductPart_eq, classSum, classWeight, hf, Finset.sum_product, Finset.sum_product, Finset.sum_singleton, Finset.sum_singleton, Fintype.sum_bool,
      Fintype.sum_bool]
    change ((1 : ℝ) * wLot false (s.1, true) b + 1 * wLot false (s.1, false) b) / (1 + 1) = -2
    norm_num [wLot]
  have hs : ∀ b : Fin 3, ∀ s s', C.conduct s = C.conduct s' → C.welfare true s b = C.welfare true s' b :=
    fun b s s' _ => rfl
  have h1 : ∀ T φ, C.valueAPG (fun _ : Fin 3 => True) T φ true = ∑ _s : Fin 3 × Bool, (φ (-1) + φ (-1) + φ (-1)) :=
    fun T φ => (C.valueAPG_of_natureFree (fun b _ => hs b) T φ).trans (Worlds.mk3_value _ _ _ T φ true)
  have h2 : ∀ T φ, C.valueAPG (fun _ : Fin 3 => True) T φ false = ∑ _s : Fin 3 × Bool, (φ (-2) + φ (-2) + φ (-2)) :=
    fun T φ => by
      have e : C.apgProfile (fun _ : Fin 3 => True) (C.welfare false) = fun _ _ => -2 := by
        funext s b
        unfold apgProfile
        rw [ite_eq_left trivial]; exact hc s b
      rw [valueAPG, e]
      simp only [valueP, Worlds.upto_pers, Fin.sum_univ_three]
      exact sum_congr rfl fun s _ => by ring
  refine superiorAPG_of_sure (cap := fun _ => True) (fun _ _ => trivial) (fun b _ _ => hs b) ?_
  refine ⟨Eventually.of_forall fun T φ hφ => ?_, id, chooser_id, Eventually.of_forall fun T => ?_⟩
  · rw [h1, h2]
    have := hφ.1 (show (-2 : ℝ) ≤ -1 by norm_num)
    exact Finset.sum_le_sum fun _ _ => by linarith
  · rw [h1, h2]
    norm_num

end Lex.SpreadModels
