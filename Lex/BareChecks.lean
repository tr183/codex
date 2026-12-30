import Lex.BareAnyTwo
import Lex.Checks

namespace Lex.BareChecks

open Finset Contract Filter BareAnyTwo

variable {W : World} {C : Contract W} {l l' : C.Law} {S : Finset W.Being} {a c : W.Being}

theorem exists_eventRemedy_iff : Nonempty (ChecksOrder.EventRemedy C l l') ↔
    ∃ S : Finset W.Being, ∀ s b, b ∉ S → C.welfare l' s b = C.welfare l s b := by
  classical
  constructor
  · rintro ⟨R⟩
    refine ⟨R.affected, fun s b hb => ?_⟩
    rw [R.welfare_eq', R.prevented_out s hb, R.cost_out s b hb]
    ring
  · rintro ⟨S, hS⟩
    set m : W.Being → ℝ := fun b => ∑ s ∈ C.states, |C.welfare l' s b - C.welfare l s b| with hm
    have hle : ∀ s b, C.welfare l' s b - C.welfare l s b ≤ m b := fun s b =>
      (le_abs_self _).trans (Finset.single_le_sum (f := fun s => |C.welfare l' s b - C.welfare l s b|)
        (fun _ _ => abs_nonneg _) (C.mem_states s))
    refine ⟨⟨fun _ => True, S, m, fun s b => C.welfare l s b + m b - C.welfare l' s b,
      fun b => Finset.sum_nonneg fun _ _ => abs_nonneg _, fun s b => by linarith [hle s b], fun b hb => ?_,
      fun s b hb => ?_, fun s b => by rw [ite_eq_left trivial]; ring⟩⟩
    · simp only [hm, hS _ b hb, sub_self, abs_zero, Finset.sum_const_zero]
    · simp only [hm, hS _ b hb, sub_self, abs_zero, Finset.sum_const_zero]
      ring

theorem exists_remedy_iff {holder : C.Office → W.Being} {o o' : C.Office} :
    (∃ R : Checks.Remedy C holder l l', R.acting = o ∧ R.checking = o') ↔ o' ≠ o ∧
      (∃ S : Finset W.Being, ∀ s b, b ∉ S → C.welfare l' s b = C.welfare l s b) ∧
      ∀ s b, C.welfare l s b < C.welfare l' s b → C.bad s (holder o) ∧ ¬ C.bad s (holder o') := by
  classical
  constructor
  · rintro ⟨R, rfl, rfl⟩
    refine ⟨R.distinct, ⟨R.affected, fun s b hb => ?_⟩, fun s b h => ?_⟩
    · rw [R.welfare_eq', R.prevented_out s hb, R.cost_out s b hb]; ring
    · by_contra hn
      have := R.welfare_eq s b
      rw [ite_eq_right hn] at this
      linarith [R.cost_nonneg s b]
  · rintro ⟨hne, ⟨S, hS⟩, hg⟩
    set m : W.Being → ℝ := fun b => ∑ s ∈ C.states, |C.welfare l' s b - C.welfare l s b| with hm
    have hle : ∀ s b, C.welfare l' s b - C.welfare l s b ≤ m b := fun s b =>
      (le_abs_self _).trans (Finset.single_le_sum (f := fun s => |C.welfare l' s b - C.welfare l s b|)
        (fun _ _ => abs_nonneg _) (C.mem_states s))
    refine ⟨⟨o, o', hne, S, m, fun s b => C.welfare l s b +
        (if C.bad s (holder o) ∧ ¬ C.bad s (holder o') then m b else 0) - C.welfare l' s b,
      fun b => Finset.sum_nonneg fun _ _ => abs_nonneg _, fun s b => ?_, fun b hb => ?_, fun s b hb => ?_,
      fun s b => by ring⟩, rfl, rfl⟩
    · split_ifs with h
      · linarith [hle s b]
      · linarith [not_lt.1 fun hlt => h (hg s b hlt)]
    · simp only [hm, hS _ b hb, sub_self, abs_zero, Finset.sum_const_zero]
    · simp only [hm, hS _ b hb, sub_self, abs_zero, Finset.sum_const_zero, ite_self]
      ring

open Classical in

noncomputable def cost (C : Contract W) (l l' : C.Law) (a c : W.Being) (h : W.Being → ℝ) (s : C.State) (b : W.Being) : ℝ :=
  C.welfare l s b + (if C.bad s a ∧ ¬ C.bad s c then h b else 0) - C.welfare l' s b

noncomputable def meanCost (C : Contract W) (l l' : C.Law) (a c : W.Being) (h : W.Being → ℝ) (S : Finset W.Being) : ℝ :=
  (∑ i ∈ C.states ×ˢ S, C.prob i.1 * C.chance i.2 * cost C l l' a c h i.1 i.2) / Checks.total C

noncomputable def harmAt (C : Contract W) (h : W.Being → ℝ) (S : Finset W.Being) : ℝ := ∑ b ∈ S, C.chance b * h b

open Classical in

theorem mass_stops (a c : W.Being) : Checks.mass C (fun s => C.bad s a ∧ ¬ C.bad s c) =
    Checks.mass C (C.bad · a) - Checks.mass C (fun s => C.bad s a ∧ C.bad s c) := by
  unfold Checks.mass
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h1 : C.bad s a <;> by_cases h2 : C.bad s c <;> simp [h1, h2]

open Classical in

theorem net_eq_stops (a c : W.Being) (h : W.Being → ℝ) (S : Finset W.Being) :
    net C S (C.welfare l') (C.welfare l) =
      (Checks.mass C (C.bad · a) - Checks.mass C (fun s => C.bad s a ∧ C.bad s c)) * harmAt C h S -
        ∑ i ∈ C.states ×ˢ S, C.prob i.1 * C.chance i.2 * cost C l l' a c h i.1 i.2 := by
  rw [← mass_stops]
  unfold net harmAt Checks.mass
  rw [Finset.sum_filter, Finset.sum_mul_sum, ← Finset.sum_product', ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold cost
  split_ifs <;> ring

theorem worth_iff (hZ : 0 < Checks.total C) (h : W.Being → ℝ) : 0 < net C S (C.welfare l') (C.welfare l) ↔
    meanCost C l l' a c h S < (Checks.badChance C a - Checks.jointBad C a c) * harmAt C h S := by
  rw [net_eq_stops a c h S, sub_pos]
  unfold meanCost Checks.badChance Checks.jointBad
  rw [div_lt_iff₀ hZ]
  have : (Checks.mass C (C.bad · a) / Checks.total C - Checks.mass C (fun s => C.bad s a ∧ C.bad s c) /
      Checks.total C) * harmAt C h S * Checks.total C =
      (Checks.mass C (C.bad · a) - Checks.mass C (fun s => C.bad s a ∧ C.bad s c)) * harmAt C h S := by
    field_simp
  rw [this]

theorem worth_iff_indep (hZ : 0 < Checks.total C) (hi : Checks.Independent C a c) (h : W.Being → ℝ) :
    0 < net C S (C.welfare l') (C.welfare l) ↔
      meanCost C l l' a c h S < Checks.badChance C a * (1 - Checks.badChance C c) * harmAt C h S := by
  rw [worth_iff hZ h, hi, mul_one_sub]

theorem check_superior (hZ : 0 < Checks.total C) (ho : ∀ s b, b ∉ S → C.welfare l' s b = C.welfare l s b)
    (hb : Borne (C := C) (C.welfare l') (C.welfare l)) (h : W.Being → ℝ)
    (hw : meanCost C l l' a c h S < (Checks.badChance C a - Checks.jointBad C a c) * harmAt C h S) :
    C.Superior l' l := superior_of_net ho hb ((worth_iff hZ h).2 hw)

theorem unchecked_not_justified (hZ : 0 < Checks.total C) (hf : l' ∈ C.feasible)
    (ho : ∀ s b, b ∉ S → C.welfare l' s b = C.welfare l s b) (hb : Borne (C := C) (C.welfare l') (C.welfare l))
    (h : W.Being → ℝ)
    (hw : meanCost C l l' a c h S < (Checks.badChance C a - Checks.jointBad C a c) * harmAt C h S) :
    ¬ C.Justified l := not_justified_of_superior hf (check_superior hZ ho hb h hw)

theorem lacks_no_check (hZ : 0 < Checks.total C) (hj : C.Justified l) (hf : l' ∈ C.feasible)
    (ho : ∀ s b, b ∉ S → C.welfare l' s b = C.welfare l s b) (hb : Borne (C := C) (C.welfare l') (C.welfare l))
    (h : W.Being → ℝ) :
    (Checks.badChance C a - Checks.jointBad C a c) * harmAt C h S ≤ meanCost C l l' a c h S :=
  not_lt.1 fun hw => unchecked_not_justified hZ hf ho hb h hw hj

theorem dear_check_not_superior (hZ : 0 < Checks.total C) (ho : ∀ s b, b ∉ S → C.welfare l' s b = C.welfare l s b)
    (h : W.Being → ℝ)
    (hw : (Checks.badChance C a - Checks.jointBad C a c) * harmAt C h S < meanCost C l l' a c h S) :
    ¬ C.Superior l' l := by
  refine not_superior_of_net_neg ho ?_
  rw [net_eq_stops a c h S, sub_neg]
  unfold meanCost Checks.badChance Checks.jointBad at hw
  rw [lt_div_iff₀ hZ] at hw
  have : (Checks.mass C (C.bad · a) / Checks.total C - Checks.mass C (fun s => C.bad s a ∧ C.bad s c) /
      Checks.total C) * harmAt C h S * Checks.total C =
      (Checks.mass C (C.bad · a) - Checks.mass C (fun s => C.bad s a ∧ C.bad s c)) * harmAt C h S := by
    field_simp
  rwa [this] at hw

theorem idle_check_prefers (hh : ∀ s b, C.welfare l s b < C.welfare l' s b → C.bad s a ∧ ¬ C.bad s c)
    (hac : ∀ s, C.bad s a → C.bad s c) : C.Prefers l l' :=
  prefers_of_le fun s b => not_lt.1 fun h => (hh s b h).2 (hac s (hh s b h).1)

theorem idle_check_not_superior (hh : ∀ s b, C.welfare l s b < C.welfare l' s b → C.bad s a ∧ ¬ C.bad s c)
    (hac : ∀ s, C.bad s a → C.bad s c) : ¬ C.Superior l' l :=
  not_superior_of_le fun s b => not_lt.1 fun h => (hh s b h).2 (hac s (hh s b h).1)

theorem idle_check_not_justified (hh : ∀ s b, C.welfare l s b < C.welfare l' s b → C.bad s a ∧ ¬ C.bad s c)
    (hac : ∀ s, C.bad s a → C.bad s c) (hf : l ∈ C.feasible) (hc : ∃ s b, C.welfare l' s b < C.welfare l s b) :
    ¬ C.Justified l' := not_justified_of_superior hf (superior_of_paretoBetter
  ⟨fun s b => not_lt.1 fun h => (hh s b h).2 (hac s (hh s b h).1), hc⟩)

theorem stops_nothing_iff (hZ : 0 < Checks.total C) :
    Checks.badChance C a - Checks.jointBad C a c = 0 ↔ ∀ s, C.bad s a → C.bad s c := by
  classical
  unfold Checks.badChance Checks.jointBad
  rw [← sub_div, div_eq_zero_iff, or_iff_left hZ.ne', ← mass_stops]
  unfold Checks.mass
  rw [Finset.sum_filter, Finset.sum_eq_zero_iff_of_nonneg (fun s _ => by
    split_ifs; exacts [(C.prob_pos s).le, le_rfl])]
  constructor
  · intro h s hb
    by_contra hc
    have h1 := h s (C.mem_states s)
    rw [ite_eq_left ⟨hb, hc⟩] at h1
    exact (C.prob_pos s).ne' h1
  · intro h s _
    rw [ite_eq_right]
    rintro ⟨hb, hc⟩
    exact hc (h s hb)

theorem checker_sub {l₁ l₂ : C.Law} (a c₁ c₂ : W.Being) (h : W.Being → ℝ) (S : Finset W.Being) :
    net C S (C.welfare l₁) (C.welfare l) - net C S (C.welfare l₂) (C.welfare l) =
      (Checks.mass C (fun s => C.bad s a ∧ C.bad s c₂) - Checks.mass C (fun s => C.bad s a ∧ C.bad s c₁)) *
        harmAt C h S -
      (∑ i ∈ C.states ×ˢ S, C.prob i.1 * C.chance i.2 * cost C l l₁ a c₁ h i.1 i.2 -
        ∑ i ∈ C.states ×ˢ S, C.prob i.1 * C.chance i.2 * cost C l l₂ a c₂ h i.1 i.2) := by
  rw [net_eq_stops a c₁ h S, net_eq_stops a c₂ h S]
  ring

open Classical in

noncomputable def delay (C : Contract W) (l l' : C.Law) (a c : W.Being) (h g : W.Being → ℝ) (s : C.State) (b : W.Being) : ℝ :=
  C.welfare l s b + (if C.bad s a ∧ ¬ C.bad s c then h b else 0) - (if C.bad s c ∧ ¬ C.bad s a then g b else 0) -
    C.welfare l' s b

noncomputable def meanDelay (C : Contract W) (l l' : C.Law) (a c : W.Being) (h g : W.Being → ℝ) (S : Finset W.Being) : ℝ :=
  (∑ i ∈ C.states ×ˢ S, C.prob i.1 * C.chance i.2 * delay C l l' a c h g i.1 i.2) / Checks.total C

theorem chamber_net (hZ : 0 < Checks.total C) (a c : W.Being) (h g : W.Being → ℝ) (S : Finset W.Being) :
    net C S (C.welfare l') (C.welfare l) = Checks.total C *
      ((Checks.badChance C a - Checks.jointBad C a c) * harmAt C h S -
        (Checks.badChance C c - Checks.jointBad C a c) * harmAt C g S - meanDelay C l l' a c h g S) := by
  classical
  have hsym : Checks.mass C (fun s => C.bad s c ∧ C.bad s a) = Checks.mass C (fun s => C.bad s a ∧ C.bad s c) := by
    unfold Checks.mass
    rw [Finset.sum_filter, Finset.sum_filter]
    exact Finset.sum_congr rfl fun s _ => by by_cases h1 : C.bad s a <;> by_cases h2 : C.bad s c <;> simp [h1, h2]
  have e1 := mass_stops (C := C) a c
  have e2 := mass_stops (C := C) c a
  rw [hsym] at e2
  have key : net C S (C.welfare l') (C.welfare l) =
      Checks.mass C (fun s => C.bad s a ∧ ¬ C.bad s c) * harmAt C h S -
        Checks.mass C (fun s => C.bad s c ∧ ¬ C.bad s a) * harmAt C g S -
        ∑ i ∈ C.states ×ˢ S, C.prob i.1 * C.chance i.2 * delay C l l' a c h g i.1 i.2 := by
    unfold net harmAt Checks.mass
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_product',
      ← Finset.sum_product', ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold delay
    split_ifs <;> ring
  rw [key, e1, e2]
  unfold meanDelay Checks.badChance Checks.jointBad
  have := hZ.ne'
  field_simp

theorem chamber_worth_iff (hZ : 0 < Checks.total C) (h g : W.Being → ℝ) :
    0 < net C S (C.welfare l') (C.welfare l) ↔
      (Checks.badChance C c - Checks.jointBad C a c) * harmAt C g S + meanDelay C l l' a c h g S <
        (Checks.badChance C a - Checks.jointBad C a c) * harmAt C h S := by
  rw [chamber_net hZ a c h g S, mul_pos_iff_of_pos_left hZ]
  constructor <;> intro h <;> linarith

theorem chamber_not_superior (hZ : 0 < Checks.total C) (ho : ∀ s b, b ∉ S → C.welfare l' s b = C.welfare l s b)
    (h g : W.Being → ℝ) (hw : (Checks.badChance C a - Checks.jointBad C a c) * harmAt C h S <
      (Checks.badChance C c - Checks.jointBad C a c) * harmAt C g S + meanDelay C l l' a c h g S) :
    ¬ C.Superior l' l := by
  refine not_superior_of_net_neg ho ?_
  rw [chamber_net hZ a c h g S]
  exact mul_neg_of_pos_of_neg hZ (by linarith)

section Numbers

open SmallTable
open Checks.TwoOffices (world)

noncomputable def tab (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ :=
  if b = 2 then (if l = false ∧ s = 0 then 0 else 6) else if b = 3 then (if l then 7 else 8) else 9

theorem tab_net : net (mk tab) {2, 3} ((mk tab).welfare true) ((mk tab).welfare false) = 3 := by
  unfold net
  rw [Finset.sum_product]
  show ∑ s : Fin 3, ∑ b ∈ ({2, 3} : Finset (Fin 5)), (1 : ℝ) * 1 * (tab true s b - tab false s b) = 3
  simp [Fin.sum_univ_three, tab]
  norm_num

theorem tab_out (s : Fin 3) (b : Fin 5) (hb : b ∉ ({2, 3} : Finset (Fin 5))) :
    (mk tab).welfare true s b = (mk tab).welfare false s b := by
  show tab true s b = tab false s b
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
  simp [tab, hb.1, hb.2]

theorem tab_borne : Borne (C := mk tab) ((mk tab).welfare true) ((mk tab).welfare false) := by
  intro s b s' b' h1 h2
  change tab false s b < tab true s b at h1
  change tab true s' b' < tab false s' b' at h2
  show tab false s b ≤ tab true s' b' ∧ tab true s b ≤ tab false s' b'
  have e : b = 2 ∧ s = 0 := by revert h1; fin_cases s <;> fin_cases b <;> norm_num [tab]
  have e' : b' = 3 := by revert h2; fin_cases s' <;> fin_cases b' <;> norm_num [tab]
  obtain ⟨rfl, rfl⟩ := e
  subst e'
  norm_num [tab]

theorem tab_total : 0 < Checks.total (mk tab) :=
  Finset.sum_pos (fun s _ => (mk tab).prob_pos s) ⟨(0 : Fin 3), (mk tab).mem_states _⟩

noncomputable def tabHarm (b : (world).Being) : ℝ := if b = (2 : Fin 5) then 6 else 0

theorem tab_worth : meanCost (mk tab) false true (0 : Fin 5) (1 : Fin 5) tabHarm ({2, 3} : Finset (Fin 5)) <
    (Checks.badChance (mk tab) (0 : Fin 5) - Checks.jointBad (mk tab) (0 : Fin 5) (1 : Fin 5)) *
      harmAt (mk tab) tabHarm ({2, 3} : Finset (Fin 5)) :=
  (worth_iff tab_total tabHarm).1 (by rw [tab_net]; norm_num)

example : (mk tab).Superior true false :=
  check_superior (C := mk tab) (l := false) (l' := true) (S := ({2, 3} : Finset (Fin 5))) tab_total tab_out tab_borne
    tabHarm tab_worth

example : ¬ (mk tab).Justified false :=
  unchecked_not_justified (C := mk tab) (l := false) (l' := true) (S := ({2, 3} : Finset (Fin 5))) tab_total trivial
    tab_out tab_borne tabHarm tab_worth

noncomputable def tabSelf (l : Bool) (_ : Fin 3) (b : Fin 5) : ℝ := if b = 3 ∧ l then 7 else 8

example : (mk tabSelf).Prefers false true ∧ ¬ (mk tabSelf).Superior true false ∧ ¬ (mk tabSelf).Justified true := by
  have hh : ∀ (s : Fin 3) (b : Fin 5), (mk tabSelf).welfare false s b < (mk tabSelf).welfare true s b →
      (mk tabSelf).bad s (0 : Fin 5) ∧ ¬ (mk tabSelf).bad s (0 : Fin 5) := fun s b h => by
    change tabSelf false s b < tabSelf true s b at h
    exfalso
    fin_cases b <;> norm_num [tabSelf] at h
  refine ⟨idle_check_prefers hh fun _ h => h, idle_check_not_superior hh fun _ h => h,
    idle_check_not_justified hh (fun _ h => h) trivial ⟨(0 : Fin 3), (3 : Fin 5), ?_⟩⟩
  show tabSelf true 0 3 < tabSelf false 0 3
  norm_num [tabSelf]

end Numbers

end Lex.BareChecks
