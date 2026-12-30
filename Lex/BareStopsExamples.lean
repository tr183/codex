import Lex.BareStopsAveraged
import Lex.BareStopsCases
import Lex.BareStopsQuota
import Lex.BareStopsTrial
import Lex.ThreeActors

namespace Lex.BareStops.Example

open Finset Contract Filter SmallTable Checks.TwoOffices BareAnyTwo

theorem bad1 (s : Fin 3) (tab : Fin 2 → Fin 3 → Fin 5 → ℝ) : (mk tab).bad s (1 : Fin 5) ↔ s ≠ 0 := by
  show GroupLift.Example.badE s 1 ↔ s ≠ 0
  revert s; decide

theorem bad0 (s : Fin 3) (tab : Fin 2 → Fin 3 → Fin 5 → ℝ) : (mk tab).bad s (0 : Fin 5) ↔ s = 0 := by
  show GroupLift.Example.badE s 0 ↔ s = 0
  revert s; decide

noncomputable def robTab (l : Fin 2) (s : Fin 3) (b : Fin 5) : ℝ :=
  if l = 0 ∧ s ≠ 0 then (if b = 2 then 1 else if b = 1 then 8 else 6) else 6

example : ¬ (mk robTab).Justified (0 : Fin 2) := by
  refine (gain_below_harm (C := mk robTab) (l := (0 : Fin 2)) (l' := (1 : Fin 2)) (k := (1 : Fin 5)) (t := (2 : Fin 5)) trivial rfl
    (g := 2) (H := 5) (by norm_num) (by norm_num) (fun s hs => ?_) (fun s => ?_) (fun s b hb => ?_) fun s b s' h1 h2 => ?_).2 trivial
  · have h := (bad1 s robTab).1 hs
    show robTab 0 s 2 + 5 ≤ robTab 1 s 2
    simp [robTab, h]
    norm_num
  · show robTab 0 s 1 ≤ robTab 1 s 1 + _
    by_cases h : s = 0
    · have h' : ¬ (mk robTab).bad s (1 : Fin 5) := fun e => (bad1 s robTab).1 e h
      rw [ite_eq_right h']
      subst h
      simp [robTab]
    · rw [ite_eq_left ((bad1 s robTab).2 h)]
      simp [robTab, h]
      norm_num
  · show robTab 0 s b ≤ robTab 1 s b
    unfold robTab
    by_cases h : s = 0 <;> by_cases h2 : b = 2 <;> simp [h, h2, show b ≠ (1 : Fin 5) from hb]
  · have e1 : ∀ x y, robTab 1 x y = 6 := fun x y => by simp [robTab]
    have hs : s ≠ 0 ∧ b = 2 := by
      by_contra hn
      revert h1
      show ¬ robTab 0 s b < robTab 1 s b
      rw [e1, not_lt]
      unfold robTab
      by_cases h : s = 0
      · simp [h]
      · have hb : b ≠ 2 := fun e => hn ⟨h, e⟩
        by_cases h3 : b = 1 <;> simp [h, hb, h3]
        norm_num
    have hs' : s' ≠ 0 := by
      rintro rfl
      revert h2
      show ¬ robTab 1 0 1 < robTab 0 0 1
      simp [robTab]
    show robTab 0 s b ≤ robTab 1 s' 1 ∧ robTab 1 s b ≤ robTab 0 s' 1
    rw [e1, e1]
    simp [robTab, hs.1, hs.2, hs']
    norm_num

noncomputable def checkTab (l : Fin 2) (s : Fin 3) (b : Fin 5) : ℝ :=
  if l = 0 then (if s ≠ 0 ∧ b = 2 then 1 else 6) else (if b = 3 then 5 else 6)

theorem check_stops : Stops (mk checkTab) (0 : Fin 2) (1 : Fin 2)
    (fun s => (mk checkTab).bad s (1 : Fin 5) ∧ ¬ (mk checkTab).bad s (0 : Fin 5)) (({2} : Finset (Fin 5)) : Set (Fin 5))
    (({3} : Finset (Fin 5)) : Set (Fin 5)) (fun _ => 5) (fun _ _ => 1) := by
  refine ⟨fun s hs b hb => ?_, fun s b hb => ?_, fun s b hb => ?_, fun s b s' b' hb' h1 _ => ?_⟩
  · have h := (bad1 s checkTab).1 hs.1
    have e : b = (2 : Fin 5) := by simpa using hb
    subst e
    show checkTab 0 s 2 + 5 ≤ checkTab 1 s 2
    simp [checkTab, h]
    norm_num
  · have e : b ≠ (3 : Fin 5) := fun e => hb (by simp [e])
    show checkTab 0 s b ≤ checkTab 1 s b
    unfold checkTab
    by_cases h : s ≠ 0 ∧ b = 2 <;> simp [h, e]
  · have e : b = (3 : Fin 5) := by simpa using hb
    subst e
    refine ⟨zero_le_one, ?_⟩
    show checkTab 0 s 3 ≤ checkTab 1 s 3 + 1
    simp [checkTab]
    norm_num
  · have e : b' = (3 : Fin 5) := by simpa using hb'
    subst e
    have hs : s ≠ 0 ∧ b = 2 := by
      by_contra hn
      revert h1
      show ¬ checkTab 0 s b < checkTab 1 s b
      unfold checkTab
      by_cases h3 : b = (3 : Fin 5)
      · simp [h3]
        norm_num
      · simp [hn, h3]
    show checkTab 0 s b ≤ checkTab 1 s' 3 ∧ checkTab 1 s b ≤ checkTab 0 s' 3
    simp [checkTab, hs.1, hs.2]

example : ¬ (mk checkTab).Justified (0 : Fin 2) := by
  refine stops_not_justified (C := mk checkTab) trivial check_stops ?_
  have e1 : cost (mk checkTab) ({3} : Finset (Fin 5)) (fun _ _ => 1) = 3 := by
    show ∑ s : Fin 3, (1 : ℝ) * ∑ b ∈ ({3} : Finset (Fin 5)), (1 : ℝ) * 1 = 3
    norm_num [Finset.sum_singleton]
  have e2 : Checks.mass (mk checkTab) (fun s => (mk checkTab).bad s (1 : Fin 5) ∧ ¬ (mk checkTab).bad s (0 : Fin 5)) = 2 := by
    have e : ∀ s : Fin 3, ((mk checkTab).bad s (1 : Fin 5) ∧ ¬ (mk checkTab).bad s (0 : Fin 5)) ↔ s ≠ 0 := fun s => by
      rw [bad1, bad0]; tauto
    unfold Checks.mass
    simp only [e]
    rw [Finset.sum_filter]
    show ∑ s : Fin 3, (if s ≠ 0 then (1 : ℝ) else 0) = 2
    simp [Fin.sum_univ_three]
    norm_num
  rw [e1, e2]
  show (3 : ℝ) < 2 * ∑ b ∈ ({2} : Finset (Fin 5)), (1 : ℝ) * 5
  norm_num

noncomputable def aidTab (l : Fin 2) (s : Fin 3) (b : Fin 5) : ℝ :=
  if b = 2 then (if l = 0 then (if s = 0 then 9 else 1) else 5) else 5

example : (mk aidTab).Superior (1 : Fin 2) (0 : Fin 2) := by
  have hp : (mk aidTab).pBad (1 : Fin 5) = 2 := by
    unfold Contract.pBad
    rw [Finset.sum_filter]
    refine Eq.trans (b := ∑ s : Fin 3, (if s ≠ 0 then (1 : ℝ) else 0)) (Finset.sum_congr rfl fun s _ => ?_) ?_
    · by_cases h : s = 0
      · rw [ite_eq_right fun e => (bad1 s aidTab).1 e h, ite_eq_right fun e => e h]
      · rw [ite_eq_left ((bad1 s aidTab).2 h), ite_eq_left h]
    · simp [Fin.sum_univ_three]
      norm_num
  have ht : ∑ s ∈ (mk aidTab).states, (mk aidTab).prob s = 3 := by
    show ∑ _s : Fin 3, (1 : ℝ) = 3
    simp
  refine sure_payment_superior (C := mk aidTab) (l := (0 : Fin 2)) (l' := (1 : Fin 2)) (e := (1 : Fin 5)) (G := {(2 : Fin 5)})
    (d := fun _ => 5) (g := fun _ => 9) (c := fun _ => 1) (fun s b hb => ?_) (fun s hs b hb => ?_) (fun s hs b hb => ?_)
    (fun b _ => ?_) ⟨(2 : Fin 5), rfl, ?_⟩ fun s b hb => ?_
  · have e : b = (2 : Fin 5) := hb
    subst e
    show (5 : ℝ) ≤ aidTab 1 s 2
    simp [aidTab]
  · have e : b = (2 : Fin 5) := hb
    subst e
    show aidTab 0 s 2 ≤ 9
    unfold aidTab
    split_ifs <;> norm_num
  · have e : b = (2 : Fin 5) := hb
    subst e
    show aidTab 0 s 2 ≤ 1
    simp [aidTab, (bad1 s aidTab).1 hs]
  · rw [ht, hp]; norm_num
  · rw [ht, hp]; norm_num
  · have e : b ≠ (2 : Fin 5) := hb
    show aidTab 0 s b ≤ aidTab 1 s b
    simp [aidTab, e]

example : ∑ e, ThreeActors.Due3.T1.pG e < ∑ e, ThreeActors.Due3.T1.pI e := by
  refine prior_of_count ThreeActors.Due3.T1 (S := Finset.univ) (k := 1) (fun s => ?_) (by simp) ?_
  · refine Finset.card_le_one.2 fun a ha b hb => ?_
    simp only [Finset.mem_filter] at ha hb
    have h1 : a = s.1 := ha.2
    have h2 : b = s.1 := hb.2
    rw [h1, h2]
  · have h : ∀ b : Fin 3, ThreeActors.Due3.C1.pBad b = 1 := fun b => by
      unfold Contract.pBad
      rw [Finset.sum_filter]
      refine Eq.trans (b := ∑ s : Fin 3 × Unit, (if b = s.1 then (1 : ℝ) else 0)) (Finset.sum_congr rfl fun s _ => ?_) ?_
      · have hb : ThreeActors.Due3.C1.bad s b ↔ b = s.1 := Iff.rfl
        by_cases h : b = s.1
        · rw [ite_eq_left (hb.2 h), ite_eq_left h]
        · rw [ite_eq_right fun e => h (hb.1 e), ite_eq_right h]
      · simp only [Fintype.sum_prod_type, Fin.sum_univ_three]
        fin_cases b <;> simp
    show ThreeActors.Due3.C1.pBad (0 : Fin 3) * ((Finset.univ : Finset (Fin 3)).card : ℝ) ≤
      ∑ b : Fin 3, ThreeActors.Due3.C1.pBad b
    simp only [h]
    simp

noncomputable def voteTab (l : Fin 2) (_ : Fin 3) (b : Fin 5) : ℝ :=
  5 + if l = 1 then (if b ∈ ({0, 1, 2} : Finset (Fin 5)) then 1 else if b ∈ ({3, 4} : Finset (Fin 5)) then -1 else 0) else 0

example : (mk voteTab).Justified (1 : Fin 2) := by
  have ht : ∀ s, measureTotal (mk voteTab) (fun _ => ({0, 1, 2} : Finset (Fin 5))) (fun _ => ({3, 4} : Finset (Fin 5)))
      (fun _ => 1) (fun _ => 1) s = 1 := fun s => by
    show (∑ b ∈ ({0, 1, 2} : Finset (Fin 5)), (1 : ℝ)) * 1 - (∑ b ∈ ({3, 4} : Finset (Fin 5)), (1 : ℝ)) * 1 = 1
    simp
    norm_num
  refine threshold_justified (C := mk voteTab) (u := fun _ _ => 5) (F := fun _ => ({0, 1, 2} : Finset (Fin 5)))
    (A := fun _ => ({3, 4} : Finset (Fin 5))) (g := fun _ => 1) (c := fun _ => 1) (dec := fun l _ => l = (1 : Fin 2))
    (fun s => by decide) (fun m _ s b => ?_) trivial (fun s => ?_) fun m _ hne => ⟨(0 : Fin 3), ?_, ?_⟩
  · show voteTab m s b = _
    unfold voteTab
    congr 1
    split_ifs <;> rfl
  · rw [ht]; simp
  · rw [ht]; norm_num
  · simpa using hne

end Lex.BareStops.Example
