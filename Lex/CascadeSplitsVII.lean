import Lex.CascadePlain
import Lex.OrderOnSplits
import Lex.HumansOnly
import Lex.Resources
import Lex.Insurance

namespace Lex.CascadeSplitsVII

open Contract MinCascade CascadePlain

variable {W : World} {C : Contract W}

theorem filterOr_singleton (a : C.Law) (P : C.Law → Prop) : filterOr C {a} P = {a} :=
  filterOr_eq_self fun x hx y hy => by
    rw [Set.mem_singleton_iff] at hx hy; subst hx; subst hy; exact Iff.rfl

theorem cascade_of_step1 (I : Institutions C) (t : ℝ) {a b : C.Law} (hJ : {k | C.Justified k} = {a, b})
    (ha : VeiledProtects C a) (hb : ¬ VeiledProtects C b) : C.Cascade I t = {a} := by
  have h1 : stepSuffering C {k | C.Justified k} = {a} := by
    unfold stepSuffering
    rw [hJ]
    ext l
    simp only [filterOr, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨rfl | rfl, h⟩
      · rfl
      · rcases h with h | h
        · exact absurd h hb
        · exact absurd ha (h _ (Or.inl rfl))
    · rintro rfl; exact ⟨Or.inl rfl, Or.inl ha⟩
  show filterOr C (filterOr C (filterOr C (filterOr C (stepSuffering C _) _) _) _) _ = _
  rw [h1, filterOr_singleton, filterOr_singleton, filterOr_singleton, filterOr_singleton]

theorem undom_pair_of_dom {α : Type*} (Ps : List (α → Prop)) {a b : α} (hab : a ≠ b)
    (hd : Dom Ps b a) (hnd : ¬ Dom Ps a b) : undom Ps {a, b} = {a} := by
  ext l
  simp only [undom, Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_insert_iff]
  constructor
  · rintro ⟨rfl | rfl, h⟩
    · rfl
    · exact absurd hd (h a (Or.inl rfl))
  · rintro rfl
    refine ⟨Or.inl rfl, ?_⟩
    rintro c (rfl | rfl)
    · rintro ⟨-, P, -, hP, hn⟩; exact hn hP
    · exact hnd

section Support

open Resources.Models Worlds.Gen3

theorem supC_plain : Plain supC := ⟨fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ => rfl, fun _ _ => rfl⟩

theorem supC_J : {l | supC.Justified l} = ({true, false} : Set Bool) := by
  ext l; cases l <;> simp [support_needs_transfers.2.1, support_needs_transfers.2.2.1]

theorem wSup_nonneg (l : Bool) (s : Fin 3) (b : B3) : 0 ≤ wSup l s b := by
  unfold wSup; fin_cases b <;> cases l <;> norm_num

theorem supC_vp (l : Bool) : VeiledProtects supC l :=
  veiledProtects_of_suffering_zero fun s b => by
    show max (-(wSup l s b)) 0 = 0
    exact max_eq_right (by linarith [wSup_nonneg l s b])

theorem supC_floor (l : Bool) (t : ℝ) : Floor supC t l ↔ t ≤ 0 :=
  floor_iff_of_min (C := supC) (l := l) (fun s b => wSup_nonneg l s b) (0 : Fin 3) (1 : B3)
    (by show wSup l 0 1 = 0; cases l <;> simp [wSup]) t

theorem supC_cascade (I : Institutions supC) (t : ℝ) : supC.Cascade I t = ({true, false} : Set Bool) :=
  supC_plain.cascade_pair_tie I t supC_J (iff_of_true (supC_vp _) (supC_vp _)) (by rw [supC_floor, supC_floor])

theorem supC_undom (I : Institutions supC) (t : ℝ) :
    undom (TieBreaks.tests supC I t) ({true, false} : Set Bool) = {true, false} :=
  supC_plain.undom_pair_tie I t support_needs_transfers.2.2.1 support_needs_transfers.2.1
    (iff_of_true (supC_vp _) (supC_vp _)) (by rw [supC_floor, supC_floor])

end Support

section Deductible

open Insurance.Models

theorem c4b_plain : Plain c4b := ⟨fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ => rfl, fun _ _ => rfl⟩

theorem c4b_J : {l | c4b.Justified l} = ({L4.flat, L4.ded} : Set L4) := by
  ext l
  refine ⟨fun h => h.1, fun h => ?_⟩
  rcases h with rfl | h
  · exact m4b_results.2.2.1
  · rw [Set.mem_singleton_iff] at h; subst h; exact m4b_results.2.2.2.1

theorem w4b_nonneg (l : L4) (s : Fin 3) (b : Worlds.Kinds.B) : 0 ≤ w4b l s b := by
  cases l <;> simp only [w4b] <;> (try split_ifs) <;> norm_num

theorem c4b_vp (l : L4) : VeiledProtects c4b l :=
  veiledProtects_of_suffering_zero fun s b => by
    show max (-(w4b l s b)) 0 = 0
    exact max_eq_right (by linarith [w4b_nonneg l s b])

theorem c4b_floor_flat (t : ℝ) : Floor c4b t L4.flat ↔ t ≤ 4 :=
  floor_iff_of_min (C := c4b) (l := L4.flat) (fun s b => by show (4:ℝ) ≤ w4b L4.flat s b; simp [w4b])
    (0 : Fin 3) (0 : Worlds.Kinds.B) (by show w4b L4.flat 0 0 = 4; simp [w4b]) t

theorem c4b_floor_ded (t : ℝ) : Floor c4b t L4.ded ↔ t ≤ 2 :=
  floor_iff_of_min (C := c4b) (l := L4.ded)
    (fun s b => by show (2:ℝ) ≤ w4b L4.ded s b; simp only [w4b]; split_ifs <;> norm_num)
    (0 : Fin 3) (0 : Worlds.Kinds.B) (by show w4b L4.ded 0 0 = 2; simp [w4b]) t

theorem c4b_cascade (I : Institutions c4b) :
    (∀ t, t ≤ 2 → c4b.Cascade I t = {L4.ded, L4.flat}) ∧ (∀ t, 4 < t → c4b.Cascade I t = {L4.ded, L4.flat}) ∧
      (∀ t, 2 < t → t ≤ 4 → c4b.Cascade I t = {L4.flat}) :=
  c4b_plain.cascade_pair_band I (by rw [c4b_J, Set.pair_comm]) (iff_of_true (c4b_vp _) (c4b_vp _)) c4b_floor_ded
    c4b_floor_flat (by norm_num)

end Deductible

section Relief

open Worlds.Space4 Transitions.Models OrderOnSplits

theorem cU_plain : Plain cU := ⟨fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ => rfl, fun _ _ => rfl⟩

theorem cU_vp (l : Bool) : VeiledProtects cU l :=
  veiledProtects_of_suffering_zero fun s b => by
    show max (-(wU l s b)) 0 = 0
    exact max_eq_right (by linarith [wU_nonneg l s b])

theorem cU_cascade (I : Institutions cU) (t : ℝ) : cU.Cascade I t = ({true, false} : Set Bool) :=
  cU_plain.cascade_pair_tie I t uninsurable_J (iff_of_true (cU_vp _) (cU_vp _))
    (by rw [uninsurable_floor, uninsurable_floor])

theorem cU_undom (I : Institutions cU) (t : ℝ) :
    undom (TieBreaks.tests cU I t) ({true, false} : Set Bool) = {true, false} := by
  have hJ := uninsurable_J
  rw [Set.ext_iff] at hJ
  exact cU_plain.undom_pair_tie I t ((hJ true).2 (Or.inl rfl)) ((hJ false).2 (Or.inr rfl))
    (iff_of_true (cU_vp _) (cU_vp _)) (by rw [uninsurable_floor, uninsurable_floor])

end Relief

section Concern

open HumansOnly.ConcernModel

theorem conS_J : {l | conS.Justified l} = ({false, true} : Set Bool) := by
  ext l; cases l <;> simp [split.1, split.2]

theorem conS_vp_false : VeiledProtects conS false :=
  veiledProtects_of_suffering_zero fun s b => by show max (-(wS false s b)) 0 = 0; simp [wS]

theorem conS_not_vp_true : ¬ VeiledProtects conS true :=
  not_veiledProtects_of_lt (l' := false) (Set.mem_univ _)
    (fun s b => by
      show max (-(wS false s b)) 0 ≤ max (-(wS true s b)) 0
      simp only [wS]; split_ifs <;> norm_num)
    (s₀ := (0 : Fin 3)) (x := (1 : Fin 3)) (by show max (-(wS false 0 1)) 0 < max (-(wS true 0 1)) 0; simp [wS])
    (fun h => h)

theorem conS_cascade (I : Institutions conS) (t : ℝ) : conS.Cascade I t = {false} :=
  cascade_of_step1 I t conS_J conS_vp_false conS_not_vp_true

theorem conS_floor_false (t : ℝ) : Floor conS t false ↔ t ≤ 0 :=
  floor_iff_of_min (C := conS) (l := false) (fun s b => by show (0:ℝ) ≤ wS false s b; simp [wS])
    (0 : Fin 3) (0 : Fin 3) (by show wS false 0 0 = 0; simp [wS]) t

theorem conS_floor_true (t : ℝ) : Floor conS t true ↔ t ≤ -1 :=
  floor_iff_of_min (C := conS) (l := true)
    (fun s b => by show (-1:ℝ) ≤ wS true s b; simp only [wS]; split_ifs <;> norm_num)
    (0 : Fin 3) (1 : Fin 3) (by show wS true 0 1 = -1; simp [wS]) t

theorem conS_undom (I : Institutions conS) (t : ℝ) :
    undom (TieBreaks.tests conS I t) ({false, true} : Set Bool) = {false} := by
  have jf : conS.Justified false := split.2
  have jt : conS.Justified true := split.1
  have plain : Plain conS := ⟨fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ => rfl, fun _ _ => rfl⟩
  refine undom_pair_of_dom _ (by decide) ⟨fun P hP hPt => ?_, VeiledProtects conS, by simp [TieBreaks.tests],
    conS_vp_false, conS_not_vp_true⟩ ?_
  · simp only [TieBreaks.tests, List.mem_cons, List.mem_nil_iff, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl | rfl
    · exact conS_vp_false
    · exact plain.wfs _ _ _
    · exact justified_checkedWorth jf
    · exact equalRights_of_holds (plain.holds _) _
    · exact (conS_floor_false t).2 (le_trans ((conS_floor_true t).1 hPt) (by norm_num))
  · rintro ⟨h, -⟩
    exact conS_not_vp_true (h _ (by simp [TieBreaks.tests]) conS_vp_false)

end Concern

end Lex.CascadeSplitsVII
