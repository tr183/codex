import Lex.BareVerdicts
import Lex.Courts
import Lex.DueProcess
import Lex.Criminal

namespace Lex.BareCourtCases

open Finset Contract Filter BareAnyTwo BareReform BareVerdicts

variable {W : World} {C : Contract W} {l l' : C.Law}

section Reform

variable (R : Courts.Reform C l l')

theorem reform_two {b : W.Being} (hb : b ∈ R.parties) :
    TwoLevel (C := C) (R.w b - R.L b) (R.w b) (C.welfare l') (C.welfare l) b := fun s => by
  rw [R.party_l s b hb, R.party_l' s b hb]
  constructor <;> split_ifs <;> simp

theorem reform_own {b : W.Being} (hb : b ∈ R.parties) :
    own C (C.welfare l') (C.welfare l) b = R.L b * (Courts.mass C R.wrong b - Courts.mass C R.wrong' b) := by
  classical
  unfold own Courts.mass
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [R.party_l s b hb, R.party_l' s b hb]
  split_ifs <;> ring

theorem reform_net : net C (R.parties.disjUnion R.payers R.disjoint) (C.welfare l') (C.welfare l) = R.gain - R.burden := by
  classical
  rw [net_eq_sum, Finset.sum_disjUnion, sub_eq_add_neg]
  unfold Courts.Reform.gain Courts.Reform.burden
  congr 1
  · exact Finset.sum_congr rfl fun b hb => by rw [reform_own R hb]; ring
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    unfold own
    rw [← mul_neg, ← Finset.sum_neg_distrib]
    congr 1
    exact Finset.sum_congr rfl fun s _ => by rw [R.payer_l' s j hj]; ring

theorem reform_superior_of_stand (hl : R.Lowers) (hne : R.parties.Nonempty)
    (hstand : ∀ s, ∀ j ∈ R.payers, ∀ b ∈ R.parties, R.w b - R.L b ≤ C.welfare l' s j ∧ R.w b ≤ C.welfare l s j)
    (h : R.burden < R.gain) : C.Superior l' l := by
  obtain ⟨lo, hi, hle, hm⟩ := levels_of_pairs (C := C) (u := C.welfare l') (v := C.welfare l) (P := R.parties)
    (Q := R.payers) hne (p := fun b => R.w b - R.L b) (q := R.w) (fun b hb => by linarith [R.L_nonneg b hb])
    (fun b hb => ⟨reform_two R hb, by
      rw [reform_own R hb]; exact mul_nonneg (R.L_nonneg b hb) (sub_nonneg.2 (hl b hb))⟩)
    fun j hj => Or.inl fun s => ⟨by rw [R.payer_l' s j hj]; linarith [R.cost_nonneg s j], fun _ b hb => hstand s j hj b hb⟩
  refine superior_of_moves (S := R.parties.disjUnion R.payers R.disjoint) (fun s x hx => ?_) hle
    (fun x hx => hm x (Finset.mem_disjUnion.1 hx)) (by rw [reform_net]; linarith)
  rw [Finset.mem_disjUnion, not_or] at hx
  exact (R.other s x hx.1 hx.2).ge

theorem reform_moves (hp : R.Progressive) (hl : R.Lowers) :
    ∀ x ∈ R.parties.disjUnion R.payers R.disjoint, Move C R.t R.t (C.welfare l') (C.welfare l) x := fun x hx => by
  rcases Finset.mem_disjUnion.1 hx with hx | hx
  · refine Or.inr ⟨R.w x - R.L x, R.w x, by linarith [R.L_nonneg x hx], reform_two R hx,
      Or.inl ⟨by linarith [R.L_nonneg x hx, R.w_le x hx], R.w_le x hx, ?_⟩⟩
    rw [reform_own R hx]; exact mul_nonneg (R.L_nonneg x hx) (sub_nonneg.2 (hl x hx))
  · refine Or.inl fun s => ⟨fun h => ?_, fun _ => ⟨hp s x hx, ?_⟩⟩
    · rw [R.payer_l' s x hx] at h; linarith [R.cost_nonneg s x]
    · have := hp s x hx
      rw [R.payer_l' s x hx] at this
      linarith [R.cost_nonneg s x]

theorem reform_prefers_iff (hp : R.Progressive) (hl : R.Lowers) : C.Prefers l' l ↔ R.burden ≤ R.gain := by
  rw [prefers_iff_of_moves (S := R.parties.disjUnion R.payers R.disjoint) (fun s x hx => by
    rw [Finset.mem_disjUnion, not_or] at hx; exact R.other s x hx.1 hx.2) le_rfl (reform_moves R hp hl), reform_net,
    sub_nonneg]

theorem reform_superior (hp : R.Progressive) (hl : R.Lowers) (h : R.burden < R.gain) : C.Superior l' l :=
  superior_of_moves (S := R.parties.disjUnion R.payers R.disjoint) (fun s x hx => by
    rw [Finset.mem_disjUnion, not_or] at hx; exact (R.other s x hx.1 hx.2).ge) le_rfl (reform_moves R hp hl)
    (by rw [reform_net]; linarith)

end Reform

section Trial

variable {E : Type} [DecidableEq E] (T : DueProcess.Trial C E)

theorem pG_eq (e : E) : T.pG e = pr C fun s => T.ev s = e ∧ C.bad s T.accused := by
  classical
  unfold DueProcess.Trial.pG pr
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h1 : T.ev s = e <;> by_cases h2 : C.bad s T.accused <;> simp [h1, h2]

theorem pI_eq (e : E) : T.pI e = pr C fun s => T.ev s = e ∧ ¬ C.bad s T.accused := by
  classical
  unfold DueProcess.Trial.pI pr
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h1 : T.ev s = e <;> by_cases h2 : C.bad s T.accused <;> simp [h1, h2]

open Classical in

theorem trial_floor (hS : T.Severe) {r : Finset E} (hj : C.Justified (T.law r)) {e : E} (he : e ∈ r) :
    0 ≤ T.net id e := by
  have ha : T.accused ∉ ({T.victim} : Finset W.Being) := by simpa using T.accused_ne_victim
  have hmem : ∀ s, (T.ev s ∈ r.erase e ↔ T.ev s ≠ e ∧ T.ev s ∈ r) := fun s => Finset.mem_erase
  have hle : T.wA - T.pen ≤ T.wA := by linarith [T.pen_pos]
  have key := conviction_floor (l := T.law r) (l' := T.law (r.erase e)) (a := T.accused) (Q := {T.victim})
    (A := fun s => T.ev s = e) (H := fun s => T.ev s = e ∧ C.bad s T.accused) (pen := T.pen)
    (harm := C.chance T.victim * T.harm) hj (T.law_feasible _) ha
    (fun s x h1 h2 => by
      rw [T.welfare_other r s x h1 (by simpa using h2), T.welfare_other (r.erase e) s x h1 (by simpa using h2)])
    hle ?_ ?_ ?_ ?_
  · unfold DueProcess.Trial.net
    rw [T.cost₁_id, T.cost₂_id, pG_eq, pI_eq]
    have := pr_split (C := C) (fun s => T.ev s = e) fun s => C.bad s T.accused
    rw [this] at key
    linarith
  · refine Or.inl fun s => ?_
    rw [T.welfare_accused, T.welfare_accused]
    simp only [hmem]
    constructor <;> intro h
    · constructor <;> split_ifs at h ⊢ <;> linarith [T.pen_pos]
    · exfalso; split_ifs at h <;> first | linarith [T.pen_pos] | simp_all
  · intro x hx
    rw [Finset.mem_singleton.1 hx]
    refine Or.inl fun s => ?_
    rw [T.welfare_victim, T.welfare_victim]
    simp only [hmem]
    have h1 := hS.start
    have h2 := hS.finish
    have h3 := T.harm_pos
    constructor <;> intro h
    · exfalso; split_ifs at h <;> first | linarith | simp_all
    · constructor <;> split_ifs at h ⊢ <;> linarith
  · intro s
    rw [T.welfare_accused, T.welfare_accused]
    simp only [hmem]
    split_ifs <;> first | linarith [T.pen_pos] | simp_all
  · intro s
    rw [Finset.sum_singleton, T.welfare_victim, T.welfare_victim]
    simp only [hmem]
    have h3 := T.harm_pos
    split_ifs <;> first | linarith | simp_all

end Trial

section Deter

variable {K : Type} (D : Criminal.DeterCase C K)

open Classical in

theorem deter_superior (hs : D.HarmSevere) {r : K}
    (hp : C.chance D.offender * D.pen * pr C (D.convicted r) <
      C.chance D.victim * D.harm * (pr C (D.commits D.never) - pr C (D.commits r))) :
    C.Superior (D.law r) (D.law D.never) := by
  have hne : Disjoint ({D.victim} : Finset W.Being) {D.offender} := by simpa using D.offender_ne_victim.symm
  have hv : ∀ q s, C.welfare (D.law q) s D.victim = D.wV - if D.commits q s then D.harm else 0 := D.welfare_victim
  have hof : ∀ s, C.welfare (D.law D.never) s D.offender = D.wA := fun s => by
    rw [D.welfare_offender, ite_eq_right (D.never_convicts s), sub_zero]
  have h0 : 0 < C.chance D.victim * D.harm := mul_pos (C.chance_pos _) D.harm_pos
  have h1 : 0 ≤ C.chance D.offender * D.pen := mul_nonneg (C.chance_pos _).le D.pen_pos.le
  have hown : own C (C.welfare (D.law r)) (C.welfare (D.law D.never)) D.victim =
      D.harm * (pr C (D.commits D.never) - pr C (D.commits r)) := by
    unfold own pr
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hv, hv]
    split_ifs <;> ring
  have hfall : 0 ≤ pr C (D.commits D.never) - pr C (D.commits r) := by
    by_contra hc
    have := mul_nonneg h1 (pr_nonneg (C := C) (D.convicted r))
    nlinarith
  refine superior_of_moves (S := ({D.victim} : Finset W.Being).disjUnion {D.offender} hne) (lo := D.wV - D.harm)
    (hi := D.wV) (fun s x hx => ?_) (by linarith [D.harm_pos]) (fun x hx => ?_) ?_
  · rw [Finset.mem_disjUnion, not_or, Finset.mem_singleton, Finset.mem_singleton] at hx
    exact (D.welfare_other r s x hx.2 hx.1).ge
  · rcases Finset.mem_disjUnion.1 hx with hx | hx <;> rw [Finset.mem_singleton.1 hx]
    · refine Or.inr ⟨D.wV - D.harm, D.wV, by linarith [D.harm_pos], fun s => ?_, Or.inl ⟨le_rfl, le_rfl, ?_⟩⟩
      · rw [hv, hv]; constructor <;> split_ifs <;> simp
      · rw [hown]; exact mul_nonneg D.harm_pos.le hfall
    · refine Or.inl fun s => ?_
      rw [hof, D.welfare_offender]
      have h2 := hs.start
      have h3 := hs.finish
      have h4 := D.pen_pos
      constructor <;> intro h <;> split_ifs at h ⊢ <;> first | (exfalso; linarith) | constructor <;> linarith
  · rw [net_eq_sum, Finset.sum_disjUnion, Finset.sum_singleton, Finset.sum_singleton, hown]
    have : own C (C.welfare (D.law r)) (C.welfare (D.law D.never)) D.offender = - (D.pen * pr C (D.convicted r)) := by
      unfold own pr
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hof, D.welfare_offender]
      split_ifs <;> ring
    rw [this]
    linarith

end Deter

section Numbers

open Worlds (humans)

noncomputable abbrev three (σ : Bool → Fin 3 → Fin 3 → ℝ) (h : ∀ l s b, 0 ≤ σ l s b) : Contract (humans 3) :=
  DueProcess.mk Bool (Fin 3) Unit (fun _ => 1) (fun _ => one_pos) (fun s b => s = b) (fun s => ⟨s, rfl⟩)
    (fun s => ⟨s + 1, by fin_cases s <;> decide⟩) (fun b => ⟨⟨b, rfl⟩, b + 1, by fin_cases b <;> decide⟩)
    (fun b b' => by simp only [Finset.sum_filter, Fin.sum_univ_three]; fin_cases b <;> fin_cases b' <;> simp) σ h
    fun _ _ _ => ()

variable {σ : Bool → Fin 3 → Fin 3 → ℝ} {h : ∀ l s b, 0 ≤ σ l s b}

open Classical in
theorem three_pr (A : Fin 3 → Prop) : pr (three σ h) A =
    (if A 0 then 1 else 0) + (if A 1 then 1 else 0) + if A 2 then 1 else 0 := by
  show ∑ s : Fin 3, (1 : ℝ) * _ = _
  simp only [one_mul, Fin.sum_univ_three]

theorem pr_one {A : Fin 3 → Prop} (a0 : A 0) (a1 : ¬ A 1) (a2 : ¬ A 2) : pr (three σ h) A = 1 := by
  rw [three_pr]; simp [a0, a1, a2]

theorem pr_two {A : Fin 3 → Prop} (a0 : ¬ A 0) (a1 : A 1) (a2 : A 2) : pr (three σ h) A = 2 := by
  rw [three_pr]; simp [a0, a1, a2]; norm_num

theorem pr_all {A : Fin 3 → Prop} (a0 : A 0) (a1 : A 1) (a2 : A 2) : pr (three σ h) A = 3 := by
  rw [three_pr]; simp [a0, a1, a2]; norm_num

theorem three_minority : BadMinority (three σ h) := ⟨fun b _ => by
  have e : ∀ b : Fin 3, pr (three σ h) (fun s => (three σ h).bad s b) = 1 := fun b => by
    show pr (three σ h) (fun s => s = b) = 1
    rw [three_pr]
    fin_cases b <;> simp
  rw [← pr_univ, ← pr_bad, e b, pr_all trivial trivial trivial]
  norm_num⟩

noncomputable def accused (l : Bool) (s b : Fin 3) : ℝ :=
  if l then (if b = 0 then 3 else 0) else if b = 1 ∧ s = 0 then 2 else 0

theorem accused_nonneg (l : Bool) (s b : Fin 3) : 0 ≤ accused l s b := by unfold accused; split_ifs <;> norm_num

noncomputable abbrev M := three accused accused_nonneg

theorem M_accused (s : Fin 3) : M.welfare true s (0 : Fin 3) = -3 ∧ M.welfare false s (0 : Fin 3) = 0 :=
  ⟨show -accused true s 0 = -3 by simp [accused], show -accused false s 0 = 0 by simp [accused]⟩

open Classical in
theorem M_victim (s : Fin 3) : M.welfare true s (1 : Fin 3) = 0 ∧
    M.welfare false s (1 : Fin 3) = 0 - if s = 0 then 2 else 0 :=
  ⟨show -accused true s 1 = 0 by simp [accused], show -accused false s 1 = _ by simp [accused]⟩

theorem M_out (s : Fin 3) (x : Fin 3) (h1 : x ≠ 0) (h2 : x ≠ 1) : M.welfare true s x = M.welfare false s x := by
  show -accused true s x = -accused false s x
  simp [accused, h1, h2]

theorem M_move_accused : Move M (-3) 0 (M.welfare false) (M.welfare true) (0 : Fin 3) := Or.inl fun s => by
  rw [(M_accused s).1, (M_accused s).2]; norm_num

theorem M_move_victim : ∀ x ∈ ({(1 : Fin 3)} : Finset (Fin 3)), Move M (-3) 0 (M.welfare false) (M.welfare true) x := by
  intro x hx
  rw [Finset.mem_singleton.1 hx]
  refine Or.inl fun s => ?_
  rw [(M_victim s).1, (M_victim s).2]
  split_ifs <;> norm_num

open Classical in

example : ¬ M.Justified true := by
  refine no_conviction_on_prior (C := M) (l := true) (l' := false) (a := (0 : Fin 3)) (Q := ({(1 : Fin 3)} : Finset (Fin 3)))
    (A := fun _ => True) (G := fun s => M.bad s (0 : Fin 3)) (pen := 3) (harm := 2) trivial (by decide)
    (fun s x h1 h2 => (M_out s x h1 (by simpa using h2)).le) (lo := -3) (hi := 0) (by norm_num) M_move_accused M_move_victim
    (fun s => by rw [(M_accused s).1, (M_accused s).2]; norm_num) (fun s => ?_) (by norm_num) ?_
    (prior_below three_minority trivial (by norm_num) ?_) ?_
  · rw [Finset.sum_singleton, (M_victim s).1, (M_victim s).2]
    have hb : M.bad s (0 : Fin 3) ↔ s = (0 : Fin 3) := Iff.rfl
    have hc : M.chance (1 : Fin 3) = 1 := rfl
    rw [hc]
    by_cases q : s = (0 : Fin 3)
    · rw [ite_eq_left q, ite_eq_left ⟨trivial, hb.2 q⟩]; norm_num
    · rw [ite_eq_right q, ite_eq_right fun h' => q (hb.1 h'.2)]; norm_num
  · rw [pr_all trivial trivial trivial]; norm_num
  · have hc : M.chance (0 : Fin 3) = 1 := rfl
    rw [hc]; norm_num
  · have g0 : M.bad (0 : Fin 3) (0 : Fin 3) := rfl
    have g1 : ¬ M.bad (1 : Fin 3) (0 : Fin 3) := (by decide : ¬ (1 : Fin 3) = 0)
    have g2 : ¬ M.bad (2 : Fin 3) (0 : Fin 3) := (by decide : ¬ (2 : Fin 3) = 0)
    rw [pr_one ⟨trivial, g0⟩ (fun h' => g1 h'.2) (fun h' => g2 h'.2), pr_two (fun h' => h' g0) g1 g2,
      pr_two (fun h' => h'.2 g0) ⟨trivial, g1⟩ ⟨trivial, g2⟩, pr_one (A := fun s => M.bad s (0 : Fin 3)) g0 g1 g2]
    norm_num

open Classical in

example : M.Prefers false true := by
  refine (acquittal_iff (C := M) (l := true) (l' := false) (a := (0 : Fin 3)) (vic := (1 : Fin 3)) (A := fun _ => True)
    (H := fun s => s = (0 : Fin 3)) (pen := 3) (harm := 2) (wA := 0) (wV := 0) (by decide) (by norm_num) (by norm_num)
    (fun s => by rw [(M_accused s).1]; norm_num) (fun s => (M_accused s).2) (fun s => (M_victim s).1)
    (fun s => by rw [(M_victim s).2]; congr) (fun s x h1 h2 => (M_out s x h1 h2).symm) ?_).2 ⟨by norm_num, ?_⟩
  · rw [pr_one (A := fun s => s = 0) rfl (by decide) (by decide)]; norm_num
  · have hc : ∀ x, M.chance x = 1 := fun _ => rfl
    rw [pr_one (A := fun s => s = 0) rfl (by decide) (by decide), pr_all trivial trivial trivial, hc]
    norm_num

noncomputable def proved (l : Bool) (s b : Fin 3) : ℝ :=
  if s = 0 then (if l then (if b = 0 then 2 else 0) else if b = 0 then 0 else 2) else 0

theorem proved_nonneg (l : Bool) (s b : Fin 3) : 0 ≤ proved l s b := by unfold proved; split_ifs <;> norm_num

noncomputable abbrev N := three proved proved_nonneg

theorem N_value (l : Bool) (T : ℕ) : N.value T id l = if l then -2 else -4 := by
  show ∑ s : Fin 3, ∑ b ∈ (humans 3).upto T, (1 : ℝ) * 1 * (-proved l s b) = _
  rw [show (humans 3).upto T = (Finset.univ : Finset (Fin 3)) from Worlds.upto_humans 3 T]
  simp only [Fin.sum_univ_three]
  cases l <;> norm_num [proved]

theorem N_justified : N.Justified true := ⟨trivial, fun k _ => by
  cases k
  · exact not_superior_of_lt chooser_id (Eventually.of_forall fun T => by rw [N_value, N_value]; norm_num)
  · exact superior_irrefl _⟩

example : shortfall N ({(0 : Fin 3)} : Finset (Fin 3)) (N.welfare false) (N.welfare true) ≤
    shortfall N ({(1 : Fin 3), (2 : Fin 3)} : Finset (Fin 3)) (N.welfare true) (N.welfare false) := by
  refine inflicts_le_prevents (C := N) (lo := -2) (hi := 0) N_justified trivial (by decide) (fun s x h1 h2 => ?_)
    (by norm_num) fun x _ => Or.inl fun s => ?_
  · exfalso
    revert h1 h2
    revert x
    intro (x : Fin 3)
    fin_cases x <;> decide
  · have key : ∀ s x : Fin 3, (-proved true s x < -proved false s x → -proved true s x ≤ -2 ∧ -proved false s x ≤ 0) ∧
        (-proved false s x < -proved true s x → -2 ≤ -proved false s x ∧ 0 ≤ -proved true s x) := by
      intro s x
      fin_cases s <;> fin_cases x <;> norm_num [proved]
    exact key s x

noncomputable def proof (l : Bool) (s b : Fin 3) : ℝ :=
  if l then (if b = 1 ∧ s = 0 then 1 else 0) else if b = 0 ∧ s ≠ 0 then 1 else 0

theorem proof_nonneg (l : Bool) (s b : Fin 3) : 0 ≤ proof l s b := by unfold proof; split_ifs <;> norm_num

noncomputable abbrev B := three proof proof_nonneg

example : B.Superior true false := by
  have key : ∀ s x : Fin 3, (-proof false s x < -proof true s x → -proof false s x ≤ -1 ∧ -proof true s x ≤ 0) ∧
      (-proof true s x < -proof false s x → -1 ≤ -proof true s x ∧ 0 ≤ -proof false s x) := by
    intro s x
    fin_cases s <;> fin_cases x <;> norm_num [proof]
  refine burden_on_accusation (C := B) three_minority (cl := (1 : Fin 3)) (df := (0 : Fin 3)) (kA := 1) (kD := 1)
    (lo := -1) (hi := 0) (by decide) trivial one_pos le_rfl (fun s x h1 h2 => ?_) (fun s => ?_) (fun s => ?_) (by norm_num)
    (Or.inl fun s => key s 0) (Or.inl fun s => key s 1)
  · show -proof false s x ≤ -proof true s x
    simp [proof, h1, h2]
  · have hb : B.bad s (0 : Fin 3) ↔ s = (0 : Fin 3) := Iff.rfl
    show -proof true s 1 = -proof false s 1 - _
    by_cases q : s = (0 : Fin 3)
    · rw [ite_eq_left (hb.2 q)]; simp [proof, q]
    · rw [ite_eq_right fun h' => q (hb.1 h')]; simp [proof, q]
  · have hb : B.bad s (0 : Fin 3) ↔ s = (0 : Fin 3) := Iff.rfl
    show -proof true s 0 = -proof false s 0 + _
    by_cases q : s = (0 : Fin 3)
    · rw [ite_eq_left (hb.2 q)]; simp [proof, q]
    · rw [ite_eq_right fun h' => q (hb.1 h')]; simp [proof, q]

end Numbers

end Lex.BareCourtCases
