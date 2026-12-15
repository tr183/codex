import Lex.WarLaw

open Finset Filter

namespace Lex.ForceDefence

open Contract (superior_irrefl superior_asymm not_superior_of_lt superior_of_paretoBetter PairShift)

section Property

theorem honest_le_goods {δ v u D : ℝ} (hδ1 : δ ≤ 1) (hv : 0 ≤ v) (huD : 0 ≤ u * D) : δ * v - u * D ≤ v := by
  nlinarith

variable {W : World} {C : Contract W}

theorem lethal_property_rule_superior {lL lM : C.Law} {o : W.Being} {G : Finset W.Being} {A : ℝ}
    {hon : C.State → ℝ} (hE : Contract.Exception C lL lM o G A hon) {lo hi : ℝ} (hB : Contract.Banded C lL lM lo hi)
    (hlh : lo < hi) {v : ℝ} (hv : ∀ s, ¬ C.bad s o → hon s ≤ v) (hv0 : 0 ≤ v) (hA : 0 < A)
    (hp : v / (v + A) < Contract.pBad C o / Contract.mass C) : C.Superior lM lL :=
  hE.rule_superior_above_bound hB hlh hv hv0 hA hp

theorem lethal_property_not_justified {lL lM : C.Law} {o : W.Being} {G : Finset W.Being} {A : ℝ}
    {hon : C.State → ℝ} (hE : Contract.Exception C lL lM o G A hon) (hM : lM ∈ C.feasible) {lo hi : ℝ}
    (hB : Contract.Banded C lL lM lo hi) (hlh : lo < hi) {v : ℝ} (hv : ∀ s, ¬ C.bad s o → hon s ≤ v) (hv0 : 0 ≤ v)
    (hA : 0 < A) (hp : v / (v + A) < Contract.pBad C o / Contract.mass C) : ¬ C.Justified lL :=
  fun hj => hj.2 lM hM (lethal_property_rule_superior hE hB hlh hv hv0 hA hp)

theorem lethal_property_bound_lt_half_iff {v A : ℝ} (hv : 0 ≤ v) (hA : 0 < A) :
    v / (v + A) < 1 / 2 ↔ v < A :=
  Chooser.ratio_lt_half_iff (by linarith)

theorem lethal_property_util_iff {lL lM : C.Law} {o : W.Being} {G : Finset W.Being} {A : ℝ} {hon : C.State → ℝ}
    (hE : Contract.Exception C lL lM o G A hon) :
    (∀ᶠ T in atTop, C.value T id lL < C.value T id lM) ↔ Contract.honestTotal C o hon < Contract.pBad C o * A :=
  hE.util_iff

end Property

section Retreat

variable {W : World} {C : Contract W}

def Fought (C : Contract W) (lS lR : C.Law) (att vic : C.State → W.Being) (c f : ℝ) (s : C.State) : Prop :=
  ∃ w, C.welfare lS s (att s) = w - f ∧ C.welfare lS s (vic s) = w ∧ C.welfare lR s (att s) = w ∧
    C.welfare lR s (vic s) = w - c

def LetThrough (C : Contract W) (lS lR : C.Law) (att vic : C.State → W.Being) (c : ℝ) (s : C.State) : Prop :=
  ∃ w, C.welfare lS s (att s) = w ∧ C.welfare lS s (vic s) = w ∧ C.welfare lR s (att s) = w ∧
    C.welfare lR s (vic s) = w - c

structure Retreat (C : Contract W) (lS lR : C.Law) (att vic : C.State → W.Being) (c f : ℝ) : Prop where
  ne : ∀ s, att s ≠ vic s
  alike : ∀ s, C.chance (att s) = C.chance (vic s)
  others : ∀ s b, b ≠ att s → b ≠ vic s → C.welfare lS s b = C.welfare lR s b
  cases : ∀ s, (C.welfare lS s (att s) = C.welfare lR s (att s) ∧ C.welfare lS s (vic s) = C.welfare lR s (vic s))
    ∨ Fought C lS lR att vic c f s ∨ LetThrough C lS lR att vic c s

theorem retreat_superior {lS lR : C.Law} {att vic : C.State → W.Being} {c f : ℝ} (h : Retreat C lS lR att vic c f)
    (hc : 0 ≤ c) (hcf : c < f) (hno : ∀ s, ¬ LetThrough C lS lR att vic c s) (hf : ∃ s, Fought C lS lR att vic c f s) :
    C.Superior lR lS := by
  refine Contract.PairShift.superior (x := vic) (y := att) ⟨fun s => (h.ne s).symm, fun s => (h.alike s).symm, fun s => ?_,
    fun s b h1 h2 => (h.others s b h2 h1).le, ?_⟩
  · rcases h.cases s with ⟨e1, e2⟩ | ⟨w, e1, e2, e3, e4⟩ | hl
    · exact Or.inl ⟨e2.le, e1.le⟩
    · refine Or.inr ⟨?_, ?_, ?_⟩ <;> linarith
    · exact absurd hl (hno s)
  · obtain ⟨s, w, e1, e2, e3, e4⟩ := hf
    exact ⟨s, Or.inl (by linarith)⟩

theorem stand_superior {lS lR : C.Law} {att vic : C.State → W.Being} {c f : ℝ} (h : Retreat C lS lR att vic c f)
    (hf : 0 ≤ f) (hfc : f ≤ c)
    (hgain : ∃ s, (Fought C lS lR att vic c f s ∧ f < c) ∨ (LetThrough C lS lR att vic c s ∧ 0 < c)) :
    C.Superior lS lR := by
  refine Contract.PairShift.superior (x := att) (y := vic) ⟨h.ne, h.alike, fun s => ?_,
    fun s b h1 h2 => (h.others s b h1 h2).ge, ?_⟩
  · rcases h.cases s with ⟨e1, e2⟩ | ⟨w, e1, e2, e3, e4⟩ | ⟨w, e1, e2, e3, e4⟩
    · exact Or.inl ⟨e1.ge, e2.ge⟩
    · refine Or.inr ⟨?_, ?_, ?_⟩ <;> linarith
    · refine Or.inl ⟨?_, ?_⟩ <;> linarith
  · obtain ⟨s, ⟨⟨w, e1, e2, e3, e4⟩, hlt⟩ | ⟨⟨w, e1, e2, e3, e4⟩, hlt⟩⟩ := hgain
    · exact ⟨s, Or.inl (by linarith)⟩
    · exact ⟨s, Or.inl (by linarith)⟩

theorem retreat_superior_iff {lS lR : C.Law} {att vic : C.State → W.Being} {c f : ℝ} (h : Retreat C lS lR att vic c f)
    (hc : 0 ≤ c) (hf0 : 0 ≤ f) (hne : c ≠ f) (hno : ∀ s, ¬ LetThrough C lS lR att vic c s)
    (hf : ∃ s, Fought C lS lR att vic c f s) : C.Superior lR lS ↔ c < f := by
  refine ⟨fun hs => ?_, fun hcf => retreat_superior h hc hcf hno hf⟩
  by_contra hcf
  have hfc : f < c := lt_of_le_of_ne (not_lt.1 hcf) (Ne.symm hne)
  obtain ⟨s, hs'⟩ := hf
  exact superior_asymm (stand_superior h hf0 hfc.le ⟨s, Or.inl ⟨hs', hfc⟩⟩) hs

end Retreat

section Bystanders

variable {W : World} {C : Contract W}

theorem means_defence_rule_superior {lS lR : C.Law} {o : W.Being} {G : Finset W.Being} {A : ℝ}
    {hon : C.State → ℝ} (hE : Contract.Exception C lS lR o G A hon) {lo hi : ℝ} (hB : Contract.Banded C lS lR lo hi)
    (hlh : lo < hi) {q e k S D : ℝ}
    (hrel : Contract.honestTotal C o hon ≤
      (Contract.mass C - Contract.pBad C o) * PersonalRights.useGain q e (k * S) D)
    (hu : 0 ≤ PersonalRights.useGain q e (k * S) D) (hA : 0 < A)
    (hp : PersonalRights.tortureBound q e (k * S) D A < Contract.pBad C o / Contract.mass C) : C.Superior lR lS :=
  WarLaw.means_rule_superior hE hB hlh hrel hu hA hp

theorem honestTotal_ge {o : W.Being} {hon : C.State → ℝ} {h : ℝ} (hh : ∀ s, ¬ C.bad s o → h ≤ hon s) :
    (Contract.mass C - Contract.pBad C o) * h ≤ Contract.honestTotal C o hon := by
  classical
  have hsplit := Finset.sum_filter_add_sum_filter_not C.states (fun s => C.bad s o) C.prob
  have hg : ∑ s ∈ C.states.filter (fun s => ¬ C.bad s o), C.prob s = Contract.mass C - Contract.pBad C o := by
    unfold Contract.mass Contract.pBad
    linarith
  unfold Contract.honestTotal
  rw [← hg, Finset.sum_mul]
  exact Finset.sum_le_sum fun s hs =>
    mul_le_mul_of_nonneg_left (hh s (Finset.mem_filter.1 hs).2) (C.prob_pos s).le

theorem incidental_defence_ban_not_superior (hG : BadMinority C) {lS lR : C.Law} {o : W.Being}
    {G : Finset W.Being} {A : ℝ} {hon : C.State → ℝ} (hE : Contract.Exception C lS lR o G A hon) {h : ℝ}
    (hh : ∀ s, ¬ C.bad s o → h ≤ hon s) (hA : 0 < A) (hAh : A ≤ h) : ¬ C.Superior lR lS := by
  refine WarLaw.hand_not_beaten hE ?_
  have h1 := honestTotal_ge (C := C) hh
  have h2 := hG.lt_half o hE.official
  have h3 := Contract.pBad_nonneg (C := C) o
  have hm : Contract.mass C = ∑ s ∈ C.states, C.prob s := rfl
  have h4 : Contract.pBad C o * A ≤ Contract.pBad C o * h := mul_le_mul_of_nonneg_left hAh h3
  have h5 : Contract.pBad C o * h < (Contract.mass C - Contract.pBad C o) * h := by
    have : Contract.pBad C o < Contract.mass C - Contract.pBad C o := by rw [hm]; linarith
    exact mul_lt_mul_of_pos_right this (by linarith)
  linarith

theorem status_targeting_superior {lN lT : C.Law} {mem vic : C.State → W.Being} (h : PairShift C lN lT mem vic)
    (hT : lT ∈ C.feasible) : C.Superior lT lN ∧ ¬ C.Justified lN :=
  ⟨h.superior, h.not_justified hT⟩

end Bystanders

namespace Models

open Worlds (mk3 mk3_value mk3_badMinority mk3_justified_iff fin3_succ_ne)

variable {kd : Fin 3 → Kind} {hna : ∀ b, kd b ≠ .animal}

noncomputable def wPF (l : Bool) (s : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  if l then 2 else (if b = s.1 + 1 then 0 else 2)

theorem deterred_lethal_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lL lM : C.Law),
      BadMinority C ∧ C.Superior lL lM ∧ ¬ C.Justified lM ∧ C.Justified lL := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit wPF (fun _ _ _ => ()) (fun _ _ => True)
  have hP : C.ParetoBetter true false := by
    refine ⟨fun s b => ?_, ⟨((0 : Fin 3), ()), 1, ?_⟩⟩
    · show wPF false s b ≤ wPF true s b
      simp only [wPF, ite_true, Bool.false_eq_true, ite_false]
      split_ifs <;> norm_num
    · show wPF false ((0 : Fin 3), ()) 1 < wPF true ((0 : Fin 3), ()) 1
      norm_num [wPF]
  have hs : C.Superior true false := superior_of_paretoBetter hP
  exact ⟨C, true, false, mk3_badMinority _ _ _, hs, fun hj => hj.2 true (Set.mem_univ _) hs,
    (mk3_justified_iff _ _ _ true).2 (superior_asymm hs)⟩

noncomputable def wPA (l : Bool) (s : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  if s.1 = 0 then (if l ∧ b = 1 then -4 else 2) else (if l then 2 else (if b = s.1 + 1 then 0 else 2))

noncomputable def honPA (s : Fin 3 × Unit) : ℝ := if s.1 = 0 then 0 else 2

theorem abused_lethal_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lL lM : C.Law) (G : Finset (Fin 3)) (hon : C.State → ℝ),
      BadMinority C ∧ Contract.Exception C lL lM 0 G 6 hon ∧ Contract.Banded C lL lM 0 2 ∧
        (∀ s, ¬ C.bad s 0 → hon s ≤ 2) ∧ C.Superior lM lL ∧ ¬ C.Justified lL ∧ C.Justified lM := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit wPA (fun _ _ _ => ()) (fun _ _ => True)
  have hE : Contract.Exception C true false 0 univ 6 honPA := by
    refine ⟨trivial, fun s b hb => absurd (Finset.mem_univ b) hb, fun s hs => ?_, fun s hs => ?_⟩
    · have h0 : s.1 = 0 := hs.symm
      show ∑ b : Fin 3, (1 : ℝ) * (wPA true s b - wPA false s b) = -6
      norm_num [Fin.sum_univ_three, wPA, h0]
    · have h0 : s.1 ≠ 0 := fun h => hs h.symm
      show ∑ b : Fin 3, (1 : ℝ) * (wPA true s b - wPA false s b) = honPA s
      rcases s with ⟨j, u⟩
      fin_cases j
      · exact absurd rfl h0
      · norm_num [Fin.sum_univ_three, wPA, honPA]
      · norm_num [Fin.sum_univ_three, wPA, honPA]
  have hB : Contract.Banded C true false 0 2 := by
    intro s b
    show (wPA true s b < wPA false s b → wPA true s b ≤ 0 ∧ wPA false s b ≤ 2) ∧
      (wPA false s b < wPA true s b → 0 ≤ wPA false s b ∧ 2 ≤ wPA true s b)
    rcases s with ⟨j, z⟩
    fin_cases j <;> fin_cases b <;> norm_num [wPA]
  have hv : ∀ s, ¬ C.bad s 0 → honPA s ≤ 2 := fun s _ => by unfold honPA; split_ifs <;> norm_num
  have e2 : Contract.pBad C 0 = 1 := by
    rw [Contract.pBad, Finset.sum_filter]
    simp [C, Fintype.sum_prod_type, Fin.sum_univ_three, Worlds.badJ]
  have e3 : Contract.mass C = 3 := by
    change ∑ _s : Fin 3 × Unit, (1 : ℝ) = 3
    simp
  have hsup : C.Superior false true :=
    lethal_property_rule_superior hE hB (by norm_num) hv (by norm_num) (by norm_num)
      (by rw [e2, e3]; norm_num)
  exact ⟨C, true, false, univ, honPA, mk3_badMinority _ _ _, hE, hB, hv, hsup,
    fun hj => hj.2 false (Set.mem_univ _) hsup, (mk3_justified_iff _ _ _ false).2 (superior_asymm hsup)⟩

noncomputable def wRT (l : Bool) (s : Fin 3 × Unit) (b : Fin 3) : ℝ :=
  if l then (if b = s.1 + 1 then -1 else 0) else (if b = s.1 then -2 else 0)

theorem retreat_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lS lR : C.Law) (att vic : C.State → Fin 3),
      BadMinority C ∧ Retreat C lS lR att vic 1 2 ∧ C.Superior lR lS ∧ C.Justified lR ∧ ¬ C.Justified lS := by
  let C := mk3 (kd := kd) (hna := hna) Unit Bool Unit wRT (fun _ _ _ => ()) (fun _ _ => True)
  have hR : Retreat C false true (fun s => s.1) (fun s => s.1 + 1) 1 2 := by
    refine ⟨fun s => (fin3_succ_ne s.1).symm, fun _ => rfl, fun s b h1 h2 => ?_, fun s => Or.inr (Or.inl ⟨0, ?_⟩)⟩
    · show wRT false s b = wRT true s b
      rcases s with ⟨j, z⟩
      fin_cases j <;> fin_cases b <;> simp_all [wRT]
    · show wRT false s s.1 = 0 - 2 ∧ wRT false s (s.1 + 1) = 0 ∧ wRT true s s.1 = 0 ∧ wRT true s (s.1 + 1) = 0 - 1
      rcases s with ⟨j, z⟩
      fin_cases j <;> norm_num [wRT]
  have hno : ∀ s, ¬ LetThrough C false true (fun s => s.1) (fun s => s.1 + 1) 1 s := by
    rintro s ⟨w, e1, e2, e3, e4⟩
    change wRT false s s.1 = w at e1
    change wRT true s s.1 = w at e3
    rcases s with ⟨j, z⟩
    fin_cases j <;> norm_num [wRT] at e1 e3 <;> linarith
  have hf : ∃ s, Fought C false true (fun s => s.1) (fun s => s.1 + 1) 1 2 s := by
    refine ⟨((0 : Fin 3), ()), 0, ?_⟩
    show wRT false ((0 : Fin 3), ()) 0 = 0 - 2 ∧ wRT false ((0 : Fin 3), ()) (0 + 1) = 0 ∧
      wRT true ((0 : Fin 3), ()) 0 = 0 ∧ wRT true ((0 : Fin 3), ()) (0 + 1) = 0 - 1
    norm_num [wRT]
  have hs := retreat_superior hR (by norm_num) (by norm_num) hno hf
  exact ⟨C, false, true, _, _, mk3_badMinority _ _ _, hR, hs,
    (mk3_justified_iff _ _ _ true).2 (superior_asymm hs), fun hj => hj.2 true (Set.mem_univ _) hs⟩

noncomputable def wRS (l : Bool) (s : Fin 3 × Fin 3) (b : Fin 3) : ℝ :=
  if l then (if b = s.1 + 1 then -1 else 0) else (if s.2 = 0 ∧ b = s.1 then -2 else 0)

theorem retreat_split_model :
    ∃ (C : Contract (Worlds.pers 3 kd hna)) (lS lR : C.Law) (att vic : C.State → Fin 3),
      BadMinority C ∧ Retreat C lS lR att vic 1 2 ∧
      (∀ T, C.value T id lR < C.value T id lS) ∧
      (∀ T, C.value T (fun x => min x (-1)) lS < C.value T (fun x => min x (-1)) lR) ∧
      C.Justified lS ∧ C.Justified lR := by
  let C := mk3 (kd := kd) (hna := hna) (Fin 3) Bool Unit wRS (fun _ _ _ => ()) (fun _ _ => True)
  have hR : Retreat C false true (fun s => s.1) (fun s => s.1 + 1) 1 2 := by
    refine ⟨fun s => (fin3_succ_ne s.1).symm, fun _ => rfl, fun s b h1 h2 => ?_, fun s => Or.inr ?_⟩
    · show wRS false s b = wRS true s b
      rcases s with ⟨j, z⟩
      fin_cases j <;> fin_cases b <;> fin_cases z <;> simp_all [wRS]
    · have hw : ∀ l s b, C.welfare l s b = wRS l s b := fun _ _ _ => rfl
      rcases s with ⟨j, z⟩
      simp only [Fought, LetThrough, hw]
      fin_cases z
      · refine Or.inl ⟨0, ?_⟩
        fin_cases j <;> norm_num [wRS]
      · refine Or.inr ⟨0, ?_⟩
        fin_cases j <;> norm_num [wRS]
      · refine Or.inr ⟨0, ?_⟩
        fin_cases j <;> norm_num [wRS]
  have hU : ∀ T, C.value T id true < C.value T id false := fun T => by
    rw [mk3_value, mk3_value]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three]
    norm_num [wRS]
  have hM : ∀ T, C.value T (fun x => min x (-1)) false < C.value T (fun x => min x (-1)) true := fun T => by
    rw [mk3_value, mk3_value]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three]
    norm_num [wRS]
  exact ⟨C, false, true, _, _, mk3_badMinority _ _ _, hR, hU, hM,
    (mk3_justified_iff _ _ _ false).2 (not_superior_of_lt chooser_id (Filter.Eventually.of_forall hU)),
    (mk3_justified_iff _ _ _ true).2 (not_superior_of_lt (chooser_min (-1)) (Filter.Eventually.of_forall hM))⟩

end Models

end Lex.ForceDefence
