import Lex.BareCourtCases
import Lex.BurdensFunds

namespace Lex.BareGroups

open Finset Contract Filter BareAnyTwo BareReform BareVerdicts

variable {W : World} {C : Contract W} {l l' : C.Law} {G Q : Finset W.Being} {A B : W.Being → C.State → Prop} {w d v e : ℝ}

open Classical in

theorem fall (φ : ℝ → ℝ) (A B : C.State → Prop) : ∑ s ∈ C.states, C.prob s *
    (φ (w - if B s then d else 0) - φ (w - if A s then d else 0)) = (φ w - φ (w - d)) * (pr C A - pr C B) := by
  unfold pr
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs <;> simp <;> ring

noncomputable def rarer (C : Contract W) (G : Finset W.Being) (A B : W.Being → C.State → Prop) : ℝ :=
  ∑ x ∈ G, C.chance x * (pr C (A x) - pr C (B x))

open Classical in

theorem delta_eq (hd : Disjoint G Q) (hG : ∀ x ∈ G, ∀ s, C.welfare l s x = w - if A x s then d else 0)
    (hG' : ∀ x ∈ G, ∀ s, C.welfare l' s x = w - if B x s then d else 0)
    (hQ : ∀ x ∈ Q, ∀ s, C.welfare l s x = v - if A x s then e else 0)
    (hQ' : ∀ x ∈ Q, ∀ s, C.welfare l' s x = v - if B x s then e else 0) (φ : ℝ → ℝ) :
    delta C (G.disjUnion Q hd) φ l' l = (φ w - φ (w - d)) * rarer C G A B - (φ v - φ (v - e)) * rarer C Q B A := by
  unfold delta rarer
  rw [Finset.sum_comm, Finset.sum_disjUnion, Finset.mul_sum, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun x hx => ?_
    have := fall (C := C) (w := w) (d := d) φ (A x) (B x)
    rw [show (φ w - φ (w - d)) * (C.chance x * (pr C (A x) - pr C (B x))) =
      C.chance x * ((φ w - φ (w - d)) * (pr C (A x) - pr C (B x))) by ring, ← this, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [hG x hx, hG' x hx]; ring
  · refine Finset.sum_congr rfl fun x hx => ?_
    have := fall (C := C) (w := v) (d := e) φ (A x) (B x)
    rw [show -((φ v - φ (v - e)) * (C.chance x * (pr C (B x) - pr C (A x)))) =
      C.chance x * ((φ v - φ (v - e)) * (pr C (A x) - pr C (B x))) by ring, ← this, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [hQ x hx, hQ' x hx]; ring

theorem rarer_swap : rarer C Q A B = -rarer C Q B A := by
  unfold rarer
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring

open Classical in

theorem groups_iff (hd : Disjoint G Q) (hG : ∀ x ∈ G, ∀ s, C.welfare l s x = w - if A x s then d else 0)
    (hG' : ∀ x ∈ G, ∀ s, C.welfare l' s x = w - if B x s then d else 0)
    (hQ : ∀ x ∈ Q, ∀ s, C.welfare l s x = v - if A x s then e else 0)
    (hQ' : ∀ x ∈ Q, ∀ s, C.welfare l' s x = v - if B x s then e else 0)
    (ho : ∀ s x, x ∉ G → x ∉ Q → C.welfare l' s x = C.welfare l s x) (hd0 : 0 ≤ d) (he : 0 < e)
    (hF : 0 < rarer C Q B A) :
    C.Prefers l' l ↔ w - d ≤ v - e ∧ rarer C Q B A * e ≤ rarer C G A B * (min w v - (w - d)) := by
  have ho' : ∀ s x, x ∉ G.disjUnion Q hd → C.welfare l' s x = C.welfare l s x := fun s x hx => by
    rw [Finset.mem_disjUnion, not_or] at hx; exact ho s x hx.1 hx.2
  rw [BurdensFunds.prefers_iff_delta _ ho']
  simp only [delta_eq hd hG hG' hQ hQ']
  rcases le_or_gt 0 (rarer C G A B) with hP | hP
  · have k := RetreatRegion.gain_covers_iff (P := rarer C G A B) (Q := rarer C Q B A) (f := d) (c := e) (wA := w) (wD := v)
      hP hF.le hd0 he.le
    unfold RetreatRegion.GainCovers at k
    rw [or_iff_right (mul_pos hF he).ne'] at k
    have e1 : d - max (w - v) 0 = min w v - (w - d) := by
      rcases le_total w v with q | q
      · rw [max_eq_right (by linarith), min_eq_left q]; ring
      · rw [max_eq_left (by linarith), min_eq_right q]; ring
    rw [e1] at k
    rw [← k]
    exact forall_congr' fun φ => imp_congr_right fun _ => ⟨fun h => by linarith, fun h => by linarith⟩
  · constructor
    · intro h
      have := h id chooser_id
      simp only [id] at this
      nlinarith [mul_pos hF he, mul_nonneg hd0 (neg_pos.2 hP).le]
    · rintro ⟨h1, h2⟩
      have h3 : 0 ≤ min w v - (w - d) := sub_nonneg.2 (le_min (by linarith) (by linarith))
      nlinarith [mul_pos hF he, mul_nonneg h3 (neg_pos.2 hP).le]

open Classical in

theorem groups_superior (hd : Disjoint G Q) (hG : ∀ x ∈ G, ∀ s, C.welfare l s x = w - if A x s then d else 0)
    (hG' : ∀ x ∈ G, ∀ s, C.welfare l' s x = w - if B x s then d else 0)
    (hQ : ∀ x ∈ Q, ∀ s, C.welfare l s x = v - if A x s then e else 0)
    (hQ' : ∀ x ∈ Q, ∀ s, C.welfare l' s x = v - if B x s then e else 0)
    (ho : ∀ s x, x ∉ G → x ∉ Q → C.welfare l' s x = C.welfare l s x) (hd0 : 0 ≤ d) (he : 0 < e)
    (hP : 0 ≤ rarer C G A B) (hend : 0 < rarer C Q B A → w - d ≤ v - e)
    (hlt : rarer C Q B A * e < rarer C G A B * (min w v - (w - d))) : C.Superior l' l := by
  have ho' : ∀ s x, x ∉ G.disjUnion Q hd → C.welfare l' s x = C.welfare l s x := fun s x hx => by
    rw [Finset.mem_disjUnion, not_or] at hx; exact ho s x hx.1 hx.2
  have hid : 0 < delta C (G.disjUnion Q hd) id l' l := by
    rw [delta_eq hd hG hG' hQ hQ']
    simp only [id]
    have : rarer C G A B * (min w v - (w - d)) ≤ rarer C G A B * d :=
      mul_le_mul_of_nonneg_left (by linarith [min_le_left w v]) hP
    linarith
  refine superior_of_delta _ ho' ?_ hid
  rcases lt_or_ge 0 (rarer C Q B A) with hF | hF
  · exact (BurdensFunds.prefers_iff_delta _ ho').1
      ((groups_iff hd hG hG' hQ hQ' ho hd0 he hF).2 ⟨hend hF, hlt.le⟩)
  · intro φ hφ
    rw [delta_eq hd hG hG' hQ hQ']
    have h1 : 0 ≤ φ w - φ (w - d) := sub_nonneg.2 (hφ.1 (by linarith))
    have h2 : 0 ≤ φ v - φ (v - e) := sub_nonneg.2 (hφ.1 (by linarith))
    nlinarith [mul_nonneg h1 hP, mul_nonneg h2 (neg_nonneg.2 hF)]

open Classical in

theorem groups_not_justified (hd : Disjoint G Q) (hG : ∀ x ∈ G, ∀ s, C.welfare l s x = w - if A x s then d else 0)
    (hG' : ∀ x ∈ G, ∀ s, C.welfare l' s x = w - if B x s then d else 0)
    (hQ : ∀ x ∈ Q, ∀ s, C.welfare l s x = v - if A x s then e else 0)
    (hQ' : ∀ x ∈ Q, ∀ s, C.welfare l' s x = v - if B x s then e else 0)
    (ho : ∀ s x, x ∉ G → x ∉ Q → C.welfare l' s x = C.welfare l s x) (hd0 : 0 ≤ d) (he : 0 < e)
    (hP : 0 ≤ rarer C G A B) (hend : 0 < rarer C Q B A → w - d ≤ v - e)
    (hlt : rarer C Q B A * e < rarer C G A B * (min w v - (w - d))) (hf : l' ∈ C.feasible) : ¬ C.Justified l :=
  not_justified_of_superior hf (groups_superior hd hG hG' hQ hQ' ho hd0 he hP hend hlt)

open Classical in

theorem alike_iff (hG : ∀ x ∈ G, ∀ s, C.welfare l s x = w - if A x s then d else 0)
    (hG' : ∀ x ∈ G, ∀ s, C.welfare l' s x = w - if B x s then d else 0)
    (ho : ∀ s x, x ∉ G → C.welfare l' s x = C.welfare l s x) (hd : 0 < d) :
    (C.Prefers l' l ↔ 0 ≤ rarer C G A B) ∧ (C.Superior l' l ↔ 0 < rarer C G A B) := by
  have e : ∀ φ, delta C G φ l' l = (φ w - φ (w - d)) * rarer C G A B := fun φ => by
    have := delta_eq (C := C) (l := l) (l' := l') (G := G) (Q := ∅) (A := A) (B := B) (v := 0) (e := 0)
      (Finset.disjoint_empty_right _) hG hG' (by simp) (by simp) φ
    simpa [rarer] using this
  have hφ0 : ∀ φ, Chooser φ → 0 ≤ φ w - φ (w - d) := fun φ hφ => sub_nonneg.2 (hφ.1 (by linarith))
  constructor
  · rw [BurdensFunds.prefers_iff_delta G ho]
    refine ⟨fun h => ?_, fun h φ hφ => by rw [e]; exact mul_nonneg (hφ0 φ hφ) h⟩
    have := h id chooser_id
    rw [e] at this
    simp only [id] at this
    by_contra hc
    nlinarith [mul_pos hd (neg_pos.2 (not_le.1 hc))]
  · rw [BurdensFunds.superior_iff_delta G ho]
    refine ⟨fun ⟨_, φ, hφ, h⟩ => ?_, fun h => ⟨fun φ hφ => by rw [e]; exact mul_nonneg (hφ0 φ hφ) h.le, id, chooser_id, ?_⟩⟩
    · rw [e] at h
      by_contra hc
      linarith [mul_nonneg (hφ0 φ hφ) (neg_nonneg.2 (not_lt.1 hc))]
    · rw [e]; simp only [id]; exact mul_pos (by linarith) h

open Classical in

theorem fewest_wrong_iff {Z : C.Law → W.Being → C.State → Prop} (hl : l ∈ C.feasible)
    (hZ : ∀ k ∈ C.feasible, ∀ x ∈ G, ∀ s, C.welfare k s x = w - if Z k x s then d else 0)
    (ho : ∀ k ∈ C.feasible, ∀ s x, x ∉ G → C.welfare k s x = C.welfare l s x) (hd : 0 < d) :
    C.Justified l ↔ ∀ k ∈ C.feasible, ∑ x ∈ G, C.chance x * pr C (Z l x) ≤ ∑ x ∈ G, C.chance x * pr C (Z k x) := by
  have e : ∀ k, rarer C G (Z l) (Z k) = ∑ x ∈ G, C.chance x * pr C (Z l x) - ∑ x ∈ G, C.chance x * pr C (Z k x) := fun k => by
    unfold rarer
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  refine ⟨fun h k hk => ?_, fun h => ⟨hl, fun k hk hs => ?_⟩⟩
  · by_contra hc
    exact h.2 k hk ((alike_iff (hZ l hl) (hZ k hk) (ho k hk) hd).2.2 (by rw [e]; linarith))
  · have := (alike_iff (hZ l hl) (hZ k hk) (ho k hk) hd).2.1 hs
    rw [e] at this
    linarith [h k hk]

section Accused

variable {a vic : W.Being} {wA wV pen harm : ℝ} {cv cv' h h' K g : C.State → Prop}

open Classical in

theorem pair_superior (hne : a ≠ vic) (h1 : ∀ s, C.welfare l s a = wA - if cv s then pen else 0)
    (h2 : ∀ s, C.welfare l' s a = wA - if cv' s then pen else 0) (h3 : ∀ s, C.welfare l s vic = wV - if h s then harm else 0)
    (h4 : ∀ s, C.welfare l' s vic = wV - if h' s then harm else 0)
    (ho : ∀ s x, x ≠ a → x ≠ vic → C.welfare l' s x = C.welfare l s x) (hpen : 0 ≤ pen) (hh : 0 < harm)
    (hle : pr C cv' ≤ pr C cv) (hend : wA - pen ≤ wV - harm)
    (hc : C.chance vic * harm * (pr C h' - pr C h) < C.chance a * (min wA wV - (wA - pen)) * (pr C cv - pr C cv')) :
    C.Superior l' l := by
  refine groups_superior (G := {a}) (Q := {vic}) (l := l) (l' := l') (A := fun x s => if x = a then cv s else h s)
    (B := fun x s => if x = a then cv' s else h' s) (w := wA) (d := pen) (v := wV) (e := harm) (by simpa using hne) ?_ ?_ ?_ ?_
    (fun s x hx hx' => ho s x (by simpa using hx) (by simpa using hx')) hpen hh ?_ (fun _ => hend) ?_
  · intro x hx s; rw [Finset.mem_singleton.1 hx, h1 s]; simp
  · intro x hx s; rw [Finset.mem_singleton.1 hx, h2 s]; simp
  · intro x hx s; rw [Finset.mem_singleton.1 hx, h3 s]; simp [hne.symm]
  · intro x hx s; rw [Finset.mem_singleton.1 hx, h4 s]; simp [hne.symm]
  · unfold rarer
    rw [Finset.sum_singleton]
    exact mul_nonneg (C.chance_pos a).le (by simpa using hle)
  · unfold rarer
    rw [Finset.sum_singleton, Finset.sum_singleton]
    simp only [ite_true, ite_eq_right hne.symm]
    linarith

open Classical in

theorem groups_floor (hne : a ≠ vic) (h1 : ∀ s, C.welfare l s a = wA - if cv s then pen else 0)
    (h2 : ∀ s, C.welfare l' s a = wA - if cv' s then pen else 0) (h3 : ∀ s, C.welfare l s vic = wV - if h s then harm else 0)
    (h4 : ∀ s, C.welfare l' s vic = wV - if h' s then harm else 0)
    (ho : ∀ s x, x ≠ a → x ≠ vic → C.welfare l' s x = C.welfare l s x) (hpen : 0 ≤ pen) (hh : 0 < harm)
    (hle : pr C cv' ≤ pr C cv) (hend : wA - pen ≤ wV - harm) (hj : C.Justified l) (hf : l' ∈ C.feasible) :
    C.chance a * (min wA wV - (wA - pen)) * (pr C cv - pr C cv') ≤ C.chance vic * harm * (pr C h' - pr C h) := by
  by_contra hc
  push Not at hc
  exact not_justified_of_superior hf (pair_superior hne h1 h2 h3 h4 ho hpen hh hle hend hc) hj

open Classical in

theorem evidence_needed_capped (hne : a ≠ vic) (h1 : ∀ s, C.welfare l s a = wA - if cv s then pen else 0)
    (h2 : ∀ s, C.welfare l' s a = wA - if cv' s then pen else 0) (h3 : ∀ s, C.welfare l s vic = wV - if h s then harm else 0)
    (h4 : ∀ s, C.welfare l' s vic = wV - if h' s then harm else 0)
    (ho : ∀ s x, x ≠ a → x ≠ vic → C.welfare l' s x = C.welfare l s x) (hpen : 0 ≤ pen) (hh : 0 < harm)
    (hK : pr C cv - pr C cv' = pr C K) (hKg : pr C h' - pr C h = pr C fun s => K s ∧ g s) (hK0 : 0 < pr C K)
    (hend : wA - pen ≤ wV - harm)
    (hprior : C.chance vic * harm * pr C g < C.chance a * (min wA wV - (wA - pen)) * pr C fun _ => True)
    (hj : C.Justified l) (hf : l' ∈ C.feasible) :
    (pr C fun s => K s ∧ ¬ g s) * pr C g < (pr C fun s => K s ∧ g s) * pr C fun s => ¬ g s := by
  have key := groups_floor hne h1 h2 h3 h4 ho hpen hh (by linarith) hend hj hf
  rw [hK, hKg] at key
  have hv : 0 < C.chance vic * harm := mul_pos (C.chance_pos vic) hh
  refine favors_guilt (t := C.chance a * (min wA wV - (wA - pen)) / (C.chance vic * harm)) hK0 ?_ ?_
  · rw [div_mul_eq_mul_div, lt_div_iff₀ hv]; linarith
  · rw [div_mul_eq_mul_div, div_le_iff₀ hv]; linarith

open Classical in

theorem no_conviction_capped (hne : a ≠ vic) (h1 : ∀ s, C.welfare l s a = wA - if cv s then pen else 0)
    (h2 : ∀ s, C.welfare l' s a = wA - if cv' s then pen else 0) (h3 : ∀ s, C.welfare l s vic = wV - if h s then harm else 0)
    (h4 : ∀ s, C.welfare l' s vic = wV - if h' s then harm else 0)
    (ho : ∀ s x, x ≠ a → x ≠ vic → C.welfare l' s x = C.welfare l s x) (hpen : 0 ≤ pen) (hh : 0 < harm)
    (hK : pr C cv - pr C cv' = pr C K) (hKg : pr C h' - pr C h = pr C fun s => K s ∧ g s) (hK0 : 0 < pr C K)
    (hend : wA - pen ≤ wV - harm)
    (hprior : C.chance vic * harm * pr C g < C.chance a * (min wA wV - (wA - pen)) * pr C fun _ => True)
    (hsame : (pr C fun s => K s ∧ g s) * pr C (fun s => ¬ g s) ≤ (pr C fun s => K s ∧ ¬ g s) * pr C g)
    (hf : l' ∈ C.feasible) : ¬ C.Justified l := fun hj =>
  absurd (evidence_needed_capped hne h1 h2 h3 h4 ho hpen hh hK hKg hK0 hend hprior hj hf) (not_lt.2 hsame)

theorem prior_below_capped (hG : BadMinority C) (hact : W.actor a) {cap H : ℝ} (hcap : 0 < cap)
    (hw : H ≤ 2 * (C.chance a * cap)) : H * pr C (fun s => C.bad s a) < C.chance a * cap * pr C fun _ => True :=
  prior_below hG hact hcap hw

end Accused

open Classical in

theorem trial_floor_capped {E : Type} [DecidableEq E] (T : DueProcess.Trial C E) (hend : T.wA - T.pen ≤ T.wV - T.harm)
    {r : Finset E} (hj : C.Justified (T.law r)) {k : E} (hk : k ∈ r) :
    C.chance T.accused * (min T.wA T.wV - (T.wA - T.pen)) * (pr C fun s => T.ev s = k) ≤
      C.chance T.victim * T.harm * pr C fun s => T.ev s = k ∧ C.bad s T.accused := by
  have key := groups_floor (l := T.law r) (l' := T.law (r.erase k)) (cv := fun s => T.ev s ∈ r)
    (cv' := fun s => T.ev s ∈ r.erase k) (h := fun s => C.bad s T.accused ∧ T.ev s ∉ r)
    (h' := fun s => C.bad s T.accused ∧ T.ev s ∉ r.erase k) T.accused_ne_victim (fun s => by rw [T.welfare_accused]; congr)
    (fun s => by rw [T.welfare_accused]; congr) (fun s => by rw [T.welfare_victim]; congr)
    (fun s => by rw [T.welfare_victim]; congr) (fun s x hx hx' => by
      rw [T.welfare_other _ s x hx hx', T.welfare_other r s x hx hx']) T.pen_pos.le T.harm_pos ?_ hend hj (T.law_feasible _)
  · have e1 : (pr C fun s => T.ev s ∈ r) - (pr C fun s => T.ev s ∈ r.erase k) = pr C fun s => T.ev s = k := by
      unfold pr
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases q : T.ev s = k
      · simp [q, hk]
      · by_cases q' : T.ev s ∈ r <;> simp [q, q']
    have e2 : (pr C fun s => C.bad s T.accused ∧ T.ev s ∉ r.erase k) - (pr C fun s => C.bad s T.accused ∧ T.ev s ∉ r) =
        pr C fun s => T.ev s = k ∧ C.bad s T.accused := by
      unfold pr
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases q : T.ev s = k
      · by_cases b : C.bad s T.accused <;> simp [q, hk, b]
      · by_cases q' : T.ev s ∈ r <;> by_cases b : C.bad s T.accused <;> simp [q, q', b]
    rw [e1, e2] at key
    exact key
  · unfold pr
    refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (C.prob_pos s).le
    by_cases q' : T.ev s ∈ r.erase k
    · simp [q', Finset.mem_of_mem_erase q']
    · simp only [q', ite_false]; split_ifs <;> norm_num

open Classical in

theorem deter_superior_capped {R : Type} (D : Criminal.DeterCase C R) (hend : D.wV - D.harm ≤ D.wA - D.pen) {r : R}
    (hp : C.chance D.offender * D.pen * pr C (D.convicted r) <
      C.chance D.victim * (min D.wV D.wA - (D.wV - D.harm)) * (pr C (D.commits D.never) - pr C (D.commits r))) :
    C.Superior (D.law r) (D.law D.never) := by
  have hne := D.offender_ne_victim
  have hcap : 0 ≤ C.chance D.victim * (min D.wV D.wA - (D.wV - D.harm)) :=
    mul_nonneg (C.chance_pos _).le (sub_nonneg.2 (le_min (by linarith [D.harm_pos]) (by linarith [D.pen_pos])))
  have hfall : 0 ≤ pr C (D.commits D.never) - pr C (D.commits r) := by
    by_contra hc
    have := mul_nonneg (mul_nonneg (C.chance_pos D.offender).le D.pen_pos.le) (pr_nonneg (C := C) (D.convicted r))
    nlinarith
  have h0 : pr C (D.convicted D.never) = 0 := by
    unfold pr
    exact Finset.sum_eq_zero fun s _ => by simp [D.never_convicts s]
  refine groups_superior (G := {D.victim}) (Q := {D.offender}) (l := D.law D.never) (l' := D.law r)
    (A := fun x s => if x = D.victim then D.commits D.never s else D.convicted D.never s)
    (B := fun x s => if x = D.victim then D.commits r s else D.convicted r s) (w := D.wV) (d := D.harm) (v := D.wA)
    (e := D.pen) (by simpa using hne.symm) ?_ ?_ ?_ ?_ (fun s x hx hx' =>
      D.welfare_other r s x (by simpa using hx') (by simpa using hx)) D.harm_pos.le D.pen_pos ?_ (fun _ => hend) ?_
  · intro x hx s; rw [Finset.mem_singleton.1 hx, D.welfare_victim]; simp
  · intro x hx s; rw [Finset.mem_singleton.1 hx, D.welfare_victim]; simp
  · intro x hx s; rw [Finset.mem_singleton.1 hx, D.welfare_offender]; simp [hne]
  · intro x hx s; rw [Finset.mem_singleton.1 hx, D.welfare_offender]; simp [hne]
  · unfold rarer
    rw [Finset.sum_singleton]
    exact mul_nonneg (C.chance_pos _).le (by simpa using hfall)
  · unfold rarer
    rw [Finset.sum_singleton, Finset.sum_singleton]
    simp only [ite_true, ite_eq_right hne, h0]
    linarith

open Classical in

theorem verdicts_superior_capped (V : DueProcess.Verdicts C l l') (hend : V.wA - V.pen ≤ V.wV - V.harm)
    (hc : pr C V.conv' ≤ pr C V.conv)
    (hlt : C.chance V.victim * V.harm * (pr C (fun s => V.off' s ∧ ¬ V.conv' s) - pr C fun s => V.off s ∧ ¬ V.conv s) <
      C.chance V.accused * (min V.wA V.wV - (V.wA - V.pen)) * (pr C V.conv - pr C V.conv')) : C.Superior l' l := by
  have hne := V.ne
  refine groups_superior (G := {V.accused}) (Q := {V.victim}) (l := l) (l' := l')
    (A := fun x s => if x = V.accused then V.conv s else V.off s ∧ ¬ V.conv s)
    (B := fun x s => if x = V.accused then V.conv' s else V.off' s ∧ ¬ V.conv' s) (w := V.wA) (d := V.pen) (v := V.wV)
    (e := V.harm) (by simpa using hne) ?_ ?_ ?_ ?_ (fun s x hx hx' =>
      V.other s x (by simpa using hx) (by simpa using hx')) V.pen_pos.le V.harm_pos ?_ (fun _ => hend) ?_
  · intro x hx s; rw [Finset.mem_singleton.1 hx, V.acc]; simp
  · intro x hx s; rw [Finset.mem_singleton.1 hx, V.acc']; simp
  · intro x hx s; rw [Finset.mem_singleton.1 hx, V.vic]; simp [hne.symm]
  · intro x hx s; rw [Finset.mem_singleton.1 hx, V.vic']; simp [hne.symm]
  · unfold rarer
    rw [Finset.sum_singleton]
    exact mul_nonneg (C.chance_pos _).le (by simpa using hc)
  · unfold rarer
    rw [Finset.sum_singleton, Finset.sum_singleton]
    simp only [ite_true, ite_eq_right hne.symm]
    linarith

noncomputable def trialT (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ :=
  if b = 2 then 12 - (if s.val = 0 ∨ (l = false ∧ s.val = 1) then 8 else 0)
  else if b = 3 then 10 - (if l = true ∧ s.val = 1 then 5 else 0) else 9

example : (SmallTable.mk trialT).Superior true false := by
  classical
  have hp : ∀ A : Fin 3 → Prop, pr (SmallTable.mk trialT) A =
      (if A 0 then 1 else 0) + (if A 1 then 1 else 0) + if A 2 then 1 else 0 := fun A => by
    show ∑ s : Fin 3, (1 : ℝ) * _ = _
    simp only [one_mul, Fin.sum_univ_three]
  have e1 : rarer (SmallTable.mk trialT) ({(2 : Fin 5)} : Finset (Fin 5)) (fun _ (s : Fin 3) => s.val = 0 ∨ s.val = 1)
      (fun _ (s : Fin 3) => s.val = 0) = 1 := by
    unfold rarer
    rw [Finset.sum_singleton, hp, hp]
    show (1 : ℝ) * _ = 1
    norm_num
  have e2 : rarer (SmallTable.mk trialT) ({(3 : Fin 5)} : Finset (Fin 5)) (fun _ (s : Fin 3) => s.val = 1)
      (fun _ (_ : Fin 3) => False) = 1 := by
    unfold rarer
    rw [Finset.sum_singleton, hp, hp]
    show (1 : ℝ) * _ = 1
    norm_num
  refine groups_superior (C := SmallTable.mk trialT) (G := ({(2 : Fin 5)} : Finset (Fin 5)))
    (Q := ({(3 : Fin 5)} : Finset (Fin 5))) (w := 12) (d := 8) (v := 10) (e := 5)
    (A := fun x (s : Fin 3) => if x = (2 : Fin 5) then s.val = 0 ∨ s.val = 1 else False)
    (B := fun x (s : Fin 3) => if x = (2 : Fin 5) then s.val = 0 else s.val = 1) (by decide) ?_ ?_ ?_ ?_
    (fun s x h1 h2 => ?_) (by norm_num) (by norm_num) ?_ (fun _ => by norm_num) ?_
  · intro x hx s; rw [Finset.mem_singleton.1 hx]; show trialT false s 2 = _
    fin_cases s <;> norm_num [trialT]
  · intro x hx s; rw [Finset.mem_singleton.1 hx]; show trialT true s 2 = _
    fin_cases s <;> norm_num [trialT]
  · intro x hx s; rw [Finset.mem_singleton.1 hx]; show trialT false s 3 = _
    have q : ¬ ((3 : Fin 5) = (2 : Fin 5)) := by decide
    fin_cases s <;> norm_num [trialT] <;> (split_ifs with q' <;> first | exact absurd q' q | norm_num)
  · intro x hx s; rw [Finset.mem_singleton.1 hx]; show trialT true s 3 = _
    have q : ¬ ((3 : Fin 5) = (2 : Fin 5)) := by decide
    fin_cases s <;> norm_num [trialT] <;> (split_ifs with q' <;> first | exact absurd q' q | norm_num)
  · rw [Finset.mem_singleton] at h1 h2
    show trialT true s x = trialT false s x
    simp [trialT, h1, h2]
  · have : rarer (SmallTable.mk trialT) ({(2 : Fin 5)} : Finset (Fin 5))
        (fun x (s : Fin 3) => if x = (2 : Fin 5) then s.val = 0 ∨ s.val = 1 else False)
        (fun x (s : Fin 3) => if x = (2 : Fin 5) then s.val = 0 else s.val = 1) = 1 := by
      rw [← e1]; unfold rarer; simp
    rw [this]; norm_num
  · have h3 : rarer (SmallTable.mk trialT) ({(2 : Fin 5)} : Finset (Fin 5))
        (fun x (s : Fin 3) => if x = (2 : Fin 5) then s.val = 0 ∨ s.val = 1 else False)
        (fun x (s : Fin 3) => if x = (2 : Fin 5) then s.val = 0 else s.val = 1) = 1 := by
      rw [← e1]; unfold rarer; simp
    have h4 : rarer (SmallTable.mk trialT) ({(3 : Fin 5)} : Finset (Fin 5))
        (fun x (s : Fin 3) => if x = (2 : Fin 5) then s.val = 0 else s.val = 1)
        (fun x (s : Fin 3) => if x = (2 : Fin 5) then s.val = 0 ∨ s.val = 1 else False) = 1 := by
      rw [← e2]; unfold rarer; simp
    rw [h3, h4]; norm_num

noncomputable def always (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ :=
  if b = 2 then 12 - (if l then 0 else 8) else if b = 3 then 10 - (if l = true ∧ s.val = 0 then 5 else 0) else 9

example : ¬ (SmallTable.mk always).Justified false := by
  classical
  have hp : ∀ A : Fin 3 → Prop, pr (SmallTable.mk always) A =
      (if A 0 then 1 else 0) + (if A 1 then 1 else 0) + if A 2 then 1 else 0 := fun A => by
    show ∑ s : Fin 3, (1 : ℝ) * _ = _
    simp only [one_mul, Fin.sum_univ_three]
  refine no_conviction_capped (C := SmallTable.mk always) (a := (2 : Fin 5)) (vic := (3 : Fin 5)) (l' := true) (wA := 12) (wV := 10)
    (pen := 8) (harm := 5) (cv := fun _ => True) (cv' := fun _ => False) (h := fun _ => False) (h' := fun s : Fin 3 => s.val = 0)
    (K := fun _ => True) (g := fun s : Fin 3 => s.val = 0) (by decide) (fun s => ?_) (fun s => ?_) (fun s => ?_) (fun s => ?_)
    (fun s x h1 h2 => ?_) (by norm_num) (by norm_num) ?_ ?_ ?_ (by norm_num) ?_ ?_ trivial
  · show always false s 2 = _
    norm_num [always]
  · show always true s 2 = _
    norm_num [always]
  · show always false s 3 = _
    have q : ¬ ((3 : Fin 5) = (2 : Fin 5)) := by decide
    simp [always, q]
  · show always true s 3 = _
    have q : ¬ ((3 : Fin 5) = (2 : Fin 5)) := by decide
    simp [always, q]
  · show always true s x = always false s x
    simp [always, h1, h2]
  · rw [hp, hp]; norm_num
  · rw [hp, hp, hp]; norm_num
  · rw [hp]; norm_num
  · rw [hp, hp]
    show (1 : ℝ) * 5 * _ < 1 * _ * _
    norm_num
  · rw [hp, hp, hp, hp]; norm_num

end Lex.BareGroups
