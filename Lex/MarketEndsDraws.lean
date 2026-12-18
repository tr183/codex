import Lex.CascadeSplitsIV
import Lex.TieBreaks
import Lex.Sustainable

set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

namespace Lex.MarketEndsDraws

open MinCascade Set

section Ends

variable {α : Type*}

theorem ends_kept {Ps : List (α → Prop)} {Fr Q : α → Prop} (hFr : Fr ∈ Ps) (hQ : Q ∈ Ps) {F R : α} {D : Set α}
    (hF : Fr F) (hR : Q R) (hRF : ¬ Fr R) (hFQ : ¬ Q F)
    (hD : ∀ d ∈ D, ¬ Fr d ∧ ¬ Q d ∧ ∀ P ∈ Ps, P d → P R) :
    undom Ps (insert F (insert R D)) = {F, R} := by
  ext x
  constructor
  · rintro ⟨hx, hnd⟩
    rcases hx with rfl | rfl | hx
    · exact Or.inl rfl
    · exact Or.inr rfl
    · obtain ⟨-, h2, h3⟩ := hD x hx
      exact absurd ⟨h3, Q, hQ, hR, h2⟩ (hnd R (Or.inr (Or.inl rfl)))
  · rintro (rfl | rfl)
    · refine ⟨Or.inl rfl, fun y hy hd => ?_⟩
      have hy' : Fr y := hd.1 Fr hFr hF
      rcases hy with rfl | rfl | hy
      · obtain ⟨-, P, -, h1, h2⟩ := hd
        exact h2 h1
      · exact hRF hy'
      · exact (hD y hy).1 hy'
    · refine ⟨Or.inr (Or.inl rfl), fun y hy hd => ?_⟩
      have hy' : Q y := hd.1 Q hQ hR
      rcases hy with rfl | rfl | hy
      · exact hFQ hy'
      · obtain ⟨-, P, -, h1, h2⟩ := hd
        exact h2 h1
      · exact (hD y hy).2.1 hy'

theorem draw_not_kept {Ps : List (α → Prop)} {Fr Q : α → Prop} (hFr : Fr ∈ Ps) (hQ : Q ∈ Ps) {F R : α}
    {D : Set α} (hF : Fr F) (hR : Q R) (hRF : ¬ Fr R) (hFQ : ¬ Q F)
    (hD : ∀ d ∈ D, ¬ Fr d ∧ ¬ Q d ∧ ∀ P ∈ Ps, P d → P R) {d : α} (hd : d ∈ D) :
    d ∉ undom Ps (insert F (insert R D)) := by
  rw [ends_kept hFr hQ hF hR hRF hFQ hD]
  rintro (rfl | rfl)
  · exact (hD _ hd).1 hF
  · exact (hD _ hd).2.1 hR

end Ends

section Curb

open Contract

variable {W : World} {C : Contract W}

theorem curb_alone_of_not_weighed (I : Institutions C) (t : ℝ) {lK lF : C.Law}
    (hK : VeiledProtects C lK) (hnF : ¬ VeiledProtects C lF)
    (hW : ¬ WeighedFreedomStrict C I.competent I.lift lF)
    (hC : CheckedWorth C I.holder I.toControl lF → CheckedWorth C I.holder I.toControl lK)
    (hRt : TieBreaks.Rights C lF → TieBreaks.Rights C lK) (hFl : Floor C t lF → Floor C t lK) :
    undom (TieBreaks.tests C I t) {lK, lF} = {lK} := by
  refine TieBreaks.undom_pair_left ⟨fun P hP hPF => ?_, VeiledProtects C, by simp [TieBreaks.tests], hK, hnF⟩
  simp only [TieBreaks.tests, List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl | rfl
  · exact absurd hPF hnF
  · exact absurd hPF hW
  · exact hC hPF
  · exact hRt hPF
  · exact hFl hPF

theorem curb_alone_floor (I : Institutions C) (t : ℝ) {lK lF : C.Law}
    (hK : Floor C t lK) (hnF : ¬ Floor C t lF)
    (hW : ¬ WeighedFreedomStrict C I.competent I.lift lF)
    (hS : VeiledProtects C lF → VeiledProtects C lK)
    (hC : CheckedWorth C I.holder I.toControl lF → CheckedWorth C I.holder I.toControl lK)
    (hRt : TieBreaks.Rights C lF → TieBreaks.Rights C lK) :
    undom (TieBreaks.tests C I t) {lK, lF} = {lK} := by
  refine TieBreaks.undom_pair_left ⟨fun P hP hPF => ?_, Floor C t, by simp [TieBreaks.tests], hK, hnF⟩
  simp only [TieBreaks.tests, List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl | rfl
  · exact hS hPF
  · exact absurd hPF hW
  · exact hC hPF
  · exact hRt hPF
  · exact absurd hPF hnF

end Curb

section Pensions

open Contract CascadePlain CascadeSplitsIV Worlds.Gens

inductive LT
  | keep
  | compensated
  | part (q : ℝ)
  | coin (S : Finset (Fin 3))

noncomputable def wT : LT → Fin 3 → ℕ × Fin 3 → ℝ
  | .keep, _, _ => 10
  | .compensated, _, _ => 10
  | .part q, _, b => if b.1 = 0 then 10 - q else 10 + q / 2
  | .coin S, s, b => if s ∈ S then (if b.1 = 0 then 9 else 21 / 2) else 10

def okT : LT → Prop
  | .part q => 0 < q ∧ q ≤ 1
  | .coin S => S.Nonempty
  | _ => True

def feasT : Set LT := {l | okT l}

noncomputable abbrev cT : Contract worldG := mkG LT feasT wT

theorem cT_plain : Plain cT := ⟨fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ => rfl, fun _ _ => rfl⟩

theorem wT_ge {l : LT} (hl : l ∈ feasT) (s : Fin 3) (b : ℕ × Fin 3) : 9 ≤ wT l s b := by
  cases l with
  | keep => norm_num [wT]
  | compensated => norm_num [wT]
  | part q =>
    obtain ⟨h0, h1⟩ : 0 < q ∧ q ≤ 1 := (show okT (.part q) from hl)
    simp only [wT]; split_ifs <;> linarith
  | coin S => simp only [wT]; split_ifs <;> norm_num

theorem wT_first_le (l : LT) (hl : l ∈ feasT) : wT l 0 (0, 0) ≤ 10 := by
  cases l with
  | keep => norm_num [wT]
  | compensated => norm_num [wT]
  | part q =>
    obtain ⟨h0, -⟩ : 0 < q ∧ q ≤ 1 := (show okT (.part q) from hl)
    simp only [wT, ite_true]; linarith
  | coin S => simp only [wT]; split_ifs <;> norm_num

theorem cT_vp {l : LT} (hl : cT.Justified l) : VeiledProtects cT l :=
  veiledProtects_of_suffering_zero fun s b => by
    show max (-(wT l s b)) 0 = 0
    exact max_eq_right (by linarith [wT_ge hl.1 s b])

theorem wT_below {l : LT} (hl : l ∈ feasT) (hk : l ≠ .keep) (hc : l ≠ .compensated) :
    ∃ s b, wT l s b < 10 := by
  cases l with
  | keep => exact absurd rfl hk
  | compensated => exact absurd rfl hc
  | part q =>
    obtain ⟨h0, -⟩ : 0 < q ∧ q ≤ 1 := (show okT (.part q) from hl)
    exact ⟨0, (0, 0), by simp only [wT, ite_true]; linarith⟩
  | coin S =>
    obtain ⟨s, hs⟩ : S.Nonempty := (show okT (.coin S) from hl)
    exact ⟨s, (0, 0), by simp only [wT, hs, ite_true]; norm_num⟩

theorem keep_justified : cT.Justified .keep := by
  refine ⟨(show okT .keep from trivial), fun l' hl' => ?_⟩
  by_cases hk : l' = .keep
  · subst hk; exact Contract.superior_irrefl _
  by_cases hc : l' = .compensated
  · subst hc; exact Contract.not_superior_of_le fun _ _ => le_rfl
  obtain ⟨s, b, h⟩ := wT_below hl' hk hc
  exact Contract.not_superior_of_floor (t := 10) (fun _ _ => le_rfl) ⟨s, b, h⟩

theorem compensated_justified : cT.Justified .compensated :=
  Contract.justified_congr keep_justified (show okT .compensated from trivial) fun _ _ => rfl

theorem floor_ten {l : LT} (hl : l ∈ feasT) : Floor cT 10 l ↔ l = .keep ∨ l = .compensated := by
  constructor
  · intro h
    by_contra hn
    push Not at hn
    obtain ⟨s, b, hb⟩ := wT_below hl hn.1 hn.2
    exact absurd (h s b) (not_le.2 hb)
  · rintro (rfl | rfl) <;> exact fun _ _ => le_rfl

theorem p4_parts_sustainable : Sustainable.SustainableLevel cT 10 :=
  ⟨⟨.keep, (show okT .keep from trivial), fun _ _ => le_rfl⟩, fun l hl _t h => le_trans (h 0 (0, 0)) (wT_first_le l hl)⟩

theorem p4_parts_cascade (I : Institutions cT) :
    cT.Cascade I 10 = {LT.keep, LT.compensated} ∧ ∀ t, t ≤ 9 → cT.Cascade I t = {l | cT.Justified l} := by
  have e := fun t => cascade_eq_floor_of_plain cT_plain I t fun l hl => cT_vp hl
  refine ⟨?_, fun t ht => ?_⟩
  · rw [e]
    ext l
    constructor
    · rintro ⟨hj, h | h⟩
      · exact (floor_ten hj.1).1 h
      · exact absurd (fun _ _ => le_rfl) (h _ keep_justified)
    · rintro (rfl | rfl)
      · exact ⟨keep_justified, Or.inl fun _ _ => le_rfl⟩
      · exact ⟨compensated_justified, Or.inl fun _ _ => le_rfl⟩
  · rw [e]
    exact filterOr_eq_self fun a ha b hb =>
      iff_of_true (fun s c => le_trans ht (wT_ge ha.1 s c)) (fun s c => le_trans ht (wT_ge hb.1 s c))

end Pensions

section OneEnd

variable {α : Type*}

theorem one_end_kept {Ps : List (α → Prop)} {Fr : α → Prop} (hFr : Fr ∈ Ps) {F : α} {D : Set α} (hF : Fr F)
    (hD : ∀ d ∈ D, ¬ Fr d ∧ ∀ P ∈ Ps, P d → P F) : undom Ps (insert F D) = {F} := by
  ext x
  constructor
  · rintro ⟨hx, hnd⟩
    rcases hx with rfl | hx
    · rfl
    · obtain ⟨h1, h2⟩ := hD x hx
      exact absurd ⟨h2, Fr, hFr, hF, h1⟩ (hnd F (Or.inl rfl))
  · rintro rfl
    refine ⟨Or.inl rfl, fun y hy hd => ?_⟩
    rcases hy with rfl | hy
    · obtain ⟨-, P, -, h1, h2⟩ := hd
      exact h2 h1
    · exact (hD y hy).1 (hd.1 Fr hFr hF)

end OneEnd

section Confine

noncomputable def guar (mF mC t : ℝ) : ℝ := if t = 0 then mF else min mF mC

def frC (k T0 t : ℝ) : Prop := t = 0 ∨ T0 < T0 - k * t

def flC (mF mC g t : ℝ) : Prop := g ≤ guar mF mC t

theorem fine_alone (mF mC k T0 g ts : ℝ) (hk : 0 < k) (suf : ℝ → Prop) (hsuf : ∀ t, suf t ↔ suf 0) :
    undom [suf, frC k T0, flC mF mC g] (insert 0 (Ioc 0 ts)) = {0} := by
  refine one_end_kept (Fr := frC k T0) (by simp) (Or.inl rfl) fun d hd => ⟨?_, ?_⟩
  · obtain ⟨hd0, -⟩ := hd
    rintro (h | h)
    · exact absurd h hd0.ne'
    · nlinarith
  · intro P hP hPd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl
    · exact (hsuf d).1 hPd
    · obtain ⟨hd0, -⟩ := hd
      rcases hPd with h | h
      · exact absurd h hd0.ne'
      · exfalso; nlinarith
    · obtain ⟨hd0, -⟩ := hd
      have e1 : guar mF mC d = min mF mC := by simp [guar, hd0.ne']
      have e0 : guar mF mC 0 = mF := by simp [guar]
      have h : g ≤ guar mF mC d := hPd
      show g ≤ guar mF mC 0
      rw [e1] at h
      rw [e0]
      exact le_trans h (min_le_left _ _)

theorem confine_od (suf : ℝ → Prop) (hsuf : ∀ t, suf t ↔ suf 0) :
    guar 6 7 0 = 6 ∧ (∀ t, t ≠ 0 → guar 6 7 t = 6) ∧
      undom [suf, frC 2 36, flC 6 7 7] (insert 0 (Ioc 0 (4 / 7))) = {0} := by
  refine ⟨by simp [guar], fun t ht => by simp [guar, ht]; norm_num, fine_alone 6 7 2 36 7 (4 / 7) (by norm_num) suf hsuf⟩

end Confine

end Lex.MarketEndsDraws
