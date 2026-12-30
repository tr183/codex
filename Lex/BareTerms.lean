import Lex.BareGoods
import Lex.BareTransfers

open Finset Filter

namespace Lex.BareTerms

open Contract BareTransfers BareAnyTwo

variable {W : World} {C : Contract W} {G S : Finset W.Being} {l l' : C.Law}

theorem total_max_cost [Nonempty C.State] {lam L x y : ℝ} (hlam : 0 ≤ lam) (hP : Payback C G lam l l') (hj : C.Justified l)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) {base : C.State → ℝ} (h1 : ∀ s, total C G l s ≤ base s + x)
    (h2 : ∀ s, base s + y ≤ total C G l' s) (hL : ∀ s, lossOf C G l l' s ≤ L) : y - x ≤ max (lam - 1) 0 * L := by
  by_contra hlt
  push Not at hlt
  have key : ∀ s, lam * lossOf C G l l' s < gainOf C G l l' s := fun s => by
    have h3 := gainOf_sub_lossOf (C := C) (G := G) (l := l) (l' := l') s
    have h4 := lossOf_nonneg (C := C) (G := G) (l := l) (l' := l') s
    have h5 := mul_le_mul_of_nonneg_right (le_max_left (lam - 1) 0) h4
    have h6 := mul_le_mul_of_nonneg_left (hL s) (le_max_right (lam - 1) 0)
    linarith [h1 s, h2 s]
  exact not_justified_of_payback hP hlam hout (fun s => (key s).le) ⟨Classical.arbitrary _, key _⟩ hj

theorem total_max [Nonempty C.State] {x y : ℝ} (hP : Payback C G 1 l l') (hj : C.Justified l)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) {base : C.State → ℝ} (h1 : ∀ s, total C G l s ≤ base s + x)
    (h2 : ∀ s, base s + y ≤ total C G l' s) : y ≤ x := by
  by_contra hlt
  push Not at hlt
  have key : ∀ s, 1 * lossOf C G l l' s < gainOf C G l l' s := fun s => by
    have h3 := gainOf_sub_lossOf (C := C) (G := G) (l := l) (l' := l') s
    linarith [h1 s, h2 s]
  exact not_justified_of_payback hP zero_le_one hout (fun s => (key s).le) ⟨Classical.arbitrary _, key _⟩ hj

theorem total_max_apg [Nonempty C.State] (cap : W.Being → Prop) {x y : ℝ} (hP : Payback C G 1 l l')
    (hj : C.JustifiedAPG cap l) (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) {base : C.State → ℝ}
    (h1 : ∀ s, total C G l s ≤ base s + x) (h2 : ∀ s, base s + y ≤ total C G l' s) : y ≤ x := by
  by_contra hlt
  push Not at hlt
  have key : ∀ s, 1 * lossOf C G l l' s < gainOf C G l l' s := fun s => by
    have h3 := gainOf_sub_lossOf (C := C) (G := G) (l := l) (l' := l') s
    linarith [h1 s, h2 s]
  exact not_justified_of_madeWhole_apg cap
    (hP.madeWhole zero_le_one hout (fun s => (key s).le) ⟨Classical.arbitrary _, key _⟩) hj

theorem least_term [Nonempty C.State] {wk : IP.Work} (hu : wk.UniqueOpt) {x : ℝ} (hx : 0 ≤ x) (hP : Payback C G 1 l l')
    (hj : C.Justified l) (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) {base : C.State → ℝ}
    (h1 : ∀ s, total C G l s ≤ base s + wk.surplus x) (h2 : ∀ s, base s + wk.surplus wk.least ≤ total C G l' s) :
    x = wk.least :=
  by_contra fun hne => absurd (total_max hP hj hout h1 h2)
    (not_le.2 (IP.Work.surplus_lt_least hu.prof_pos hu.dwl_pos hu.value hx hne))

theorem payback_of_no_loser {lam : ℝ} (hf : l' ∈ C.feasible) (h : ∀ s, ∀ b ∈ G, C.welfare l s b ≤ C.welfare l' s b) :
    Payback C G lam l l' := by
  refine ⟨l', hf, fun s b => ?_⟩
  split_ifs with hb
  · have h0 : lossOf C G l l' s = 0 := Finset.sum_eq_zero fun c hc => max_eq_right (sub_nonpos.2 (h s c hc))
    unfold paybackScheme
    rw [h0, max_eq_right (sub_nonpos.2 (h s b hb))]
    ring
  · ring

theorem util_lt_of_net (ho : ∀ s b, b ∉ S → C.welfare l' s b = C.welfare l s b)
    (h : 0 < net C S (C.welfare l') (C.welfare l)) : ∀ᶠ T in atTop, C.value T id l < C.value T id l' :=
  (value_id_sub ho).mono fun T hT => by linarith

theorem justified_of_totals (hl : l ∈ C.feasible) (h : ∀ k ∈ C.feasible, k ≠ l → ∃ S : Finset W.Being,
    (∀ s b, b ∉ S → C.welfare k s b = C.welfare l s b) ∧ net C S (C.welfare k) (C.welfare l) < 0) : C.Justified l :=
  Checks.justified_of_util_best hl fun k hk hne => by
    obtain ⟨S, ho, hn⟩ := h k hk hne
    exact (value_id_sub ho).mono fun T hT => by linarith

def worth (w : IP.Work) (x : ℝ) : ℝ := w.val + w.own - w.cost - w.dwl * x

theorem worth_lt_iff {w w' : IP.Work} (hsame : w'.val + w'.own - w'.cost = w.val + w.own - w.cost) (x x' : ℝ) :
    worth w x < worth w' x' ↔ w'.dwl * x' < w.dwl * x := by
  unfold worth
  rw [hsame]
  constructor <;> intro h <;> linarith

theorem freed_more (w : IP.Work) {g x : ℝ} (hg : 0 < g) (hx : 0 < x) : worth w x < worth (w.withException 0 g) x :=
  (worth_lt_iff (by simp [IP.Work.withException]) x x).2 (by simp only [IP.Work.withException]; nlinarith [mul_pos hg hx])

theorem no_term (w : IP.Work) (hd : w.dwl = 0) (x x' : ℝ) : worth w x = worth w x' := by simp [worth, hd]

theorem shorter_more (w : IP.Work) (hd : 0 < w.dwl) {x x' : ℝ} (h : x' < x) : worth w x < worth w x' :=
  (worth_lt_iff rfl x x').2 (mul_lt_mul_of_pos_left h hd)

theorem users_freed (w : IP.Work) (g x : ℝ) :
    (w.withException 0 g).val - ((w.withException 0 g).prof + (w.withException 0 g).dwl) * x =
      w.val - (w.prof + w.dwl) * x + g * x := by
  simp only [IP.Work.withException]
  ring

theorem surplus_eq_worth {w : IP.Work} {x : ℝ} (h : w.Made x) : w.surplus x = worth w x := IP.Work.surplus_of_made h

open Classical in

theorem runs_down {o : W.Being} (ho : W.actor o) (take : C.Action → ℝ) {R : ℝ} {a₀ : C.Action}
    (hrange : ∀ a, take a ≤ R)
    (hpay : ∀ s, C.selfish s o → ∀ a, take a < R → C.payoffIf l s o a < C.payoffIf l s o a₀) :
    (∀ s, C.selfish s o → take (C.act l s o) = R) ∧
      Contract.mass C < 2 * ∑ s ∈ C.states.filter (C.selfish · o), C.prob s := by
  refine ⟨fun s hs => ?_, C.mostly_selfish o ho⟩
  by_contra hne
  have h1 := hpay s hs _ (lt_of_le_of_ne (hrange _) hne)
  have h2 := C.self_interest l s o ho hs a₀
  linarith

theorem runs_down_of_old {lp lt : C.Law} {owner later : W.Being} {u p : ℝ → ℝ} {R : ℝ} {lvl : C.Action → ℝ}
    (hP : Property.PresentOwnership C lp lt owner later u p R lvl) : ∀ s, C.selfish s owner → lvl (C.act lp s owner) = R := by
  obtain ⟨a₀, ha₀⟩ := hP.onto
  exact (runs_down (l := lp) hP.owner_actor lvl (a₀ := a₀) (fun a => (hP.range a).2) fun s _ a ha => by
    rw [hP.payoff, hP.payoff, ha₀]
    exact hP.self_only (hP.range a) ⟨(hP.range a).1.trans (hP.range a).2, le_rfl⟩ ha).1

theorem taking_harms {lk lu : C.Law} {s : C.State} {t : W.Being} {v n : ℝ} (hv : 0 < v) (hn : 1 < n)
    (h : C.welfare lk s t = C.welfare lu s t + v - v / n) : C.welfare lu s t < C.welfare lk s t := by
  have : v / n < v := div_lt_self hv hn
  linarith

theorem taking_of_old {G : Finset W.Being} {lk lu : C.Law} {official : W.Being} {target : C.State → W.Being} {V : C.State → ℝ}
    {v : ℝ} {w : W.Being → ℝ} (hT : Property.Takings C G lk lu official target V v w) {s : C.State} (hs : C.bad s official) :
    C.welfare lk s (target s) = C.welfare lu s (target s) + v - v / G.card := by
  classical
  rw [hT.uncompensated s _ (hT.target_mem s), hT.compensated s _ (hT.target_mem s), ite_eq_left (Or.inl hs),
    ite_eq_left ⟨Or.inl hs, rfl⟩, ite_eq_left (Or.inl hs)]
  ring

namespace Models

open Freedom.Small BareGoods.Models

theorem share_payback : Payback shareM ({0, 1} : Finset (Fin 3)) 1 true false := by
  refine ⟨true, Set.mem_univ _, fun s b => ?_⟩
  have hg : gainOf shareM ({0, 1} : Finset (Fin 3)) true false s = 4 := by
    show ∑ b ∈ ({0, 1} : Finset (Fin 3)), max (shareW false s b - shareW true s b) 0 = 4
    rw [Finset.sum_pair (by decide)]; norm_num [shareW]
  have hl : lossOf shareM ({0, 1} : Finset (Fin 3)) true false s = 4 := by
    show ∑ b ∈ ({0, 1} : Finset (Fin 3)), max (shareW true s b - shareW false s b) 0 = 4
    rw [Finset.sum_pair (by decide)]; norm_num [shareW]
  have hw : ∀ (m : Bool) (c : Fin 3), shareM.welfare m s c = shareW m s c := fun _ _ => rfl
  unfold paybackScheme
  rw [hg, hl, hw, hw]
  by_cases hb : b ∈ ({0, 1} : Finset (Fin 3))
  · rw [ite_eq_left hb]
    have h2 : b = 0 ∨ b = 1 := by simpa using hb
    rcases h2 with rfl | rfl <;> norm_num [shareW]
  · rw [ite_eq_right hb]
    have h2 : b = 2 := by
      fin_cases b
      · exact absurd (by decide) hb
      · exact absurd (by decide) hb
      · rfl
    rw [h2]; norm_num [shareW]

theorem share_justified : shareM.Justified true :=
  ⟨Set.mem_univ _, fun l _ h => by
    rcases Bool.eq_false_or_eq_true l with hl | hl
    · rw [hl] at h; exact superior_irrefl (C := shareM) true h
    · rw [hl] at h; exact absurd h (fun h' => superior_irrefl (C := shareM) true (superior_trans share_superior h'))⟩

example : (10 : ℝ) ≤ 10 :=
  total_max (C := shareM) (G := {0, 1}) (l := true) (l' := false) (base := fun _ => 0) share_payback share_justified
    (fun s b hb => by
      show shareW true s b ≤ shareW false s b
      fin_cases b
      · exact absurd (show (0 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) by decide) hb
      · exact absurd (show (1 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) by decide) hb
      · norm_num [shareW])
    (fun s => by
      show ∑ b ∈ ({0, 1} : Finset (Fin 3)), shareW true s b ≤ 0 + 10
      rw [Finset.sum_pair (by decide)]; norm_num [shareW])
    (fun s => by
      show 0 + 10 ≤ ∑ b ∈ ({0, 1} : Finset (Fin 3)), shareW false s b
      rw [Finset.sum_pair (by decide)]; norm_num [shareW])

example : (mk Bool Set.univ growW (freeR 0)).Justified false :=
  justified_of_totals (Set.mem_univ _) fun k _ hk => by
    cases k
    · exact absurd rfl hk
    · refine ⟨{0, 1}, fun s b hb => ?_, ?_⟩
      · show growW true s b = growW false s b
        fin_cases b
        · exact absurd (show (0 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) by decide) hb
        · exact absurd (show (1 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) by decide) hb
        · norm_num [growW]
      · unfold net
        rw [Finset.sum_product]
        refine Finset.sum_neg (fun s _ => ?_) ⟨((0 : Fin 2), (0 : Fin 2)), Finset.mem_univ _⟩
        rw [Finset.sum_pair (by decide)]
        show (1 : ℝ) * chance3 0 * (growW true s 0 - growW false s 0) +
          1 * chance3 1 * (growW true s 1 - growW false s 1) < 0
        norm_num [chance3, growW]

example : worth ⟨20, 0, 5, 8, 4⟩ (1 / 4) = 14 ∧ worth ⟨20, 0, 5, 8, 4⟩ 1 = 11 ∧
    worth ((⟨20, 0, 5, 8, 4⟩ : IP.Work).withException 0 2) 1 = 13 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [worth, IP.Work.withException]

end Models

end Lex.BareTerms
