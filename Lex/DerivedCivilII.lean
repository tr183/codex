import Lex.DerivedCivil

open Finset Filter Topology

namespace Lex
namespace DerivedCivil

section Terms

variable {W : World} {C : Contract W} {G : Finset W.Being} {ι : Type*} {I : Finset ι} {base : C.State → ℝ}
  {v : C.State → ι → ℝ} {ok : C.State → ι → Prop}

theorem sorting_justified_wide {lE : C.Law} {κ : ℝ} (hκ : ∀ b ∈ G, C.chance b = κ) (hS : Contract.Sorting v ok)
    (hE : Contract.Alloc C G lE I base v ok) (hEf : lE ∈ C.feasible)
    (hfam : ∀ l ∈ C.feasible, l ≠ lE → (∃ go : C.State → ι → Prop, Contract.Alloc C G l I base v go ∧
      ∃ s, ∃ i ∈ I, (go s i ∧ ¬ ok s i ∧ v s i < 0) ∨ (ok s i ∧ ¬ go s i ∧ 0 < v s i)) ∧
      ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare lE s b) :
    C.Justified lE := by
  refine justified_of_group_best hκ hEf fun l hl hne => ?_
  obtain ⟨⟨go, hX, herr⟩, hout⟩ := hfam l hl hne
  have hw := hS.waste hX hE hout herr
  exact ⟨hout, hw.le, hw.lt⟩

theorem unread_terms_rule_justified {lE : C.Law} {d r : W.Being} [DecidableEq W.Being]
    (hch : C.chance d = C.chance r) (hE : Contract.Alloc C {d, r} lE I base v fun s i => 0 ≤ v s i)
    (hEf : lE ∈ C.feasible)
    (hfam : ∀ l ∈ C.feasible, l ≠ lE → (∃ go : C.State → ι → Prop, Contract.Alloc C {d, r} l I base v go ∧
      ∃ s, ∃ i ∈ I, (go s i ∧ v s i < 0) ∨ (¬ go s i ∧ 0 < v s i)) ∧
      ∀ s b, b ∉ ({d, r} : Finset W.Being) → C.welfare l s b ≤ C.welfare lE s b) :
    C.Justified lE := by
  have hκ : ∀ b ∈ ({d, r} : Finset W.Being), C.chance b = C.chance r := by
    intro b hb
    rcases Finset.mem_insert.1 hb with rfl | hb
    · exact hch
    · rw [Finset.mem_singleton.1 hb]
  have hS : Contract.Sorting v fun s i => 0 ≤ v s i := ⟨fun _ _ h => h, fun _ _ h => le_of_lt (not_le.1 h)⟩
  refine sorting_justified_wide hκ hS hE hEf fun l hl hne => ?_
  obtain ⟨⟨go, hX, s, i, hi, herr⟩, hout⟩ := hfam l hl hne
  refine ⟨⟨go, hX, s, i, hi, ?_⟩, hout⟩
  rcases herr with ⟨hg, hv⟩ | ⟨hg, hv⟩
  · exact Or.inl ⟨hg, not_le.2 hv, hv⟩
  · exact Or.inr ⟨hv.le, hg, hv⟩

end Terms

section Liability

variable {W : World} {C : Contract W}

theorem liability_justified_wide {X : Type*} {lL : C.Law} {G : Finset W.Being} {κ : ℝ}
    (hκ : ∀ b ∈ G, C.chance b = κ) (hG : G.Nonempty) (hLf : lL ∈ C.feasible) {care : C.Law → X} {c π : X → ℝ}
    {h B : ℝ}
    (hexp : ∀ l ∈ C.feasible, ∑ s ∈ C.states, C.prob s * ∑ b ∈ G, C.welfare l s b =
      B - Torts.socialCost c π h (care l))
    (hopt : ∀ l ∈ C.feasible, l ≠ lL → Torts.socialCost c π h (care lL) < Torts.socialCost c π h (care l))
    (hout : ∀ l ∈ C.feasible, ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare lL s b) :
    C.Justified lL := by
  refine justified_of_group_best_expect hκ hG hLf fun l hl hne => ⟨hout l hl, ?_⟩
  rw [hexp l hl, hexp lL hLf]
  linarith [hopt l hl hne]

end Liability

section Veto

variable {W : World} {C : Contract W}

open Contracts

open Classical in

theorem protections_paretoBetter_veto {lV lP : C.Law} {wo ho : W.Being} {v p : ℝ} {cost : C.State → ℝ}
    (hwh : wo ≠ ho) (hV : Plays C wo ho v p cost lV 0 true fun _ => true) (hP : ExpectationPlays C wo ho v p cost lP)
    (hrest : ∀ s b, b ≠ wo → b ≠ ho → C.welfare lV s b ≤ C.welfare lP s b) (hc : ∃ s, v < cost s) :
    C.ParetoBetter lP lV :=
  expectation_paretoBetter_specific hwh hV hP hrest hc

open Classical in

theorem veto_not_justified {lV lP : C.Law} {wo ho : W.Being} {v p : ℝ} {cost : C.State → ℝ}
    (hwh : wo ≠ ho) (hV : Plays C wo ho v p cost lV 0 true fun _ => true) (hP : ExpectationPlays C wo ho v p cost lP)
    (hrest : ∀ s b, b ≠ wo → b ≠ ho → C.welfare lV s b ≤ C.welfare lP s b) (hc : ∃ s, v < cost s)
    (hPf : lP ∈ C.feasible) : ¬ C.Justified lV :=
  fun hj => hj.2 lP hPf (Contract.superior_of_paretoBetter (protections_paretoBetter_veto hwh hV hP hrest hc))

theorem share_minus_veto (v c D : ℝ) : joint v c D - (v - c) = if c ≤ D then 0 else c - v := by
  unfold joint
  split_ifs <;> ring

open Classical in

theorem protection_not_beaten_by_veto [DecidableEq W.Being] {lV lP : C.Law} {wo ho : W.Being} {v p pP D : ℝ}
    {cost : C.State → ℝ} (hwh : wo ≠ ho) (hch : C.chance wo = C.chance ho)
    (hV : Plays C wo ho v p cost lV 0 true fun _ => true)
    (hP : Plays C wo ho v pP cost lP D true fun s => decide (cost s ≤ D))
    (hrest : ∀ s b, b ∉ ({wo, ho} : Finset W.Being) → C.welfare lV s b ≤ C.welfare lP s b)
    (hgain : 0 < ∑ s ∈ C.states, C.prob s * (if cost s ≤ D then 0 else cost s - v)) :
    ¬ C.Superior lV lP := by
  have hκ : ∀ b ∈ ({wo, ho} : Finset W.Being), C.chance b = C.chance ho := by
    intro b hb
    rcases Finset.mem_insert.1 hb with rfl | hb
    · exact hch
    · rw [Finset.mem_singleton.1 hb]
  have tV : ∀ s, ∑ b ∈ ({wo, ho} : Finset W.Being), C.welfare lV s b = v - cost s := by
    intro s
    rw [Finset.sum_pair hwh, (hV s).1, (hV s).2]
    simp only [buyerPay, sellerWelfare]
    ring
  have tP : ∀ s, ∑ b ∈ ({wo, ho} : Finset W.Being), C.welfare lP s b = joint v (cost s) D := by
    intro s
    rw [Finset.sum_pair hwh, (hP s).1, (hP s).2]
    exact joint_eq _ _ _ _
  refine Contract.not_superior_of_lt chooser_id (value_id_lt_of_group_expect hκ ⟨wo, Finset.mem_insert_self _ _⟩
    hrest ?_)
  simp only [tV, tP]
  rw [← sub_pos, ← Finset.sum_sub_distrib]
  refine lt_of_lt_of_eq hgain (Finset.sum_congr rfl fun s _ => ?_)
  rw [← mul_sub, share_minus_veto]

end Veto

section Commons

theorem waste_one {A : ℝ → ℝ} {c Xs e X d : ℝ} (hX : Property.IsEfficient A c Xs) (he : 0 < e) (hY : 0 < X - e)
    (hbr : ∀ y, 0 ≤ y → y * (A (y + (X - e)) - c) ≤ e * (A X - c)) (hA : HasDerivAt A d X) (hd : d < 0) :
    Property.surplus A c X < Property.surplus A c Xs := by
  by_contra hle
  rw [not_lt] at hle
  have hE : e + (X - e) = X := by ring
  have hA' : HasDerivAt A d (e + (X - e)) := by rwa [hE]
  have hmax : IsLocalMax (fun y => (y + (X - e)) * (A (y + (X - e)) - c)) e := by
    refine Filter.eventually_of_mem (Ioi_mem_nhds he) fun y hy => ?_
    show (y + (X - e)) * (A (y + (X - e)) - c) ≤ (e + (X - e)) * (A (e + (X - e)) - c)
    rw [hE]
    have h1 := hX.2 (y + (X - e)) (by linarith [Set.mem_Ioi.1 hy])
    unfold Property.surplus at h1 hle
    linarith
  have hpmax : IsLocalMax (fun y => y * (A (y + (X - e)) - c)) e := by
    refine Filter.eventually_of_mem (Ioi_mem_nhds he) fun y hy => ?_
    show y * (A (y + (X - e)) - c) ≤ e * (A (e + (X - e)) - c)
    rw [hE]
    exact hbr y (le_of_lt hy)
  have h1 := hmax.hasDerivAt_eq_zero (Property.hasDerivAt_social (c := c) hA')
  have h2 := hpmax.hasDerivAt_eq_zero (Property.hasDerivAt_rent (c := c) hA')
  rw [hE] at h1 h2
  nlinarith [mul_neg_of_pos_of_neg hY hd]

variable {W : World} {C : Contract W}

open Property CivilGaps

theorem openAccess_best_response {lo : C.Law} {G : Finset W.Being} {A : ℝ → ℝ} {c : ℝ} {lvl : C.Action → ℝ}
    {κ : C.State → W.Being → ℝ} (hO : OpenAccess C lo G A c lvl κ) {s : C.State} {j : W.Being} (hj : j ∈ G)
    (hs : C.selfish s j) (y : ℝ) (hy : 0 ≤ y) :
    y * (A (y + (tot G (effort lo lvl s) - effort lo lvl s j)) - c) ≤
      effort lo lvl s j * (A (tot G (effort lo lvl s)) - c) := by
  obtain ⟨x, rfl⟩ := hO.level y
  have hI := C.self_interest lo s j (hO.actor j hj) hs x
  rw [hO.payoff s j hj, hO.payoff s j hj] at hI
  have e : lvl (C.act lo s j) + (tot G (fun i => lvl (C.act lo s i)) - lvl (C.act lo s j)) =
      tot G (fun i => lvl (C.act lo s i)) := by ring
  rw [e] at hI
  unfold effort
  linarith

open Classical in

theorem openAccess_not_justified_I2 {lo lq : C.Law} {G : Finset W.Being} {A : ℝ → ℝ} {c : ℝ}
    {lvl : C.Action → ℝ} {κ : C.State → W.Being → ℝ} (hO : OpenAccess C lo G A c lvl κ) {Xs : ℝ}
    (hX : IsEfficient A c Xs) (hT : Contract.BoundedTransfers C G) (hq : lq ∈ C.feasible) {base : C.State → ℝ}
    (hto : ∀ s, Contract.total C G lo s = base s + surplus A c (tot G (effort lo lvl s)))
    (htq : ∀ s, Contract.total C G lq s = base s + surplus A c Xs)
    (hout : ∀ s b, b ∉ G → C.welfare lo s b ≤ C.welfare lq s b) {j : W.Being} (hj : j ∈ G)
    (hej : ∀ s, 0 < effort lo lvl s j) (hY : ∀ s, 0 < tot G (effort lo lvl s) - effort lo lvl s j)
    (hder : ∀ s, ∃ d < 0, HasDerivAt A d (tot G (effort lo lvl s))) : ¬ C.Justified lo := by
  have hpos : 0 < ∑ s ∈ C.states.filter (C.selfish · j), C.prob s := by
    have h1 := C.mostly_selfish j (hO.actor j hj)
    have h0 : 0 ≤ ∑ s ∈ C.states, C.prob s := Finset.sum_nonneg fun s _ => (C.prob_pos s).le
    linarith
  obtain ⟨s₀, hs₀⟩ := Finset.nonempty_of_sum_ne_zero hpos.ne'
  have hsel := (Finset.mem_filter.1 hs₀).2
  refine hT.not_justified_of_redistribution hq hout (fun s => ?_) ⟨s₀, ?_⟩
  · rw [hto, htq]
    have h0 : 0 ≤ tot G (effort lo lvl s) :=
      Finset.sum_nonneg fun b hb => hO.effort_nonneg s b hb
    linarith [hX.2 _ h0]
  · rw [hto, htq]
    obtain ⟨d, hd, hA⟩ := hder s₀
    have := waste_one hX (hej s₀) (hY s₀) (fun y hy => openAccess_best_response hO hj hsel y hy) hA hd
    linarith

end Commons

end DerivedCivil
end Lex
