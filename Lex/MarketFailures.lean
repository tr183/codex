import Lex.Axioms
import Lex.Worlds
import Lex.SharesGain

open Finset Filter Topology

namespace Lex.MarketFailures

open Contract (superior_irrefl total Compensates TU paretoBetter_of_compensates exists_selfish not_superior_of_lt
  superior_of_groupState Regulation value_by_being sum_prob_add)

section Bridge

variable {W : World} {C : Contract W}

theorem total_undominated {G : Finset W.Being} {l l' : C.Law} (h : C.Justified l) (hTU : TU C G)
    (hl' : l' ∈ C.feasible) (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hge : ∀ s, total C G l s ≤ total C G l' s) : ∀ s, total C G l' s ≤ total C G l s := by
  by_contra hlt
  push Not at hlt
  obtain ⟨l'', hl'', hc⟩ := hTU l h.1 l' hl' hge
  exact h.efficient ⟨l'', hl'', paretoBetter_of_compensates hc hout hge hlt⟩

theorem not_justified_of_total_lt {G : Finset W.Being} {l l' : C.Law} (hTU : TU C G) (hl' : l' ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) (hge : ∀ s, total C G l s ≤ total C G l' s)
    (hgt : ∃ s, total C G l s < total C G l' s) : ¬ C.Justified l := fun h => by
  obtain ⟨s, hs⟩ := hgt
  exact absurd (total_undominated h hTU hl' hout hge s) (not_le.2 hs)

theorem act_level_max {l : C.Law} {s : C.State} {b : W.Being} (hb : W.actor b) (hs : C.selfish s b)
    {lvl : C.Action → ℝ} (hlvl : Function.Surjective lvl) {π : ℝ → ℝ}
    (hpay : ∀ a, C.payoffIf l s b a = π (lvl a)) : ∀ q, π q ≤ π (lvl (C.act l s b)) := by
  intro q
  obtain ⟨a, rfl⟩ := hlvl q
  rw [← hpay, ← hpay]
  exact C.self_interest l s b hb hs a

end Bridge

theorem isLocalMax_of_forall {f : ℝ → ℝ} {x : ℝ} (h : ∀ y, f y ≤ f x) : IsLocalMax f x :=
  Filter.Eventually.of_forall h

theorem isLocalMax_of_forall_ge {f : ℝ → ℝ} {x c : ℝ} (hc : c < x) (h : ∀ y, c ≤ y → f y ≤ f x) :
    IsLocalMax f x :=
  Filter.eventually_of_mem (Ioi_mem_nhds hc) fun y hy => h y (le_of_lt hy)

theorem concave_tangent {f : ℝ → ℝ} {x d : ℝ} (hf : ConcaveOn ℝ Set.univ f) (hd : HasDerivAt f d x) (y : ℝ) :
    f y ≤ f x + d * (y - x) := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have := hf.slope_le_of_hasDerivAt (Set.mem_univ x) (Set.mem_univ y) hxy hd
    rw [slope_def_field, div_le_iff₀ (sub_pos.2 hxy)] at this
    nlinarith
  · simp
  · have := hf.le_slope_of_hasDerivAt (Set.mem_univ y) (Set.mem_univ x) hyx hd
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 hyx)] at this
    nlinarith

section Externality

theorem overproduction {π H : ℝ → ℝ} {qm qs : ℝ} (hm : ∀ q, π q ≤ π qm)
    (hs : ∀ q, π q - H q ≤ π qs - H qs) (hH : StrictMono H) : qs ≤ qm := by
  by_contra h
  push Not at h
  have h1 := hH h
  have h2 := hm qs
  have h3 := hs qm
  linarith

theorem market_inefficient {π H : ℝ → ℝ} {qm qs : ℝ} (hm : ∀ q, π q ≤ π qm)
    (hs : ∀ q, π q - H q ≤ π qs - H qs) (hπ : DifferentiableAt ℝ π qm) (hH : DifferentiableAt ℝ H qm)
    (hh : 0 < deriv H qm) : π qm - H qm < π qs - H qs := by
  by_contra hle
  push Not at hle
  have hmax : IsLocalMax (fun q => π q - H q) qm := isLocalMax_of_forall fun q => (hs q).trans hle
  have h1 := hmax.hasDerivAt_eq_zero (hπ.hasDerivAt.sub hH.hasDerivAt)
  have h2 : deriv π qm = 0 := (isLocalMax_of_forall hm).deriv_eq_zero
  linarith

theorem strict_overproduction {π H : ℝ → ℝ} {qm qs : ℝ} (hm : ∀ q, π q ≤ π qm)
    (hs : ∀ q, π q - H q ≤ π qs - H qs) (hH : StrictMono H) (hπ : DifferentiableAt ℝ π qm)
    (hH' : DifferentiableAt ℝ H qm) (hh : 0 < deriv H qm) : qs < qm :=
  lt_of_le_of_ne (overproduction hm hs hH) fun h => by
    have := market_inefficient hm hs hπ hH' hh
    rw [h] at this
    exact lt_irrefl _ this

theorem pigou_charge {π H : ℝ → ℝ} {qs : ℝ} (hc : ConcaveOn ℝ Set.univ π) (hπ : DifferentiableAt ℝ π qs)
    (hH : DifferentiableAt ℝ H qs) (hs : ∀ q, π q - H q ≤ π qs - H qs) :
    ∀ q, π q - deriv H qs * q ≤ π qs - deriv H qs * qs := by
  have h0 := (isLocalMax_of_forall hs).hasDerivAt_eq_zero (hπ.hasDerivAt.sub hH.hasDerivAt)
  intro q
  have h1 := concave_tangent hc hπ.hasDerivAt q
  have h2 : deriv π qs = deriv H qs := by linarith
  rw [h2] at h1
  linarith

theorem pigou_beats_ban {S : ℝ → ℝ} {qs : ℝ} (hs : ∀ q, S q ≤ S qs) (hval : ∃ q, S 0 < S q) : S 0 < S qs := by
  obtain ⟨q, hq⟩ := hval
  exact hq.trans_le (hs q)

theorem quad_externality {a h : ℝ} (hh : 0 < h) (ha : h < a) :
    (∀ q, a * q - q ^ 2 / 2 ≤ a * a - a ^ 2 / 2) ∧
    (∀ q, a * q - q ^ 2 / 2 - h * q ≤ a * (a - h) - (a - h) ^ 2 / 2 - h * (a - h)) ∧
    (a * (a - h) - (a - h) ^ 2 / 2 - h * (a - h)) - (a * a - a ^ 2 / 2 - h * a) = h ^ 2 / 2 ∧
    (a * (a - h) - (a - h) ^ 2 / 2 - h * (a - h)) = (a - h) ^ 2 / 2 ∧ 0 < h ^ 2 / 2 ∧ 0 < (a - h) ^ 2 / 2 := by
  refine ⟨fun q => by nlinarith [sq_nonneg (q - a)], fun q => by nlinarith [sq_nonneg (q - (a - h))],
    by ring, by ring, by positivity, by nlinarith [sq_pos_of_pos (sub_pos.2 ha)]⟩

variable {W : World} {C : Contract W}

structure Externality (C : Contract W) (G : Finset W.Being) (lf lp : C.Law) (b : W.Being) (lvl : C.Action → ℝ)
    (π H : ℝ → ℝ) (κ qs : ℝ) : Prop where
  actor : W.actor b
  level : Function.Surjective lvl
  payoff : ∀ s a, C.payoffIf lf s b a = π (lvl a)
  market : ∀ s, total C G lf s = π (lvl (C.act lf s b)) - H (lvl (C.act lf s b)) + κ
  pigou : ∀ s, total C G lp s = π qs - H qs + κ
  outside : ∀ s c, c ∉ G → C.welfare lf s c ≤ C.welfare lp s c
  efficient : ∀ q, π q - H q ≤ π qs - H qs
  smooth_payoff : Differentiable ℝ π
  smooth_harm : Differentiable ℝ H
  harm : ∀ q, 0 < deriv H q

theorem Externality.not_justified {G : Finset W.Being} {lf lp : C.Law} {b : W.Being} {lvl : C.Action → ℝ}
    {π H : ℝ → ℝ} {κ qs : ℝ} (hE : Externality C G lf lp b lvl π H κ qs) (hTU : TU C G)
    (hlp : lp ∈ C.feasible) : ¬ C.Justified lf := by
  obtain ⟨s0, hs0⟩ := exists_selfish (C := C) hE.actor
  refine not_justified_of_total_lt hTU hlp hE.outside (fun s => ?_) ⟨s0, ?_⟩
  · rw [hE.market, hE.pigou]
    linarith [hE.efficient (lvl (C.act lf s b))]
  · rw [hE.market, hE.pigou]
    have hm := act_level_max hE.actor hs0 hE.level (hE.payoff s0)
    have := market_inefficient hm hE.efficient (hE.smooth_payoff _) (hE.smooth_harm _) (hE.harm _)
    linarith

theorem ban_not_justified {G : Finset W.Being} {lb lp : C.Law} {π H : ℝ → ℝ} {κ qs : ℝ} [Nonempty C.State]
    (hTU : TU C G) (hlp : lp ∈ C.feasible) (hban : ∀ s, total C G lb s = π 0 - H 0 + κ)
    (hpig : ∀ s, total C G lp s = π qs - H qs + κ) (hout : ∀ s c, c ∉ G → C.welfare lb s c ≤ C.welfare lp s c)
    (hs : ∀ q, π q - H q ≤ π qs - H qs) (hval : ∃ q, π 0 - H 0 < π q - H q) : ¬ C.Justified lb := by
  have h := pigou_beats_ban (S := fun q => π q - H q) hs hval
  obtain ⟨s0⟩ := ‹Nonempty C.State›
  refine not_justified_of_total_lt hTU hlp hout (fun s => ?_) ⟨s0, ?_⟩
  · rw [hban, hpig]; linarith [hs 0]
  · rw [hban, hpig]; linarith

theorem env_next_le {l l' : C.Law} {s s' : C.State} {p : Place} {n : ℕ}
    (henv : C.env l s p n ≤ C.env l' s' p n) (huse : C.use l' s' p n ≤ C.use l s p n) :
    C.env l s p (n + 1) ≤ C.env l' s' p (n + 1) := by
  rw [C.env_step, C.env_step]
  linarith [C.regen_mono p henv]

theorem later_welfare_le {l l' : C.Law} {s s' : C.State} {c : W.Being}
    (henv : C.env l s (W.place c) (W.gen c) ≤ C.env l' s' (W.place c) (W.gen c))
    (hshare : C.share l s c = C.share l' s' c) (hsuf : C.suffering l s c = C.suffering l' s' c) :
    C.welfare l s c ≤ C.welfare l' s' c := by
  rw [C.welfare_eq, C.welfare_eq, hshare, hsuf]
  linarith [C.good_mono_env c (C.share l' s' c) henv]

end Externality

section PublicGood

theorem nash_global {v : ℝ → ℝ} {GN g : ℝ} (hc : ConcaveOn ℝ Set.univ v) (hg : 0 < g)
    (hN : ∀ x, GN - g ≤ x → v x - x ≤ v GN - GN) : ∀ x, v x - x ≤ v GN - GN := by
  have hcc : ConcaveOn ℝ Set.univ (fun x => v x - x) := hc.sub (convexOn_id convex_univ)
  exact IsMaxOn.of_isLocalMax_of_convex_univ (isLocalMax_of_forall_ge (by linarith) hN) hcc

theorem publicGood_underprovision {v : ℝ → ℝ} {n GN GS g : ℝ} (hn : 1 < n) (hv : StrictMono v)
    (hc : ConcaveOn ℝ Set.univ v) (hg : 0 < g) (hN : ∀ x, GN - g ≤ x → v x - x ≤ v GN - GN)
    (hGN : 0 ≤ GN) (hS : ∀ x, 0 ≤ x → n * v x - x ≤ n * v GS - GS) : GN ≤ GS := by
  have h1 := nash_global hc hg hN GS
  have h2 := hS GN hGN
  by_contra h
  push Not at h
  have h4 := hv h
  nlinarith [mul_pos (sub_pos.2 hn) (sub_pos.2 h4)]

theorem publicGood_strict {v : ℝ → ℝ} {n GN GS g : ℝ} (hn : 1 < n) (hv : StrictMono v)
    (hc : ConcaveOn ℝ Set.univ v) (hg : 0 < g) (hN : ∀ x, GN - g ≤ x → v x - x ≤ v GN - GN)
    (hpos : 0 < GN) (hS : ∀ x, 0 ≤ x → n * v x - x ≤ n * v GS - GS) (hd : DifferentiableAt ℝ v GN) :
    n * v GN - GN < n * v GS - GS ∧ GN < GS := by
  have hglob := nash_global hc hg hN
  have h1 := (isLocalMax_of_forall hglob).hasDerivAt_eq_zero (hd.hasDerivAt.sub (hasDerivAt_id' GN))
  have hW : n * v GN - GN < n * v GS - GS := by
    by_contra hle
    push Not at hle
    have hmax : IsLocalMax (fun x => n * v x - x) GN :=
      isLocalMax_of_forall_ge (c := 0) hpos fun x hx => (hS x hx).trans hle
    have h2 := hmax.hasDerivAt_eq_zero ((hd.hasDerivAt.const_mul n).sub (hasDerivAt_id' GN))
    have h3 : deriv v GN = 1 := by linarith
    rw [h3] at h2
    linarith
  refine ⟨hW, lt_of_le_of_ne (publicGood_underprovision hn hv hc hg hN hpos.le hS) fun h => ?_⟩
  rw [h] at hW
  exact lt_irrefl _ hW

variable {W : World} {C : Contract W}

theorem voluntary_not_justified {G : Finset W.Being} {lv lc : C.Law} {v : ℝ → ℝ} {n GN GS g κ : ℝ}
    [Nonempty C.State] (hTU : TU C G) (hlc : lc ∈ C.feasible)
    (hvol : ∀ s, total C G lv s = n * v GN - GN + κ) (hcomp : ∀ s, total C G lc s = n * v GS - GS + κ)
    (hout : ∀ s c, c ∉ G → C.welfare lv s c ≤ C.welfare lc s c) (hn : 1 < n) (hv : StrictMono v)
    (hc : ConcaveOn ℝ Set.univ v) (hg : 0 < g) (hN : ∀ x, GN - g ≤ x → v x - x ≤ v GN - GN)
    (hpos : 0 < GN) (hS : ∀ x, 0 ≤ x → n * v x - x ≤ n * v GS - GS) (hd : DifferentiableAt ℝ v GN) :
    ¬ C.Justified lv := by
  have h := (publicGood_strict hn hv hc hg hN hpos hS hd).1
  obtain ⟨s0⟩ := ‹Nonempty C.State›
  refine not_justified_of_total_lt hTU hlc hout (fun s => ?_) ⟨s0, ?_⟩ <;> rw [hvol, hcomp] <;> linarith

end PublicGood

section Monopoly

theorem monopoly_inefficient {U P K : ℝ → ℝ} {qM qE : ℝ} (hU : HasDerivAt U (P qM) qM)
    (hP : DifferentiableAt ℝ P qM) (hK : DifferentiableAt ℝ K qM) (hslope : deriv P qM < 0) (hq : 0 < qM)
    (hM : ∀ q, 0 ≤ q → q * P q - K q ≤ qM * P qM - K qM) (hE : ∀ q, 0 ≤ q → U q - K q ≤ U qE - K qE) :
    U qM - K qM < U qE - K qE := by
  have h1 := (isLocalMax_of_forall_ge (c := 0) hq hM).hasDerivAt_eq_zero
    (((hasDerivAt_id' qM).mul hP.hasDerivAt).sub hK.hasDerivAt)
  by_contra hle
  push Not at hle
  have h2 := (isLocalMax_of_forall_ge (c := 0) hq fun q hq0 => (hE q hq0).trans hle).hasDerivAt_eq_zero
    (hU.sub hK.hasDerivAt)
  nlinarith [mul_pos hq (neg_pos.2 hslope)]

theorem linear_monopoly {a b c qM qE : ℝ} (hb : 0 < b) (hac : c < a) (hqM : 2 * b * qM = a - c)
    (hqE : b * qE = a - c) :
    (∀ q, (a - b * q - c) * q ≤ (a - b * qM - c) * qM) ∧
    (∀ q, (a - c) * q - b * q ^ 2 / 2 ≤ (a - c) * qE - b * qE ^ 2 / 2) ∧ qM < qE ∧
    ((a - c) * qE - b * qE ^ 2 / 2) - ((a - c) * qM - b * qM ^ 2 / 2) = b * qM ^ 2 / 2 ∧
    b * qM ^ 2 / 2 = (a - c) ^ 2 / (8 * b) ∧ 0 < (a - c) ^ 2 / (8 * b) := by
  have hE2 : qE = 2 * qM := by
    have : b * qE = b * (2 * qM) := by linarith
    exact mul_left_cancel₀ hb.ne' this
  have hqMpos : 0 < qM := by nlinarith
  have ha : a = 2 * b * qM + c := by linarith
  subst hE2 ha
  refine ⟨fun q => ?_, fun q => ?_, by linarith, ?_, ?_, by positivity⟩
  · nlinarith [mul_nonneg hb.le (sq_nonneg (q - qM))]
  · nlinarith [mul_nonneg hb.le (sq_nonneg (q - 2 * qM))]
  · ring
  · field_simp
    ring

theorem price_cap {a b c p qc : ℝ} (hb : 0 < b) (hcp : c ≤ p) (hpM : 2 * p ≤ a + c) (hqc : b * qc = a - p) :
    ∀ q, 0 ≤ q → (min (a - b * q) p - c) * q ≤ (min (a - b * qc) p - c) * qc := by
  intro q hq
  have hqc' : a - b * qc = p := by linarith
  rw [hqc', min_self]
  rcases le_total p (a - b * q) with h | h
  · rw [min_eq_right h]
    have : q ≤ qc := by nlinarith
    exact mul_le_mul_of_nonneg_left this (by linarith)
  · rw [min_eq_left h]
    have hq' : qc ≤ q := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.2 hq') (by nlinarith : (0 : ℝ) ≤ b * (q + qc) - (a - c))]

theorem price_cap_surplus {a b c p qc qM : ℝ} (hb : 0 < b) (hcp : c ≤ p) (hpM : 2 * p ≤ a + c)
    (hqc : b * qc = a - p) (hqM : 2 * b * qM = a - c) :
    qM ≤ qc ∧ (a - c) * qM - b * qM ^ 2 / 2 ≤ (a - c) * qc - b * qc ^ 2 / 2 ∧
    (2 * p < a + c → (a - c) * qM - b * qM ^ 2 / 2 < (a - c) * qc - b * qc ^ 2 / 2) := by
  have h1 : qM ≤ qc := by nlinarith
  have h2 : qc ≤ 2 * qM := by nlinarith
  refine ⟨h1, ?_, fun h => ?_⟩
  · nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), mul_nonneg hb.le (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2))]
  · have h1' : qM < qc := by nlinarith
    nlinarith [mul_pos hb (mul_pos (sub_pos.2 h1') (by linarith : (0 : ℝ) < 3 * qM - qc + (qc - qM)))]

variable {W : World} {C : Contract W}

theorem monopoly_not_justified {G : Finset W.Being} {lm lr : C.Law} {U P K : ℝ → ℝ} {qM qE κ : ℝ}
    [Nonempty C.State] (hTU : TU C G) (hlr : lr ∈ C.feasible)
    (hmon : ∀ s, total C G lm s = U qM - K qM + κ) (hreg : ∀ s, total C G lr s = U qE - K qE + κ)
    (hout : ∀ s c, c ∉ G → C.welfare lm s c ≤ C.welfare lr s c) (hU : HasDerivAt U (P qM) qM)
    (hP : DifferentiableAt ℝ P qM) (hK : DifferentiableAt ℝ K qM) (hslope : deriv P qM < 0) (hq : 0 < qM)
    (hM : ∀ q, 0 ≤ q → q * P q - K q ≤ qM * P qM - K qM) (hE : ∀ q, 0 ≤ q → U q - K q ≤ U qE - K qE) :
    ¬ C.Justified lm := by
  have h := monopoly_inefficient hU hP hK hslope hq hM hE
  obtain ⟨s0⟩ := ‹Nonempty C.State›
  refine not_justified_of_total_lt hTU hlr hout (fun s => ?_) ⟨s0, ?_⟩ <;> rw [hmon, hreg] <;> linarith

end Monopoly

section Lemons

open Classical in

noncomputable def lemonValue (lam sG bG bB p : ℝ) : ℝ := if sG ≤ p then lam * bG + (1 - lam) * bB else bB

theorem lemons_unravel {lam sG bG bB : ℝ} (hfail : lam * bG + (1 - lam) * bB < sG) :
    ∀ p, p = lemonValue lam sG bG bB p → p < sG := by
  intro p hp
  by_contra h
  push Not at h
  simp only [lemonValue, h, ↓reduceIte] at hp
  linarith

theorem lemons_only_bad_trade {lam sG bG bB sB : ℝ} (hB : sB ≤ bB) (hBG : bB < sG) :
    sB ≤ bB ∧ bB = lemonValue lam sG bG bB bB ∧ bB < sG := by
  refine ⟨hB, ?_, hBG⟩
  simp only [lemonValue, not_le.2 hBG, ↓reduceIte]

theorem lemons_iff {lam sG bG bB sB : ℝ} (hs : sB ≤ sG) :
    (∃ p, sB ≤ p ∧ p = lemonValue lam sG bG bB p ∧ sG ≤ p) ↔ sG ≤ lam * bG + (1 - lam) * bB := by
  constructor
  · rintro ⟨p, -, hp, hsp⟩
    simp only [lemonValue, hsp, ↓reduceIte] at hp
    linarith
  · intro h
    refine ⟨lam * bG + (1 - lam) * bB, by linarith, ?_, h⟩
    simp only [lemonValue, h, ↓reduceIte]

theorem disclosure_gain {lam sG bG bB sB : ℝ} (hlam : 0 < lam) (hG : sG < bG) :
    (1 - lam) * (bB - sB) < lam * (bG - sG) + (1 - lam) * (bB - sB) := by
  nlinarith [mul_pos hlam (sub_pos.2 hG)]

variable {W : World} {C : Contract W}

theorem nondisclosure_not_justified {G : Finset W.Being} {ln ld : C.Law} {lam sG bG bB sB N κ : ℝ}
    [Nonempty C.State] (hTU : TU C G) (hld : ld ∈ C.feasible)
    (hno : ∀ s, total C G ln s = N * ((1 - lam) * (bB - sB)) + κ)
    (hdis : ∀ s, total C G ld s = N * (lam * (bG - sG) + (1 - lam) * (bB - sB)) + κ)
    (hout : ∀ s c, c ∉ G → C.welfare ln s c ≤ C.welfare ld s c) (hN : 0 < N) (hlam : 0 < lam)
    (hG : sG < bG) : ¬ C.Justified ln := by
  have h := mul_lt_mul_of_pos_left (disclosure_gain (bB := bB) (sB := sB) hlam hG) hN
  obtain ⟨s0⟩ := ‹Nonempty C.State›
  refine not_justified_of_total_lt hTU hld hout (fun s => ?_) ⟨s0, ?_⟩ <;> rw [hno, hdis] <;> linarith

end Lemons

section Regulation

end Regulation

section Insurance

variable {W : World} {C : Contract W}

noncomputable def mean (C : Contract W) (G : Finset W.Being) (l : C.Law) (s : C.State) : ℝ :=
  (∑ b ∈ G, C.chance b * C.welfare l s b) / ∑ b ∈ G, C.chance b

theorem equalize_superior {G : Finset W.Being} {lu le : C.Law}
    (hin : ∀ s b, b ∈ G → C.welfare le s b = mean C G lu s)
    (hout : ∀ s b, b ∉ G → C.welfare le s b = C.welfare lu s b)
    (hne : ∃ s, ∃ b ∈ G, C.welfare lu s b ≠ mean C G lu s) : C.Superior le lu := by
  obtain ⟨s0, b1, hb1, hne1⟩ := hne
  have hGle : ∀ φ, Chooser φ → ∀ s, ∑ b ∈ G, C.chance b * φ (C.welfare lu s b) ≤
      ∑ b ∈ G, C.chance b * φ (C.welfare le s b) := by
    intro φ hφ s
    have e : ∑ b ∈ G, C.chance b * φ (C.welfare le s b) = ∑ b ∈ G, C.chance b * φ (mean C G lu s) :=
      Finset.sum_congr rfl fun b hb => by rw [hin s b hb]
    rw [e, ← Finset.sum_mul]
    exact jensen_weighted hφ.2 G C.chance (C.welfare lu s) fun b _ => C.chance_pos b

  have hlt0 : ∑ b ∈ G, C.chance b * min (C.welfare lu s0 b) (mean C G lu s0) <
      ∑ b ∈ G, C.chance b * min (C.welfare le s0 b) (mean C G lu s0) := by
    have hr : ∑ b ∈ G, C.chance b * min (C.welfare le s0 b) (mean C G lu s0) =
        ∑ b ∈ G, C.chance b * mean C G lu s0 :=
      Finset.sum_congr rfl fun b hb => by rw [hin s0 b hb, min_self]
    rw [hr]
    have hP : 0 < ∑ b ∈ G, C.chance b := Finset.sum_pos (fun b _ => C.chance_pos b) ⟨b1, hb1⟩
    obtain ⟨b2, hb2, hlt2⟩ : ∃ b ∈ G, C.welfare lu s0 b < mean C G lu s0 := by
      by_contra hcon
      push Not at hcon
      have hgt1 : mean C G lu s0 < C.welfare lu s0 b1 := lt_of_le_of_ne (hcon b1 hb1) (Ne.symm hne1)
      have hsum : ∑ b ∈ G, C.chance b * mean C G lu s0 < ∑ b ∈ G, C.chance b * C.welfare lu s0 b :=
        Finset.sum_lt_sum (fun b hb => mul_le_mul_of_nonneg_left (hcon b hb) (C.chance_pos b).le)
          ⟨b1, hb1, mul_lt_mul_of_pos_left hgt1 (C.chance_pos b1)⟩
      have hμ : mean C G lu s0 * ∑ b ∈ G, C.chance b = ∑ b ∈ G, C.chance b * C.welfare lu s0 b := by
        rw [mean, div_mul_cancel₀ _ hP.ne']
      rw [← Finset.sum_mul] at hsum
      linarith
    exact Finset.sum_lt_sum (fun b _ => mul_le_mul_of_nonneg_left (min_le_right _ _) (C.chance_pos b).le)
      ⟨b2, hb2, mul_lt_mul_of_pos_left (by rw [min_eq_left hlt2.le]; exact hlt2) (C.chance_pos b2)⟩
  exact superior_of_groupState hout hGle ⟨fun x => min x (mean C G lu s0), chooser_min _, s0, hlt0⟩

theorem unequal_not_justified {G : Finset W.Being} {lu le : C.Law} (hle : le ∈ C.feasible)
    (hin : ∀ s b, b ∈ G → C.welfare le s b = mean C G lu s)
    (hout : ∀ s b, b ∉ G → C.welfare le s b = C.welfare lu s b)
    (hne : ∃ s, ∃ b ∈ G, C.welfare lu s b ≠ mean C G lu s) : ¬ C.Justified lu := fun h =>
  h.2 le hle (equalize_superior hin hout hne)

end Insurance

section Tax

theorem effort_best (t a e : ℝ) :
    (1 - t) * a * e - e ^ 2 / 2 ≤ (1 - t) * a * ((1 - t) * a) - ((1 - t) * a) ^ 2 / 2 ∧
    (1 - t) * a * ((1 - t) * a) - ((1 - t) * a) ^ 2 / 2 = (1 - t) ^ 2 * a ^ 2 / 2 :=
  ⟨by nlinarith [sq_nonneg (e - (1 - t) * a)], by ring⟩

variable {ι : Type*} [Fintype ι]

noncomputable def avg (x : ι → ℝ) : ℝ := (∑ i, x i) / Fintype.card ι

noncomputable def taxWelfare (x : ι → ℝ) (t : ℝ) (i : ι) : ℝ := (1 - t) ^ 2 * x i / 2 + t * (1 - t) * avg x

theorem budget_balanced [Nonempty ι] (t : ℝ) (a : ι → ℝ) :
    ∑ i, t * a i * ((1 - t) * a i) = Fintype.card ι * (t * (1 - t) * avg (fun i => a i ^ 2)) := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have e : (Fintype.card ι : ℝ) * (t * (1 - t) * avg (fun i => a i ^ 2)) = t * (1 - t) * ∑ i, a i ^ 2 := by
    unfold avg
    field_simp
  rw [e, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem laffer (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (hX : 0 < avg x) {t : ℝ} (ht : 1 / 2 < t) (ht1 : t ≤ 1)
    (i : ι) : taxWelfare x t i < taxWelfare x (1 / 2) i := by
  unfold taxWelfare
  have h1 : (1 - t) ^ 2 ≤ (1 - 1 / 2) ^ 2 := by nlinarith
  have h2 : t * (1 - t) < 1 / 2 * (1 - 1 / 2) := by nlinarith [sq_pos_of_pos (sub_pos.2 ht)]
  nlinarith [mul_le_mul_of_nonneg_right h1 (hx i), mul_lt_mul_of_pos_right h2 hX]

noncomputable def tstar (X m : ℝ) : ℝ := (X - m) / (2 * X - m)

theorem maximin_interior (x : ι → ℝ) {i0 : ι} (hmin : ∀ i, x i0 ≤ x i) (h0 : 0 ≤ x i0) (hlt : x i0 < avg x) :
    0 < tstar (avg x) (x i0) ∧ tstar (avg x) (x i0) ≤ 1 / 2 ∧ (0 < x i0 → tstar (avg x) (x i0) < 1 / 2) ∧
    (∀ t i, taxWelfare x t i0 ≤ taxWelfare x t i) ∧
    (∀ t, t ≠ tstar (avg x) (x i0) → taxWelfare x t i0 < taxWelfare x (tstar (avg x) (x i0)) i0) := by
  set X := avg x with hXdef
  set m := x i0 with hm
  have hD : 0 < 2 * X - m := by linarith
  have hts : X - m = (2 * X - m) * tstar X m := by
    unfold tstar
    rw [mul_div_assoc', eq_div_iff hD.ne']
    ring
  refine ⟨div_pos (by linarith) hD, ?_, fun hm0 => ?_, fun t i => ?_, fun t ht => ?_⟩
  · unfold tstar; rw [div_le_iff₀ hD]; linarith
  · unfold tstar; rw [div_lt_iff₀ hD]; linarith
  · unfold taxWelfare
    nlinarith [mul_le_mul_of_nonneg_left (hmin i) (sq_nonneg (1 - t))]
  · have key : taxWelfare x (tstar X m) i0 - taxWelfare x t i0 = (2 * X - m) / 2 * (t - tstar X m) ^ 2 := by
      unfold taxWelfare
      rw [← hXdef, ← hm]
      linear_combination (tstar X m - t) * hts
    have : 0 < (t - tstar X m) ^ 2 := by
      have : t - tstar X m ≠ 0 := sub_ne_zero.2 ht
      positivity
    nlinarith [mul_pos (by linarith : (0 : ℝ) < (2 * X - m) / 2) this]

theorem utilitarian_corner [Nonempty ι] (x : ι → ℝ) (hX : 0 < avg x) {t : ℝ} (ht : t ≠ 0) :
    ∑ i, taxWelfare x t i < ∑ i, taxWelfare x 0 i := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hsum : ∀ t, ∑ i, taxWelfare x t i = Fintype.card ι * avg x * (1 - t ^ 2) / 2 := by
    intro t
    have hx : ∑ i, x i = Fintype.card ι * avg x := by
      unfold avg; field_simp
    simp only [taxWelfare, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.sum_div, ← Finset.mul_sum, hx]
    ring
  rw [hsum, hsum]
  have : 0 < t ^ 2 := by positivity
  nlinarith [mul_pos (mul_pos hn hX) this]

theorem choosers_disagree_on_net [Nonempty ι] (x : ι → ℝ) {i0 : ι} (hmin : ∀ i, x i0 ≤ x i) (h0 : 0 ≤ x i0)
    (hlt : x i0 < avg x) :
    ∑ i, taxWelfare x (tstar (avg x) (x i0)) i < ∑ i, taxWelfare x 0 i ∧
      taxWelfare x 0 i0 < taxWelfare x (tstar (avg x) (x i0)) i0 := by
  obtain ⟨hpos, -, -, -, hmax⟩ := maximin_interior x hmin h0 hlt
  exact ⟨utilitarian_corner x (by linarith) hpos.ne', hmax 0 hpos.ne⟩

noncomputable def u2 (xL xH x : ℝ) : ℝ → ℝ := fun t => x / 2 + ((xL + xH) / 2 - x) * t + (x / 2 - (xL + xH) / 2) * t ^ 2

theorem u2_eq (xL xH x t : ℝ) : u2 xL xH x t = (1 - t) ^ 2 * x / 2 + t * (1 - t) * ((xL + xH) / 2) := by
  unfold u2; ring

theorem u2_hasDerivAt (xL xH x : ℝ) : HasDerivAt (u2 xL xH x) ((xL + xH) / 2 - x) 0 := by
  unfold u2
  exact ((((hasDerivAt_id' (0 : ℝ)).const_mul ((xL + xH) / 2 - x)).const_add (x / 2)).add
    ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (x / 2 - (xL + xH) / 2))).congr_deriv (by simp)

theorem smooth_chooser_wants_net {φ : ℝ → ℝ} {xL xH d₁ d₂ : ℝ} (hx : xL < xH)
    (h1 : HasDerivAt φ d₁ (xL / 2)) (h2 : HasDerivAt φ d₂ (xH / 2)) (hd : d₂ < d₁) :
    ∃ t, 0 < t ∧ t < 1 / 2 ∧
      φ (u2 xL xH xL 0) + φ (u2 xL xH xH 0) < φ (u2 xL xH xL t) + φ (u2 xL xH xH t) := by
  have e1 : u2 xL xH xL 0 = xL / 2 := by simp [u2]
  have e2 : u2 xL xH xH 0 = xH / 2 := by simp [u2]
  have hL : HasDerivAt (fun t => φ (u2 xL xH xL t)) (d₁ * ((xL + xH) / 2 - xL)) 0 :=
    (e1 ▸ h1 : HasDerivAt φ d₁ (u2 xL xH xL 0)).comp 0 (u2_hasDerivAt xL xH xL)
  have hH : HasDerivAt (fun t => φ (u2 xL xH xH t)) (d₂ * ((xL + xH) / 2 - xH)) 0 :=
    (e2 ▸ h2 : HasDerivAt φ d₂ (u2 xL xH xH 0)).comp 0 (u2_hasDerivAt xL xH xH)
  have hV := hL.add hH
  have hpos : 0 < d₁ * ((xL + xH) / 2 - xL) + d₂ * ((xL + xH) / 2 - xH) := by
    nlinarith [mul_pos (sub_pos.2 hd) (sub_pos.2 hx)]
  have ev1 := hV.tendsto_slope_zero_right.eventually (lt_mem_nhds hpos)
  have ev2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo 0 (1 / 2) := Ioo_mem_nhdsGT (by norm_num)
  obtain ⟨t, ht1, ht2⟩ := (ev1.and ev2).exists
  simp only [zero_add, smul_eq_mul] at ht1
  refine ⟨t, ht2.1, ht2.2, ?_⟩
  have := mul_pos ht2.1 ht1
  rw [← mul_assoc, mul_inv_cancel₀ ht2.1.ne', one_mul] at this
  simp only [Pi.add_apply] at this
  linarith

variable {W : World} {C : Contract W}

theorem laffer_not_justified {G : Finset W.Being} (hG : G.Nonempty) [Nonempty C.State] {tax : ℝ → C.Law}
    {pos : W.Being → ι} {x : ι → ℝ} (hin : ∀ t s b, b ∈ G → C.welfare (tax t) s b = taxWelfare x t (pos b))
    (hout : ∀ t t' s b, b ∉ G → C.welfare (tax t) s b = C.welfare (tax t') s b)
    (hfeas : tax (1 / 2) ∈ C.feasible) (hx : ∀ i, 0 ≤ x i) (hX : 0 < avg x) {t : ℝ} (ht : 1 / 2 < t)
    (ht1 : t ≤ 1) : ¬ C.Justified (tax t) := by
  intro h
  refine h.efficient ⟨tax (1 / 2), hfeas, fun s b => ?_, ?_⟩
  · by_cases hb : b ∈ G
    · rw [hin _ _ _ hb, hin _ _ _ hb]
      exact (laffer x hx hX ht ht1 (pos b)).le
    · rw [hout t (1 / 2) s b hb]
  · obtain ⟨s0⟩ := ‹Nonempty C.State›
    obtain ⟨b, hb⟩ := hG
    exact ⟨s0, b, by rw [hin _ _ _ hb, hin _ _ _ hb]; exact laffer x hx hX ht ht1 (pos b)⟩

end Tax

section Core5

variable {W : World} {C : Contract W}

theorem not_justified_of_deadweight_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {l l' : C.Law}
    {S S' : ℝ} (hS : Contract.SharesGain C G l l') (hlt : S < S')
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hacc : ∀ s, Contract.total C G l s - S = Contract.total C G l' s - S') : ¬ C.Justified l := by
  obtain ⟨s⟩ := ‹Nonempty C.State›
  exact hS.not_justified hout ⟨s, by linarith [hacc s]⟩

theorem not_justified_of_deadweight [Nonempty C.State] {G : Finset W.Being} (hTr : Contract.Transfers C G)
    {l l' : C.Law} {S S' : ℝ} (hlt : S < S') (hl' : l' ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hacc : ∀ s, Contract.total C G l s - S = Contract.total C G l' s - S') : ¬ C.Justified l :=
  not_justified_of_deadweight_of_sharesGain (hTr.sharesGain hl' fun s => by linarith [hacc s]) hlt hout hacc

theorem wedge_loss {f : ℝ → ℝ} {x xo q q₀ d : ℝ} (hx : ∀ x', f x' - q * x' ≤ f x - q * x)
    (hd : HasDerivAt f d x) (hxo : ∀ x', x' ≠ xo → f x' - q₀ * x' < f xo - q₀ * xo) (hq : q ≠ q₀) :
    f x - q₀ * x < f xo - q₀ * xo := by
  have h1 : d - q = 0 :=
    (isLocalMax_of_forall (f := fun x' => f x' - q * x') hx).hasDerivAt_eq_zero
      (hd.sub ((hasDerivAt_id' x).const_mul q) |>.congr_deriv (by ring))
  refine hxo x fun he => hq ?_
  subst he
  have hmax : ∀ x', f x' - q₀ * x' ≤ f x - q₀ * x := fun x' => by
    rcases eq_or_ne x' x with rfl | hne
    · exact le_rfl
    · exact (hxo x' hne).le
  have h2 : d - q₀ = 0 :=
    (isLocalMax_of_forall (f := fun x' => f x' - q₀ * x') hmax).hasDerivAt_eq_zero
      (hd.sub ((hasDerivAt_id' x).const_mul q₀) |>.congr_deriv (by ring))
  linarith

theorem not_justified_of_wedge_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {f : ℝ → ℝ}
    {x xo q q₀ d : ℝ} (hx : ∀ x', f x' - q * x' ≤ f x - q * x) (hd : HasDerivAt f d x)
    (hxo : ∀ x', x' ≠ xo → f x' - q₀ * x' < f xo - q₀ * xo) (hq : q ≠ q₀) {l l' : C.Law}
    (hS : Contract.SharesGain C G l l') (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hacc : ∀ s, Contract.total C G l s - (f x - q₀ * x) = Contract.total C G l' s - (f xo - q₀ * xo)) :
    ¬ C.Justified l :=
  not_justified_of_deadweight_of_sharesGain hS (wedge_loss hx hd hxo hq) hout hacc

theorem not_justified_of_wedge [Nonempty C.State] {G : Finset W.Being} (hTr : Contract.Transfers C G) {f : ℝ → ℝ}
    {x xo q q₀ d : ℝ} (hx : ∀ x', f x' - q * x' ≤ f x - q * x) (hd : HasDerivAt f d x)
    (hxo : ∀ x', x' ≠ xo → f x' - q₀ * x' < f xo - q₀ * xo) (hq : q ≠ q₀) {l l' : C.Law} (hl' : l' ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hacc : ∀ s, Contract.total C G l s - (f x - q₀ * x) = Contract.total C G l' s - (f xo - q₀ * xo)) : ¬ C.Justified l :=
  not_justified_of_wedge_of_sharesGain hx hd hxo hq
    (hTr.sharesGain hl' fun s => by linarith [hacc s, wedge_loss hx hd hxo hq]) hout hacc

theorem mean_of_common {G : Finset W.Being} {l : C.Law} {v : C.State → ℝ} (hG : G.Nonempty)
    (h : ∀ s, ∀ b ∈ G, C.welfare l s b = v s) (s : C.State) : mean C G l s = v s := by
  unfold mean
  have hpos : 0 < ∑ b ∈ G, C.chance b := Finset.sum_pos (fun b _ => C.chance_pos b) hG
  have e : ∑ b ∈ G, C.chance b * C.welfare l s b = (∑ b ∈ G, C.chance b) * v s := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun b hb => by rw [h s b hb]
  rw [e, mul_div_cancel_left₀ _ hpos.ne']

theorem pool_useless {G : Finset W.Being} {l lM : C.Law} {v : C.State → ℝ} (hG : G.Nonempty)
    (h : ∀ s, ∀ b ∈ G, C.welfare l s b = v s)
    (hM : ∀ s, ∀ b ∈ G, C.welfare lM s b = mean C G l s)
    (hout : ∀ s b, b ∉ G → C.welfare lM s b = C.welfare l s b) :
    (∀ s b, C.welfare lM s b = C.welfare l s b) ∧ ¬ C.Superior lM l ∧ ¬ C.Superior l lM := by
  have heq : ∀ s b, C.welfare lM s b = C.welfare l s b := by
    intro s b
    by_cases hb : b ∈ G
    · rw [hM s b hb, mean_of_common hG h s, h s b hb]
    · exact hout s b hb
  exact ⟨heq, Contract.not_superior_of_le fun s b => (heq s b).le,
    Contract.not_superior_of_le fun s b => (heq s b).ge⟩

end Core5

namespace Models

open Worlds.Gen3 (B3 genM world upto_univ)

def badM (s : Fin 2) (b : B3) : Prop := (s = 0 ∧ b ≠ 2) ∨ (s = 1 ∧ b = 2)

noncomputable abbrev econ (L : Type) (F : Set L) (w : L → Fin 2 → B3 → ℝ)
    (hw : ∀ l s b, -100 ≤ w l s b ∧ w l s b ≤ 200) (act : L → Fin 2 → B3 → ℝ)
    (pay : L → Fin 2 → B3 → ℝ → ℝ) (hpay : ∀ l s b, pay l s b (act l s b) = w l s b)
    (hbr : ∀ l s b a, pay l s b a ≤ pay l s b (act l s b)) : Contract world where
  Law := L
  feasible := F
  State := Fin 2
  states := Finset.univ
  mem_states := Finset.mem_univ
  prob _ := 1
  prob_pos _ := one_pos
  bad := badM
  bad_actor := fun _ _ _ => trivial
  some_bad := fun s => by
    fin_cases s
    · exact ⟨0, Or.inl ⟨rfl, by decide⟩⟩
    · exact ⟨2, Or.inr ⟨rfl, rfl⟩⟩
  some_good := fun s => by
    fin_cases s
    · exact ⟨2, trivial, by unfold badM; decide⟩
    · exact ⟨0, trivial, by unfold badM; decide⟩
  bad_possible := fun b _ => by
    fin_cases b
    · exact ⟨⟨0, by unfold badM; decide⟩, ⟨1, by unfold badM; decide⟩⟩
    · exact ⟨⟨0, by unfold badM; decide⟩, ⟨1, by unfold badM; decide⟩⟩
    · exact ⟨⟨1, by unfold badM; decide⟩, ⟨0, by unfold badM; decide⟩⟩
  chance _ := 1
  chance_pos _ := one_pos
  standing _ := 1
  standing_split := fun L => by
    simp
  copies_equal := fun _ _ _ => rfl
  persons_equal := fun _ _ _ _ => rfl
  animal_lower := fun _ _ h _ => by apply le_of_lt; cases h
  welfare := w
  suffering _ _ _ := 0
  share l s b := w l s b + 100
  good _ x _ := x - 100
  env _ _ _ _ := 0
  use _ _ _ _ := 1000
  regen _ x := x + 1000
  suffering_nonneg := fun _ _ _ => le_rfl
  suffering_sentient := fun _ _ _ _ => rfl
  consents _ _ _ := False
  consents_party := fun _ _ _ h => h.elim
  welfare_eq := fun _ _ _ => by ring
  good_mono_share := fun _ _ _ _ h => sub_le_sub_right h _
  good_mono_env := fun _ _ => monotone_const
  use_nonneg := fun _ _ _ _ => by norm_num
  env_nonneg := fun _ _ _ _ => le_rfl
  env_step := fun _ _ _ _ => by ring
  regen_mono := fun _ a b h => by show a + 1000 ≤ b + 1000; linarith
  share_nonneg := fun l s b => by linarith [(hw l s b).1]
  budget := fun l s _ _ g _ => by
    have h1 : ∑ b ∈ g, (w l s b + 100) ≤ ∑ b ∈ g, (300 : ℝ) :=
      Finset.sum_le_sum fun b _ => by linarith [(hw l s b).2]
    have h2 : (g.card : ℝ) ≤ 3 := by
      have := Finset.card_le_univ g
      simp at this
      exact_mod_cast this
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    show ∑ b ∈ g, (w l s b + 100) ≤ 1000
    linarith
  Action := ℝ
  act := act
  payoffIf := pay
  malice _ _ _ := 0
  malice_nonneg := fun _ _ _ => le_rfl
  malice_good := fun _ _ _ _ => rfl
  payoff_act := fun l s b => by rw [hpay, add_zero]
  selfish _ _ := True
  self_interest := fun l s b _ _ a => hbr l s b a
  mostly_selfish := fun _ _ => by simp
  holds _ _ _ := True
  free _ _ _ := True
  Measure := Unit
  inForce _ _ := False
  without l _ := l
  without_feasible := fun _ _ _ h => h.elim
  Office := Unit
  Act := Unit
  coercive _ := False
  checks _ _ _ := True
  needs _ _ := Set.univ
  power _ _ _ _ := 0
  power_nonneg := fun _ _ _ _ => le_rfl
  power_total := fun _ _ _ _ => by simp
  Level := Unit
  Task := Unit
  smaller _ _ := False
  scope _ := Set.univ
  affected _ := Set.univ
  able _ _ := True
  assigned _ _ := ()
  smaller_scope := fun _ _ h => h.elim
  smaller_irrefl := fun _ h => h
  able_scope := fun _ _ _ => subset_rfl

theorem econ_value {L : Type} {F : Set L} {w : L → Fin 2 → B3 → ℝ} {hw : ∀ l s b, -100 ≤ w l s b ∧ w l s b ≤ 200}
    {act : L → Fin 2 → B3 → ℝ} {pay : L → Fin 2 → B3 → ℝ → ℝ} {hpay : ∀ l s b, pay l s b (act l s b) = w l s b}
    {hbr : ∀ l s b a, pay l s b a ≤ pay l s b (act l s b)} {T : ℕ} (hT : 1 ≤ T) (φ : ℝ → ℝ) (l : L) :
    (econ L F w hw act pay hpay hbr).value T φ l = ∑ s : Fin 2, ∑ b : B3, φ (w l s b) := by
  simp only [Contract.value, upto_univ hT]
  simp

abbrev Split := {p : ℝ × ℝ // -100 ≤ p.1 ∧ p.1 ≤ 200 ∧ -100 ≤ p.2 ∧ p.2 ≤ 200}

def wA (p : Split) (_ : Fin 2) (b : B3) : ℝ := if b = 0 then p.1.1 else if b = 1 then p.1.2 else 0

theorem wA_bounds (p : Split) (s : Fin 2) (b : B3) : -100 ≤ wA p s b ∧ wA p s b ≤ 200 := by
  rcases p with ⟨⟨x, y⟩, h1, h2, h3, h4⟩
  unfold wA
  split_ifs
  · exact ⟨h1, h2⟩
  · exact ⟨h3, h4⟩
  · norm_num

noncomputable def πc (c q : ℝ) : ℝ := 2 * q - q ^ 2 / 2 + c

open Classical in

noncomputable def actA (x0 : ℝ × ℝ) (p : Split) (_ : Fin 2) (b : B3) : ℝ := if p.1 = x0 ∧ b = 0 then 2 else 0

open Classical in

noncomputable def payA (x0 : ℝ × ℝ) (c : ℝ) (p : Split) (s : Fin 2) (b : B3) (a : ℝ) : ℝ :=
  if p.1 = x0 ∧ b = 0 then πc c a else wA p s b

theorem payA_act (c d : ℝ) (p : Split) (s : Fin 2) (b : B3) :
    payA (2 + c, d) c p s b (actA (2 + c, d) p s b) = wA p s b := by
  unfold payA actA
  split_ifs with h
  · obtain ⟨h1, rfl⟩ := h
    simp only [wA, h1, ↓reduceIte, πc]
    ring
  · rfl

theorem payA_best (c d : ℝ) (p : Split) (s : Fin 2) (b : B3) (a : ℝ) :
    payA (2 + c, d) c p s b a ≤ payA (2 + c, d) c p s b (actA (2 + c, d) p s b) := by
  unfold payA actA
  split_ifs
  · unfold πc
    nlinarith [sq_nonneg (a - 2)]
  · exact le_rfl

noncomputable abbrev extC (F : Set Split) (c d : ℝ) : Contract world :=
  econ Split F wA wA_bounds (actA (2 + c, d)) (payA (2 + c, d) c) (payA_act c d) (payA_best c d)

theorem extC_value (F : Set Split) (c d : ℝ) {T : ℕ} (hT : 1 ≤ T) (φ : ℝ → ℝ) (p : Split) :
    (extC F c d).value T φ p = 2 * (φ p.1.1 + φ p.1.2 + φ 0) := by
  rw [econ_value hT]
  simp [Fin.sum_univ_three, wA]
  ring

theorem extC_total (F : Set Split) (c d : ℝ) (p : Split) (s : (extC F c d).State) :
    total (extC F c d) {0, 1} p s = p.1.1 + p.1.2 := by
  simp [total, wA]

noncomputable def FA : Set Split := {p | p.1.1 + p.1.2 ≤ 1 / 2}

noncomputable def lfA : Split := ⟨(2, -2), by norm_num⟩

noncomputable def lpA : Split := ⟨(1 / 2, 0), by norm_num⟩

noncomputable def eqA : Split := ⟨(1 / 4, 1 / 4), by norm_num⟩

theorem modelA_externality :
    Externality (extC FA 0 (-2)) {0, 1} lfA lpA 0 id (πc 0) id 0 1 where
  actor := trivial
  level := Function.surjective_id
  payoff := fun s a => by simp [payA, lfA]
  market := fun s => by
    rw [extC_total]
    simp [actA, lfA, πc]
    norm_num
  pigou := fun s => by
    rw [extC_total]
    simp [lpA, πc]
    norm_num
  outside := fun s c hc => by
    fin_cases c <;> simp_all [wA]
  efficient := fun q => by
    simp only [πc, id]
    nlinarith [sq_nonneg (q - 1)]
  smooth_payoff := by
    unfold πc
    fun_prop
  smooth_harm := differentiable_id
  harm := fun q => by simp

theorem modelA_TU : TU (extC FA 0 (-2)) {0, 1} := by
  intro p hp p' hp' hge
  have hd := hge 0
  rw [extC_total, extC_total] at hd
  obtain ⟨⟨x, y⟩, h1, h2, h3, h4⟩ := p
  obtain ⟨⟨x', y'⟩, h1', h2', h3', h4'⟩ := p'
  have hp2 : x' + y' ≤ 1 / 2 := hp'
  simp only at hd h1 h2 h3 h4 h1' h2' h3' h4'
  refine ⟨⟨(x + (x' + y' - (x + y)) / 2, y + (x' + y' - (x + y)) / 2),
    ⟨by linarith, by linarith, by linarith, by linarith⟩⟩,
    show (x + (x' + y' - (x + y)) / 2) + (y + (x' + y' - (x + y)) / 2) ≤ 1 / 2 by linarith, fun s b => ?_⟩
  rw [extC_total, extC_total]
  fin_cases b <;> simp [wA]

theorem modelA_laissezFaire_not_justified : ¬ (extC FA 0 (-2)).Justified lfA :=
  Externality.not_justified modelA_externality modelA_TU (show (1 / 2 : ℝ) + 0 ≤ 1 / 2 by norm_num)

theorem min_sum_lt {x y : ℝ} (hxy : x + y ≤ 1 / 2) (hne : (x, y) ≠ (1 / 4, 1 / 4)) :
    min x (1 / 4) + min y (1 / 4) < 1 / 2 := by
  rcases lt_or_ge x (1 / 4) with hx | hx
  · have := min_le_right y (1 / 4)
    rw [min_eq_left hx.le]
    linarith
  · rcases lt_or_ge y (1 / 4) with hy | hy
    · have := min_le_right x (1 / 4)
      rw [min_eq_left hy.le]
      linarith
    · exfalso
      apply hne
      ext <;> simp <;> linarith

theorem modelA_equal_justified : (extC FA 0 (-2)).Justified eqA := by
  refine ⟨show (1 / 4 : ℝ) + 1 / 4 ≤ 1 / 2 by norm_num, fun p' hp' => ?_⟩
  by_cases h : p' = eqA
  · subst h
    exact superior_irrefl _
  refine not_superior_of_lt (chooser_min (1 / 4)) (Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩)
  rw [extC_value _ _ _ hT, extC_value _ _ _ hT]
  have hne : (p'.1.1, p'.1.2) ≠ (1 / 4, 1 / 4) := fun he => h (Subtype.ext (by simpa [eqA] using he))
  have := min_sum_lt (show p'.1.1 + p'.1.2 ≤ 1 / 2 from hp') hne
  simp only [eqA, min_self]
  norm_num
  linarith

theorem modelA_unequal_not_justified : ¬ (extC FA 0 (-2)).Justified lpA := by
  refine unequal_not_justified (G := {0, 1}) (le := eqA) (show (1 / 4 : ℝ) + 1 / 4 ≤ 1 / 2 by norm_num)
    (fun s b hb => ?_) (fun s b hb => ?_) ⟨0, 0, by simp, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl <;> simp [mean, wA, eqA, lpA] <;> norm_num
  · fin_cases b <;> simp_all [wA]
  · simp [mean, wA, lpA]
    norm_num

noncomputable def lfB : Split := ⟨(-1, 1), by norm_num⟩

noncomputable def lpB : Split := ⟨(-5 / 2, 3), by norm_num⟩

noncomputable def FB : Set Split := {lfB, lpB}

theorem modelB_externality :
    Externality (extC FB (-3) 1) {0, 1} lfB lpB 0 id (πc (-3)) id 3 1 where
  actor := trivial
  level := Function.surjective_id
  payoff := fun s a => by
    simp [payA, lfB]
    norm_num
  market := fun s => by
    rw [extC_total]
    simp [actA, lfB, πc]
    norm_num
  pigou := fun s => by
    rw [extC_total]
    simp [lpB, πc]
    norm_num
  outside := fun s c hc => by
    fin_cases c <;> simp_all [wA]
  efficient := fun q => by
    simp only [πc, id]
    nlinarith [sq_nonneg (q - 1)]
  smooth_payoff := by
    unfold πc
    fun_prop
  smooth_harm := differentiable_id
  harm := fun q => by simp

theorem modelB_justified : (extC FB (-3) 1).Justified lfB ∧
    total (extC FB (-3) 1) {0, 1} lfB 0 < total (extC FB (-3) 1) {0, 1} lpB 0 := by
  refine ⟨⟨Or.inl rfl, fun p' hp' => ?_⟩, ?_⟩
  · simp only [FB, Set.mem_insert_iff, Set.mem_singleton_iff] at hp'
    rcases hp' with rfl | rfl
    · exact superior_irrefl _
    · refine not_superior_of_lt (chooser_min (-1)) (Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩)
      rw [extC_value _ _ _ hT, extC_value _ _ _ hT]
      simp only [lfB, lpB, min_def]
      norm_num
  · rw [extC_total, extC_total]
    simp [lfB, lpB]
    norm_num

theorem modelB_not_TU : ¬ TU (extC FB (-3) 1) {0, 1} := fun hTU =>
  Externality.not_justified modelB_externality hTU (Or.inr rfl) modelB_justified.1

def wR (f g : Fin 2 → ℝ) (l : Bool) (s : Fin 2) (b : B3) : ℝ := if b = 1 then (if l then g s else f s) else 0

theorem wR_bounds {f g : Fin 2 → ℝ} (hf : ∀ s, -100 ≤ f s ∧ f s ≤ 200) (hg : ∀ s, -100 ≤ g s ∧ g s ≤ 200)
    (l : Bool) (s : Fin 2) (b : B3) : -100 ≤ wR f g l s b ∧ wR f g l s b ≤ 200 := by
  unfold wR
  split_ifs
  · exact hg s
  · exact hf s
  · norm_num

noncomputable abbrev regC (f g : Fin 2 → ℝ) (hf : ∀ s, -100 ≤ f s ∧ f s ≤ 200)
    (hg : ∀ s, -100 ≤ g s ∧ g s ≤ 200) : Contract world :=
  econ Bool Set.univ (wR f g) (wR_bounds hf hg) (fun _ _ _ => 0) (fun l s b _ => wR f g l s b)
    (fun _ _ _ => rfl) (fun _ _ _ _ => le_rfl)

theorem regC_value {f g : Fin 2 → ℝ} {hf : ∀ s, -100 ≤ f s ∧ f s ≤ 200} {hg : ∀ s, -100 ≤ g s ∧ g s ≤ 200}
    {T : ℕ} (hT : 1 ≤ T) (φ : ℝ → ℝ) (l : Bool) :
    (regC f g hf hg).value T φ l = 4 * φ 0 + (φ (wR f g l 0 1) + φ (wR f g l 1 1)) := by
  rw [econ_value hT]
  simp [Fin.sum_univ_two, Fin.sum_univ_three, wR]
  ring

noncomputable def fC : Fin 2 → ℝ := fun _ => 0

noncomputable def gC : Fin 2 → ℝ := fun s => if s = 0 then 2 else -1

theorem fC_bounds : ∀ s, -100 ≤ fC s ∧ fC s ≤ 200 := fun s => by norm_num [fC]
theorem gC_bounds : ∀ s, -100 ≤ gC s ∧ gC s ≤ 200 := fun s => by
  unfold gC; split_ifs <;> norm_num

noncomputable abbrev bandC : Contract world := regC fC gC fC_bounds gC_bounds

theorem bandC_regulation : Regulation bandC {1} false true (fun _ => 0) 0 gC where
  market := fun s b hb => by
    rw [Finset.mem_singleton] at hb
    subst hb
    simp [wR, fC]
  regulated := fun s b hb => by
    rw [Finset.mem_singleton] at hb
    subst hb
    simp [wR]
  outside := fun s b hb => by
    rw [Finset.mem_singleton] at hb
    simp [wR, hb]

theorem bandC_capture : (∀ s, gC s ≤ 2) ∧ (∀ s, bandC.bad s 2 → gC s < 2) ∧ (0 : ℝ) < 2 := by
  refine ⟨fun s => ?_, fun s hs => ?_, by norm_num⟩
  · unfold gC; split_ifs <;> norm_num
  · fin_cases s
    · exact absurd hs (by simp [badM])
    · norm_num [gC]

theorem band_both_justified : bandC.Justified false ∧ bandC.Justified true := by
  refine ⟨⟨Set.mem_univ _, fun p' _ => ?_⟩, ⟨Set.mem_univ _, fun p' _ => ?_⟩⟩
  · cases p'
    · exact superior_irrefl _
    · refine not_superior_of_lt (chooser_min 0) (Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩)
      rw [regC_value hT, regC_value hT]
      simp [wR, fC, gC]
  · cases p'
    · refine not_superior_of_lt chooser_id (Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩)
      rw [regC_value hT, regC_value hT]
      norm_num [wR, fC, gC]
    · exact superior_irrefl _

noncomputable def fD : Fin 2 → ℝ := fun s => if s = 0 then -3 else 2

noncomputable def gD : Fin 2 → ℝ := fun _ => -1

theorem fD_bounds : ∀ s, -100 ≤ fD s ∧ fD s ≤ 200 := fun s => by
  unfold fD; split_ifs <;> norm_num
theorem gD_bounds : ∀ s, -100 ≤ gD s ∧ gD s ≤ 200 := fun s => by norm_num [gD]

noncomputable abbrev riskyD : Contract world := regC fD gD fD_bounds gD_bounds

theorem risky_regulation_justified : riskyD.Justified true ∧ ∑ s, gD s < ∑ s, fD s := by
  refine ⟨⟨Set.mem_univ _, fun p' _ => ?_⟩, ?_⟩
  · cases p'
    · refine not_superior_of_lt (chooser_min (-1)) (Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩)
      rw [regC_value hT, regC_value hT]
      simp only [wR, fD, gD, min_def]
      norm_num
    · exact superior_irrefl _
  · simp [fD, gD, Fin.sum_univ_two]
    norm_num

theorem tax_example : avg (![1, 3] : Fin 2 → ℝ) = 2 ∧ tstar 2 1 = 1 / 3 ∧ 0 < tstar 2 1 ∧ tstar 2 1 < 1 / 2 := by
  refine ⟨by simp [avg, Fin.sum_univ_two]; norm_num, ?_, ?_, ?_⟩ <;> simp [tstar] <;> norm_num

noncomputable abbrev econ3 (L : Type) (F : Set L) (w : L → Fin 3 → B3 → ℝ)
    (hw : ∀ l s b, -100 ≤ w l s b ∧ w l s b ≤ 200) (act : L → Fin 3 → B3 → ℝ)
    (pay : L → Fin 3 → B3 → ℝ → ℝ) (hpay : ∀ l s b, pay l s b (act l s b) = w l s b)
    (hbr : ∀ l s b a, pay l s b a ≤ pay l s b (act l s b)) : Contract world where
  Law := L
  feasible := F
  State := Fin 3
  states := Finset.univ
  mem_states := Finset.mem_univ
  prob _ := 1
  prob_pos _ := one_pos
  bad := Worlds.oneBad 3
  bad_actor := fun _ _ _ => trivial
  some_bad := Worlds.oneBad_some_bad
  some_good := fun s => (Worlds.oneBad_some_good (by norm_num) s).imp fun _ hb => ⟨trivial, hb⟩
  bad_possible := fun b _ => Worlds.oneBad_possible (by norm_num) b
  chance _ := 1
  chance_pos _ := one_pos
  standing _ := 1
  standing_split := fun L => by
    simp
  copies_equal := fun _ _ _ => rfl
  persons_equal := fun _ _ _ _ => rfl
  animal_lower := fun _ _ h _ => by apply le_of_lt; cases h
  welfare := w
  suffering _ _ _ := 0
  share l s b := w l s b + 100
  good _ x _ := x - 100
  env _ _ _ _ := 0
  use _ _ _ _ := 1000
  regen _ x := x + 1000
  suffering_nonneg := fun _ _ _ => le_rfl
  suffering_sentient := fun _ _ _ _ => rfl
  consents _ _ _ := False
  consents_party := fun _ _ _ h => h.elim
  welfare_eq := fun _ _ _ => by ring
  good_mono_share := fun _ _ _ _ h => sub_le_sub_right h _
  good_mono_env := fun _ _ => monotone_const
  use_nonneg := fun _ _ _ _ => by norm_num
  env_nonneg := fun _ _ _ _ => le_rfl
  env_step := fun _ _ _ _ => by ring
  regen_mono := fun _ a b h => by show a + 1000 ≤ b + 1000; linarith
  share_nonneg := fun l s b => by linarith [(hw l s b).1]
  budget := fun l s _ _ g _ => by
    have h1 : ∑ b ∈ g, (w l s b + 100) ≤ ∑ b ∈ g, (300 : ℝ) :=
      Finset.sum_le_sum fun b _ => by linarith [(hw l s b).2]
    have h2 : (g.card : ℝ) ≤ 3 := by
      have := Finset.card_le_univ g
      simp at this
      exact_mod_cast this
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    show ∑ b ∈ g, (w l s b + 100) ≤ 1000
    linarith
  Action := ℝ
  act := act
  payoffIf := pay
  malice _ _ _ := 0
  malice_nonneg := fun _ _ _ => le_rfl
  malice_good := fun _ _ _ _ => rfl
  payoff_act := fun l s b => by rw [hpay, add_zero]
  selfish _ _ := True
  self_interest := fun l s b _ _ a => hbr l s b a
  mostly_selfish := fun _ _ => by simp
  holds _ _ _ := True
  free _ _ _ := True
  Measure := Unit
  inForce _ _ := False
  without l _ := l
  without_feasible := fun _ _ _ h => h.elim
  Office := Unit
  Act := Unit
  coercive _ := False
  checks _ _ _ := True
  needs _ _ := Set.univ
  power _ _ _ _ := 0
  power_nonneg := fun _ _ _ _ => le_rfl
  power_total := fun _ _ _ _ => by simp
  Level := Unit
  Task := Unit
  smaller _ _ := False
  scope _ := Set.univ
  affected _ := Set.univ
  able _ _ := True
  assigned _ _ := ()
  smaller_scope := fun _ _ h => h.elim
  smaller_irrefl := fun _ h => h
  able_scope := fun _ _ _ => subset_rfl

theorem econ3_badMinority {L : Type} {F : Set L} {w : L → Fin 3 → B3 → ℝ}
    {hw : ∀ l s b, -100 ≤ w l s b ∧ w l s b ≤ 200} {act : L → Fin 3 → B3 → ℝ} {pay : L → Fin 3 → B3 → ℝ → ℝ}
    {hpay : ∀ l s b, pay l s b (act l s b) = w l s b} {hbr : ∀ l s b a, pay l s b a ≤ pay l s b (act l s b)} :
    BadMinority (econ3 L F w hw act pay hpay hbr) :=
  BadMinority.of_unique (fun b b' _ _ => Worlds.oneBad_chance_eq b b') (by simp) (fun _ => trivial) fun s => ⟨s, rfl, fun _ h => h⟩

theorem econ3_value {L : Type} {F : Set L} {w : L → Fin 3 → B3 → ℝ}
    {hw : ∀ l s b, -100 ≤ w l s b ∧ w l s b ≤ 200} {act : L → Fin 3 → B3 → ℝ} {pay : L → Fin 3 → B3 → ℝ → ℝ}
    {hpay : ∀ l s b, pay l s b (act l s b) = w l s b} {hbr : ∀ l s b a, pay l s b a ≤ pay l s b (act l s b)}
    {T : ℕ} (hT : 1 ≤ T) (φ : ℝ → ℝ) (l : L) :
    (econ3 L F w hw act pay hpay hbr).value T φ l = ∑ s : Fin 3, ∑ b : B3, φ (w l s b) := by
  simp only [Contract.value, upto_univ hT]
  simp

def wA3 (p : Split) (_ : Fin 3) (b : B3) : ℝ := if b = 0 then p.1.1 else if b = 1 then p.1.2 else 0

theorem wA3_bounds (p : Split) (s : Fin 3) (b : B3) : -100 ≤ wA3 p s b ∧ wA3 p s b ≤ 200 := by
  rcases p with ⟨⟨x, y⟩, h1, h2, h3, h4⟩
  unfold wA3
  split_ifs
  · exact ⟨h1, h2⟩
  · exact ⟨h3, h4⟩
  · norm_num

open Classical in

noncomputable def actA3 (x0 : ℝ × ℝ) (p : Split) (_ : Fin 3) (b : B3) : ℝ := if p.1 = x0 ∧ b = 0 then 2 else 0

open Classical in

noncomputable def payA3 (x0 : ℝ × ℝ) (c : ℝ) (p : Split) (s : Fin 3) (b : B3) (a : ℝ) : ℝ :=
  if p.1 = x0 ∧ b = 0 then πc c a else wA3 p s b

theorem payA3_act (c d : ℝ) (p : Split) (s : Fin 3) (b : B3) :
    payA3 (2 + c, d) c p s b (actA3 (2 + c, d) p s b) = wA3 p s b := by
  unfold payA3 actA3
  split_ifs with h
  · obtain ⟨h1, rfl⟩ := h
    simp only [wA3, h1, ↓reduceIte, πc]
    ring
  · rfl

theorem payA3_best (c d : ℝ) (p : Split) (s : Fin 3) (b : B3) (a : ℝ) :
    payA3 (2 + c, d) c p s b a ≤ payA3 (2 + c, d) c p s b (actA3 (2 + c, d) p s b) := by
  unfold payA3 actA3
  split_ifs
  · unfold πc
    nlinarith [sq_nonneg (a - 2)]
  · exact le_rfl

noncomputable abbrev extC3 (F : Set Split) (c d : ℝ) : Contract world :=
  econ3 Split F wA3 wA3_bounds (actA3 (2 + c, d)) (payA3 (2 + c, d) c) (payA3_act c d) (payA3_best c d)

theorem extC3_value (F : Set Split) (c d : ℝ) {T : ℕ} (hT : 1 ≤ T) (φ : ℝ → ℝ) (p : Split) :
    (extC3 F c d).value T φ p = 3 * (φ p.1.1 + φ p.1.2 + φ 0) := by
  rw [econ3_value hT]
  simp [Fin.sum_univ_three, wA3]
  ring

theorem extC3_total (F : Set Split) (c d : ℝ) (p : Split) (s : (extC3 F c d).State) :
    total (extC3 F c d) {0, 1} p s = p.1.1 + p.1.2 := by
  simp [total, wA3]

noncomputable def econ3_lift {L : Type} {F : Set L} {w : L → Fin 2 → B3 → ℝ}
    {hw : ∀ l s b, -100 ≤ w l s b ∧ w l s b ≤ 200} {act : L → Fin 2 → B3 → ℝ} {pay : L → Fin 2 → B3 → ℝ → ℝ}
    {hpay : ∀ l s b, pay l s b (act l s b) = w l s b} {hbr : ∀ l s b a, pay l s b a ≤ pay l s b (act l s b)}
    {w3 : L → Fin 3 → B3 → ℝ} {hw3 : ∀ l s b, -100 ≤ w3 l s b ∧ w3 l s b ≤ 200} {act3 : L → Fin 3 → B3 → ℝ}
    {pay3 : L → Fin 3 → B3 → ℝ → ℝ} {hpay3 : ∀ l s b, pay3 l s b (act3 l s b) = w3 l s b}
    {hbr3 : ∀ l s b a, pay3 l s b a ≤ pay3 l s b (act3 l s b)} (h2 : ∀ l b, w l 1 b = w l 0 b)
    (h3 : ∀ l s b, w3 l s b = w l 0 b) :
    General.Lift (econ L F w hw act pay hpay hbr) (econ3 L F w3 hw3 act3 pay3 hpay3 hbr3) :=
  General.Lift.ofAffine id Function.surjective_id (fun _ => Iff.rfl) (3 / 2) (by norm_num) (fun _ _ => 0)
    fun T φ l => by
      simp [Contract.value, Fin.sum_univ_two, h2, h3]
      ring

noncomputable def extC3_lift (F : Set Split) (c d : ℝ) : General.Lift (extC F c d) (extC3 F c d) :=
  econ3_lift (fun _ _ => rfl) fun _ _ _ => rfl

theorem modelA3_externality :
    Externality (extC3 FA 0 (-2)) {0, 1} lfA lpA 0 id (πc 0) id 0 1 where
  actor := trivial
  level := Function.surjective_id
  payoff := fun s a => by simp [payA3, lfA]
  market := fun s => by
    rw [extC3_total]
    simp [actA3, lfA, πc]
    norm_num
  pigou := fun s => by
    rw [extC3_total]
    simp [lpA, πc]
    norm_num
  outside := fun s c hc => by
    fin_cases c <;> simp_all [wA3]
  efficient := fun q => by
    simp only [πc, id]
    nlinarith [sq_nonneg (q - 1)]
  smooth_payoff := by
    unfold πc
    fun_prop
  smooth_harm := differentiable_id
  harm := fun q => by simp

theorem modelA3_TU : TU (extC3 FA 0 (-2)) {0, 1} := by
  intro p hp p' hp' hge
  have hd := hge 0
  rw [extC3_total, extC3_total] at hd
  obtain ⟨⟨x, y⟩, h1, h2, h3, h4⟩ := p
  obtain ⟨⟨x', y'⟩, h1', h2', h3', h4'⟩ := p'
  have hp2 : x' + y' ≤ 1 / 2 := hp'
  simp only at hd h1 h2 h3 h4 h1' h2' h3' h4'
  refine ⟨⟨(x + (x' + y' - (x + y)) / 2, y + (x' + y' - (x + y)) / 2),
    ⟨by linarith, by linarith, by linarith, by linarith⟩⟩,
    show (x + (x' + y' - (x + y)) / 2) + (y + (x' + y' - (x + y)) / 2) ≤ 1 / 2 by linarith, fun s b => ?_⟩
  rw [extC3_total, extC3_total]
  fin_cases b <;> simp [wA3]

theorem modelA3_laissezFaire_not_justified : ¬ (extC3 FA 0 (-2)).Justified lfA := fun h =>
  modelA_laissezFaire_not_justified (((extC3_lift FA 0 (-2)).justified_iff lfA).1 h)

theorem modelA3_equal_justified : (extC3 FA 0 (-2)).Justified eqA :=
  ((extC3_lift FA 0 (-2)).justified_iff eqA).2 modelA_equal_justified

theorem modelA3_unequal_not_justified : ¬ (extC3 FA 0 (-2)).Justified lpA := fun h =>
  modelA_unequal_not_justified (((extC3_lift FA 0 (-2)).justified_iff lpA).1 h)

theorem modelB3_externality :
    Externality (extC3 FB (-3) 1) {0, 1} lfB lpB 0 id (πc (-3)) id 3 1 where
  actor := trivial
  level := Function.surjective_id
  payoff := fun s a => by
    simp [payA3, lfB]
    norm_num
  market := fun s => by
    rw [extC3_total]
    simp [actA3, lfB, πc]
    norm_num
  pigou := fun s => by
    rw [extC3_total]
    simp [lpB, πc]
    norm_num
  outside := fun s c hc => by
    fin_cases c <;> simp_all [wA3]
  efficient := fun q => by
    simp only [πc, id]
    nlinarith [sq_nonneg (q - 1)]
  smooth_payoff := by
    unfold πc
    fun_prop
  smooth_harm := differentiable_id
  harm := fun q => by simp

theorem modelB3_justified : (extC3 FB (-3) 1).Justified lfB ∧
    total (extC3 FB (-3) 1) {0, 1} lfB 0 < total (extC3 FB (-3) 1) {0, 1} lpB 0 :=
  ⟨((extC3_lift FB (-3) 1).justified_iff lfB).2 modelB_justified.1, modelB_justified.2⟩

theorem modelB3_not_TU : ¬ TU (extC3 FB (-3) 1) {0, 1} := fun hTU =>
  Externality.not_justified modelB3_externality hTU (Or.inr rfl) modelB3_justified.1

def wR3 (f g : Fin 3 → ℝ) (l : Bool) (s : Fin 3) (b : B3) : ℝ := if b = 1 then (if l then g s else f s) else 0

theorem wR3_bounds {f g : Fin 3 → ℝ} (hf : ∀ s, -100 ≤ f s ∧ f s ≤ 200) (hg : ∀ s, -100 ≤ g s ∧ g s ≤ 200)
    (l : Bool) (s : Fin 3) (b : B3) : -100 ≤ wR3 f g l s b ∧ wR3 f g l s b ≤ 200 := by
  unfold wR3
  split_ifs
  · exact hg s
  · exact hf s
  · norm_num

noncomputable abbrev regC3 (f g : Fin 3 → ℝ) (hf : ∀ s, -100 ≤ f s ∧ f s ≤ 200)
    (hg : ∀ s, -100 ≤ g s ∧ g s ≤ 200) : Contract world :=
  econ3 Bool Set.univ (wR3 f g) (wR3_bounds hf hg) (fun _ _ _ => 0) (fun l s b _ => wR3 f g l s b)
    (fun _ _ _ => rfl) (fun _ _ _ _ => le_rfl)

theorem regC3_value {f g : Fin 3 → ℝ} {hf : ∀ s, -100 ≤ f s ∧ f s ≤ 200} {hg : ∀ s, -100 ≤ g s ∧ g s ≤ 200}
    {T : ℕ} (hT : 1 ≤ T) (φ : ℝ → ℝ) (l : Bool) :
    (regC3 f g hf hg).value T φ l = 6 * φ 0 + (φ (wR3 f g l 0 1) + φ (wR3 f g l 1 1) + φ (wR3 f g l 2 1)) := by
  rw [econ3_value hT]
  simp [Fin.sum_univ_three, wR3]
  ring

noncomputable def fC3 : Fin 3 → ℝ := fun _ => 0

noncomputable def gC3 : Fin 3 → ℝ := fun s => if s = 2 then -1 else 2

theorem fC3_bounds : ∀ s, -100 ≤ fC3 s ∧ fC3 s ≤ 200 := fun s => by norm_num [fC3]
theorem gC3_bounds : ∀ s, -100 ≤ gC3 s ∧ gC3 s ≤ 200 := fun s => by
  unfold gC3; split_ifs <;> norm_num

noncomputable abbrev bandC3 : Contract world := regC3 fC3 gC3 fC3_bounds gC3_bounds

theorem bandC3_regulation : Regulation bandC3 {1} false true (fun _ => 0) 0 gC3 where
  market := fun s b hb => by
    rw [Finset.mem_singleton] at hb
    subst hb
    simp [wR3, fC3]
  regulated := fun s b hb => by
    rw [Finset.mem_singleton] at hb
    subst hb
    simp [wR3]
  outside := fun s b hb => by
    rw [Finset.mem_singleton] at hb
    simp [wR3, hb]

theorem bandC3_capture : (∀ s, gC3 s ≤ 2) ∧ (∀ s, bandC3.bad s 2 → gC3 s < 2) ∧ (0 : ℝ) < 2 := by
  refine ⟨fun s => ?_, fun s hs => ?_, by norm_num⟩
  · unfold gC3; split_ifs <;> norm_num
  · have h : s = 2 := (show (2 : Fin 3) = s from hs).symm
    subst h
    norm_num [gC3]

theorem band3_both_justified : bandC3.Justified false ∧ bandC3.Justified true := by
  refine ⟨⟨Set.mem_univ _, fun p' _ => ?_⟩, ⟨Set.mem_univ _, fun p' _ => ?_⟩⟩
  · cases p'
    · exact superior_irrefl _
    · refine not_superior_of_lt (chooser_min 0) (Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩)
      rw [regC3_value hT, regC3_value hT]
      norm_num [wR3, fC3, gC3]
  · cases p'
    · refine not_superior_of_lt chooser_id (Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩)
      rw [regC3_value hT, regC3_value hT]
      norm_num [wR3, fC3, gC3]
    · exact superior_irrefl _

noncomputable def fD3 : Fin 3 → ℝ := fun s => if s = 0 then -3 else 2

noncomputable def gD3 : Fin 3 → ℝ := fun _ => -1

theorem fD3_bounds : ∀ s, -100 ≤ fD3 s ∧ fD3 s ≤ 200 := fun s => by
  unfold fD3; split_ifs <;> norm_num
theorem gD3_bounds : ∀ s, -100 ≤ gD3 s ∧ gD3 s ≤ 200 := fun s => by norm_num [gD3]

noncomputable abbrev riskyD3 : Contract world := regC3 fD3 gD3 fD3_bounds gD3_bounds

theorem risky3_regulation_justified : riskyD3.Justified true ∧ ∑ s, gD3 s < ∑ s, fD3 s := by
  refine ⟨⟨Set.mem_univ _, fun p' _ => ?_⟩, ?_⟩
  · cases p'
    · refine not_superior_of_lt (chooser_min (-1)) (Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩)
      rw [regC3_value hT, regC3_value hT]
      simp only [wR3, fD3, gD3, min_def]
      norm_num
    · exact superior_irrefl _
  · simp [fD3, gD3, Fin.sum_univ_three]
    norm_num

theorem models3_badMinority : BadMinority (extC3 FA 0 (-2)) ∧ BadMinority (extC3 FB (-3) 1) ∧
    BadMinority bandC3 ∧ BadMinority riskyD3 :=
  ⟨econ3_badMinority, econ3_badMinority,
    BadMinority.of_unique (fun b b' _ _ => Worlds.oneBad_chance_eq b b') (by simp) (fun _ => trivial) fun s => ⟨s, rfl, fun _ h => h⟩,
    BadMinority.of_unique (fun b b' _ _ => Worlds.oneBad_chance_eq b b') (by simp) (fun _ => trivial) fun s => ⟨s, rfl, fun _ h => h⟩⟩

@[deprecated (since := "2026-12-11")] alias B3 := Worlds.Gen3.B3
@[deprecated (since := "2026-12-11")] alias genM := Worlds.Gen3.genM
@[deprecated (since := "2026-12-11")] alias world := Worlds.Gen3.world
@[deprecated (since := "2026-12-11")] alias upto_univ := Worlds.Gen3.upto_univ

end Models

end Lex.MarketFailures

namespace Lex.MarketFailures

open Finset
variable {W : World} {C : Contract W}

theorem rule_required_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lFree lRule : C.Law} {x D e : ℝ} (hS : Contract.SharesGain C G lFree lRule)
    (hF : Contract.Surplus C G k0 lFree (x - D)) (hRu : Contract.Surplus C G k0 lRule (x - e))
    (hout : ∀ s b, b ∉ G → C.welfare lFree s b ≤ C.welfare lRule s b) (he : e < D) : ¬ C.Justified lFree :=
  hS.not_justified_of_surplus hF hRu hout (by linarith)

theorem rule_required [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lFree lRule : C.Law}
    {x D e : ℝ} (hT : Contract.Transfers C G) (hR : lRule ∈ C.feasible)
    (hF : Contract.Surplus C G k0 lFree (x - D)) (hRu : Contract.Surplus C G k0 lRule (x - e))
    (hout : ∀ s b, b ∉ G → C.welfare lFree s b ≤ C.welfare lRule s b) (he : e < D) : ¬ C.Justified lFree :=
  rule_required_of_sharesGain (hT.sharesGain hR fun s => by rw [hF s, hRu s]; linarith) hF hRu hout he

theorem ban_not_justified_of_harmless_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lBan lScoped : C.Law} {x e : ℝ} (hS : Contract.SharesGain C G lBan lScoped)
    (hB : Contract.Surplus C G k0 lBan (x - e)) (hSc : Contract.Surplus C G k0 lScoped x)
    (hout : ∀ s b, b ∉ G → C.welfare lBan s b ≤ C.welfare lScoped s b) (he : 0 < e) : ¬ C.Justified lBan :=
  hS.not_justified_of_surplus hB hSc hout (by linarith)

theorem ban_not_justified_of_harmless [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lBan lScoped : C.Law} {x e : ℝ} (hT : Contract.Transfers C G) (hS : lScoped ∈ C.feasible)
    (hB : Contract.Surplus C G k0 lBan (x - e)) (hSc : Contract.Surplus C G k0 lScoped x)
    (hout : ∀ s b, b ∉ G → C.welfare lBan s b ≤ C.welfare lScoped s b) (he : 0 < e) : ¬ C.Justified lBan :=
  ban_not_justified_of_harmless_of_sharesGain (hT.sharesGain hS fun s => by rw [hB s, hSc s]; linarith) hB hSc
    hout he

@[deprecated (since := "2026-12-11")] alias jensen_weighted := Lex.jensen_weighted
@[deprecated (since := "2026-12-11")] alias value_by_being := Contract.value_by_being
@[deprecated (since := "2026-12-11")] alias sum_prob_add := Contract.sum_prob_add
@[deprecated (since := "2026-12-11")] alias Regulation := Contract.Regulation
@[deprecated (since := "2026-12-11")] alias Regulation.being_le := Contract.Regulation.being_le
@[deprecated (since := "2026-12-11")] alias Regulation.test := Contract.Regulation.test
@[deprecated (since := "2026-12-11")] alias Regulation.needs_failure := Contract.Regulation.needs_failure
@[deprecated (since := "2026-12-11")] alias Regulation.capture_test := Contract.Regulation.capture_test
@[deprecated (since := "2026-12-11")] alias Regulation.utilitarian := Contract.Regulation.utilitarian
@[deprecated (since := "2026-12-11")] alias Regulation.paretoBetter := Contract.Regulation.paretoBetter

end Lex.MarketFailures
