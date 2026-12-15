import Lex.Employment
import Lex.CorporationsIII
import Lex.Polities
import Lex.Courts
import Lex.SharesGain

open Finset

namespace Lex.Associations

section Clubs

def entrySurplus (v c n : ℝ) : ℝ := v - c * n

theorem entry_split {v c n f : ℝ} (hn : 0 < n) : (v - f) + n * (f / n - c) = entrySurplus v c n := by
  have h : n * (f / n) = f := by field_simp
  unfold entrySurplus
  rw [mul_sub, h]
  ring

theorem fee_admits_iff {v c n : ℝ} (hn : 0 < n) : (∃ f, 0 ≤ v - f ∧ 0 ≤ f / n - c) ↔ c * n ≤ v := by
  constructor
  · rintro ⟨f, h1, h2⟩
    have h3 : c ≤ f / n := by linarith
    have h4 : c * n ≤ f := (le_div_iff₀ hn).1 h3
    linarith
  · intro h
    refine ⟨c * n, by linarith, ?_⟩
    rw [mul_div_assoc, div_self hn.ne', mul_one, sub_self]

theorem forced_entry_waste {v c n : ℝ} (h : v < c * n) : entrySurplus v c n < 0 := by
  unfold entrySurplus
  linarith

theorem refusal_waste {v c n : ℝ} (h : c * n < v) : 0 < entrySurplus v c n := by
  unfold entrySurplus
  linarith

theorem admitDuty_iff {g V e : ℝ} : 0 < min V e - g ↔ g < min V e := sub_pos

theorem bottleneck_admit_iff {g V e : ℝ} (he : V ≤ e) : 0 < min V e - g ↔ g < V := by
  rw [min_eq_left he]
  exact sub_pos

theorem substitute_no_duty {g V e : ℝ} (he : e ≤ g) : min V e - g ≤ 0 := by
  have := min_le_right V e
  linarith

end Clubs

section ClubsVeil

variable {W : World} {C : Contract W}

theorem exclusionByDisapproval_not_justified (D : Disapproval C) {lX lF : C.Law} {b : W.Being}
    (hF : lF ∈ C.feasible) (honly : D.Only lX lF b) (hb : ∀ s, C.welfare lX s b ≤ C.welfare lF s b)
    (hgain : ∃ s, C.welfare lX s b < C.welfare lF s b) : ¬ C.Justified lX :=
  Employment.disapproval_not_justified D hF honly hb hgain

theorem forcedAdmission_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lA lE : C.Law} {v c n x0 : ℝ} (hS : Contract.SharesGain C G lA lE)
    (hA : Contract.Surplus C G k0 lA (x0 + entrySurplus v c n)) (hE : Contract.Surplus C G k0 lE x0)
    (hout : ∀ s b, b ∉ G → C.welfare lA s b ≤ C.welfare lE s b) (hw : v < c * n) : ¬ C.Justified lA :=
  hS.not_justified_of_surplus hA hE hout (by linarith [forced_entry_waste hw])

theorem forcedAdmission_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lA lE : C.Law}
    {v c n x0 : ℝ} (hT : Contract.Transfers C G) (hlE : lE ∈ C.feasible)
    (hA : Contract.Surplus C G k0 lA (x0 + entrySurplus v c n)) (hE : Contract.Surplus C G k0 lE x0)
    (hout : ∀ s b, b ∉ G → C.welfare lA s b ≤ C.welfare lE s b) (hw : v < c * n) : ¬ C.Justified lA :=
  forcedAdmission_not_justified_of_sharesGain (hS := hT.sharesGain hlE (Contract.Surplus.toWaste hA hE hout (by
    linarith [forced_entry_waste hw])).le) hA hE hout hw

theorem noDuty_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lN lD : C.Law} {g V e x0 : ℝ} (hS : Contract.SharesGain C G lN lD)
    (hN : Contract.Surplus C G k0 lN x0) (hD : Contract.Surplus C G k0 lD (x0 + (min V e - g)))
    (hout : ∀ s b, b ∉ G → C.welfare lN s b ≤ C.welfare lD s b) (hlt : g < min V e) : ¬ C.Justified lN :=
  hS.not_justified_of_surplus hN hD hout (by linarith [admitDuty_iff.2 hlt])

theorem noDuty_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lN lD : C.Law}
    {g V e x0 : ℝ} (hT : Contract.Transfers C G) (hlD : lD ∈ C.feasible)
    (hN : Contract.Surplus C G k0 lN x0) (hD : Contract.Surplus C G k0 lD (x0 + (min V e - g)))
    (hout : ∀ s b, b ∉ G → C.welfare lN s b ≤ C.welfare lD s b) (hlt : g < min V e) : ¬ C.Justified lN :=
  noDuty_not_justified_of_sharesGain (hS := hT.sharesGain hlD (Contract.Surplus.toWaste hN hD hout (by
    linarith [admitDuty_iff.2 hlt])).le) hN hD hout hlt

theorem duty_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lN lD : C.Law} {g V e x0 : ℝ} (hS : Contract.SharesGain C G lD lN)
    (hN : Contract.Surplus C G k0 lN x0) (hD : Contract.Surplus C G k0 lD (x0 + (min V e - g)))
    (hout : ∀ s b, b ∉ G → C.welfare lD s b ≤ C.welfare lN s b) (hlt : min V e < g) : ¬ C.Justified lD :=
  hS.not_justified_of_surplus hD hN hout (by linarith)

theorem duty_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lN lD : C.Law}
    {g V e x0 : ℝ} (hT : Contract.Transfers C G) (hlN : lN ∈ C.feasible)
    (hN : Contract.Surplus C G k0 lN x0) (hD : Contract.Surplus C G k0 lD (x0 + (min V e - g)))
    (hout : ∀ s b, b ∉ G → C.welfare lD s b ≤ C.welfare lN s b) (hlt : min V e < g) : ¬ C.Justified lD :=
  duty_not_justified_of_sharesGain (hS := hT.sharesGain hlN (Contract.Surplus.toWaste hD hN hout (by linarith)).le)
    hN hD hout hlt

end ClubsVeil

section Review

theorem expelHearing_iff (e₀ e₁ V h : ℝ) : e₁ * V + h < e₀ * V ↔ h < (e₀ - e₁) * V := by
  have := Courts.mathews_iff e₀ e₁ V h
  unfold Courts.mathewsLoss at this
  rwa [add_zero] at this

end Review

section ReviewVeil

variable {W : World} {C : Contract W}

theorem resign_superior {lN lE : C.Law} {R : Finset W.Being} {e : ℝ} {base loss : C.State → W.Being → ℝ}
    (h : Contract.ExitCap C lN lE R e base loss) {g : W.Being} (hg : W.actor g) (hR : R.Nonempty)
    (hbad : ∀ s, C.bad s g → ∀ r ∈ R, e < loss s r) : C.Superior lE lN :=
  h.hirschman hg hR hbad

theorem noResignation_not_justified {lN lE : C.Law} {R : Finset W.Being} {e : ℝ}
    {base loss : C.State → W.Being → ℝ} (h : Contract.ExitCap C lN lE R e base loss) (hE : lE ∈ C.feasible)
    (hgap : ∃ s, ∃ r ∈ R, e < loss s r) : ¬ C.Justified lN :=
  h.not_justified hE hgap

theorem noReview_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lD lR : C.Law} {q r L e h x0 : ℝ} (hS : Contract.SharesGain C G lD lR)
    (hD : Contract.Surplus C G k0 lD (x0 - Courts.noReview q L e))
    (hR : Contract.Surplus C G k0 lR (x0 - Courts.withReview q r L e h))
    (hout : ∀ s b, b ∉ G → C.welfare lD s b ≤ C.welfare lR s b) (hlt : h < q * r * min L e) :
    ¬ C.Justified lD :=
  hS.not_justified_of_surplus hD hR hout (by linarith [(Courts.review_worth_iff q r L e h).2 hlt])

theorem noReview_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lD lR : C.Law}
    {q r L e h x0 : ℝ} (hT : Contract.Transfers C G) (hlR : lR ∈ C.feasible)
    (hD : Contract.Surplus C G k0 lD (x0 - Courts.noReview q L e))
    (hR : Contract.Surplus C G k0 lR (x0 - Courts.withReview q r L e h))
    (hout : ∀ s b, b ∉ G → C.welfare lD s b ≤ C.welfare lR s b) (hlt : h < q * r * min L e) :
    ¬ C.Justified lD :=
  noReview_not_justified_of_sharesGain (hS := hT.sharesGain hlR (Contract.Surplus.toWaste hD hR hout (by
    linarith [(Courts.review_worth_iff q r L e h).2 hlt])).le) hD hR hout hlt

theorem review_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lD lR : C.Law} {q r L e h x0 : ℝ} (hS : Contract.SharesGain C G lR lD)
    (hD : Contract.Surplus C G k0 lD (x0 - Courts.noReview q L e))
    (hR : Contract.Surplus C G k0 lR (x0 - Courts.withReview q r L e h))
    (hout : ∀ s b, b ∉ G → C.welfare lR s b ≤ C.welfare lD s b) (hlt : q * r * min L e < h) :
    ¬ C.Justified lR := by
  refine hS.not_justified_of_surplus hR hD hout ?_
  have hx : Courts.withReview q r L e h = Courts.noReview q L e - q * r * min L e + h := by
    unfold Courts.withReview Courts.noReview
    ring
  linarith

theorem review_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lD lR : C.Law}
    {q r L e h x0 : ℝ} (hT : Contract.Transfers C G) (hlD : lD ∈ C.feasible)
    (hD : Contract.Surplus C G k0 lD (x0 - Courts.noReview q L e))
    (hR : Contract.Surplus C G k0 lR (x0 - Courts.withReview q r L e h))
    (hout : ∀ s b, b ∉ G → C.welfare lR s b ≤ C.welfare lD s b) (hlt : q * r * min L e < h) :
    ¬ C.Justified lR := by
  have hx : Courts.withReview q r L e h = Courts.noReview q L e - q * r * min L e + h := by
    unfold Courts.withReview Courts.noReview
    ring
  exact review_not_justified_of_sharesGain (hT.sharesGain hlD fun s => by rw [hR s, hD s]; linarith) hD hR hout hlt

theorem summaryExpulsion_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lS lH : C.Law} {e₀ e₁ V h x0 : ℝ} (hSG : Contract.SharesGain C G lS lH)
    (hS : Contract.Surplus C G k0 lS (x0 - e₀ * V)) (hH : Contract.Surplus C G k0 lH (x0 - (e₁ * V + h)))
    (hout : ∀ s b, b ∉ G → C.welfare lS s b ≤ C.welfare lH s b) (hlt : h < (e₀ - e₁) * V) : ¬ C.Justified lS :=
  hSG.not_justified_of_surplus hS hH hout (by linarith [(expelHearing_iff e₀ e₁ V h).2 hlt])

theorem summaryExpulsion_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lS lH : C.Law} {e₀ e₁ V h x0 : ℝ} (hT : Contract.Transfers C G) (hlH : lH ∈ C.feasible)
    (hS : Contract.Surplus C G k0 lS (x0 - e₀ * V)) (hH : Contract.Surplus C G k0 lH (x0 - (e₁ * V + h)))
    (hout : ∀ s b, b ∉ G → C.welfare lS s b ≤ C.welfare lH s b) (hlt : h < (e₀ - e₁) * V) : ¬ C.Justified lS :=
  summaryExpulsion_not_justified_of_sharesGain (hSG := hT.sharesGain hlH (Contract.Surplus.toWaste hS hH hout (by
    linarith [(expelHearing_iff e₀ e₁ V h).2 hlt])).le) hS hH hout hlt

end ReviewVeil

section Amendments

theorem uniform_amendment_iff {κ : Type*} {J : Finset κ} (hJ : J.Nonempty) {x θ : κ → ℝ}
    (hx : ∀ i ∈ J, 0 < x i) (hθ : ∀ i ∈ J, 0 < θ i) {q Δ : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    q * ∑ i ∈ J, x i < ∑ i ∈ J.filter (fun i => 0 < θ i * Δ), x i ↔ 0 < Δ :=
  Corporations.disinterested_adopts_iff hJ hx hθ hq0 hq1

theorem quota_takes {q : ℝ} (hq : q < 1) : ∃ n : ℕ, 2 ≤ n ∧ q * n < n - 1 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max 2 (1 / (1 - q)))
  have h1 : 1 / (1 - q) < n := lt_of_le_of_lt (le_max_right _ _) hn
  have h2 : (2 : ℝ) < n := lt_of_le_of_lt (le_max_left _ _) hn
  refine ⟨n, by exact_mod_cast h2.le, ?_⟩
  have h3 : 1 < n * (1 - q) := (div_lt_iff₀ (sub_pos.2 hq)).1 h1
  nlinarith

theorem nonuniform_majority_waste {n a b q : ℝ} (hq : q * n < n - 1) (hb : (n - 1) * a < b) :
    q * n < n - 1 ∧ (n - 1) * a - b < 0 :=
  ⟨hq, by linarith⟩

end Amendments

section AmendmentsVeil

variable {W : World} {C : Contract W}

theorem nonuniform_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lQ lC : C.Law} {Δ x0 : ℝ} (hS : Contract.SharesGain C G lQ lC)
    (hQ : Contract.Surplus C G k0 lQ (x0 + Δ)) (hC : Contract.Surplus C G k0 lC x0)
    (hout : ∀ s b, b ∉ G → C.welfare lQ s b ≤ C.welfare lC s b) (hΔ : Δ < 0) : ¬ C.Justified lQ :=
  hS.not_justified_of_surplus hQ hC hout (by linarith)

theorem nonuniform_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lQ lC : C.Law}
    {Δ x0 : ℝ} (hT : Contract.Transfers C G) (hlC : lC ∈ C.feasible)
    (hQ : Contract.Surplus C G k0 lQ (x0 + Δ)) (hC : Contract.Surplus C G k0 lC x0)
    (hout : ∀ s b, b ∉ G → C.welfare lQ s b ≤ C.welfare lC s b) (hΔ : Δ < 0) : ¬ C.Justified lQ :=
  nonuniform_not_justified_of_sharesGain (hS := hT.sharesGain hlC (Contract.Surplus.toWaste hQ hC hout (by
    linarith)).le) hQ hC hout hΔ

theorem useRestriction_not_justified (D : Disapproval C) {lX lF : C.Law} {b : W.Being}
    (hF : lF ∈ C.feasible) (honly : D.Only lX lF b) (hb : ∀ s, C.welfare lX s b ≤ C.welfare lF s b)
    (hgain : ∃ s, C.welfare lX s b < C.welfare lF s b) : ¬ C.Justified lX :=
  Employment.disapproval_not_justified D hF honly hb hgain

end AmendmentsVeil

section Votes

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem votes_by_stake_best {w : V → ℝ} (E : Finset V) (hE : ∀ v, v ∉ E → w v = 0) {μ : Finset V → ℝ}
    (hμ : ∀ S, 0 ≤ μ S) {φ : ℝ → ℝ} (hφ : Monotone φ) (f : Majority.Decision V) :
    Majority.veilValue w μ φ f ≤ Majority.veilValue w μ φ (Majority.majorityOn w E) :=
  Elections.stake_majority_best E hE hμ hφ f

end Votes

section Unions

variable {W : World} {C : Contract W}

theorem closedShop_not_justified {lM lF : C.Law} {u : W.Being} (hF : lF ∈ C.feasible)
    (hle : ∀ s b, C.welfare lM s b ≤ C.welfare lF s b) (hlt : ∃ s, C.welfare lM s u < C.welfare lF s u) :
    ¬ C.Justified lM :=
  Employment.membership_not_justified hF hle hlt

theorem unfairTerms_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lX lD : C.Law} {d x0 : ℝ} (hS : Contract.SharesGain C G lX lD)
    (hX : Contract.Surplus C G k0 lX (x0 - d)) (hD : Contract.Surplus C G k0 lD x0)
    (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lD s b) (hd : 0 < d) : ¬ C.Justified lX :=
  hS.not_justified_of_surplus hX hD hout (by linarith)

theorem unfairTerms_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lX lD : C.Law}
    {d x0 : ℝ} (hT : Contract.Transfers C G) (hlD : lD ∈ C.feasible)
    (hX : Contract.Surplus C G k0 lX (x0 - d)) (hD : Contract.Surplus C G k0 lD x0)
    (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lD s b) (hd : 0 < d) : ¬ C.Justified lX :=
  unfairTerms_not_justified_of_sharesGain (hS := hT.sharesGain hlD (Contract.Surplus.toWaste hX hD hout (by
    linarith)).le) hX hD hout hd

theorem arbitrary_not_justified {lX lD : C.Law} {u : W.Being} (hD : lD ∈ C.feasible)
    (hle : ∀ s b, C.welfare lX s b ≤ C.welfare lD s b) (hlt : ∃ s, C.welfare lX s u < C.welfare lD s u) :
    ¬ C.Justified lX := by
  obtain ⟨s, hs⟩ := hlt
  exact Contract.not_justified_of_better hD hle ⟨s, u, hs⟩

theorem dfr_floor {lX lD : C.Law} {t : ℝ} (hfl : ∀ s b, t ≤ C.welfare lD s b)
    (hlow : ∃ s b, C.welfare lX s b < t) : ¬ C.Superior lX lD :=
  Contract.not_superior_of_floor hfl hlow

end Unions

section Federations

def fedGain (α b E : ℝ) : ℝ := α * E - b

theorem fed_refuses_value {α b : ℝ} (hα : 0 < α) (hb : 0 < b) : ∃ E, 0 < E ∧ fedGain α b E ≤ 0 := by
  refine ⟨b / α, div_pos hb hα, ?_⟩
  unfold fedGain
  rw [mul_div_cancel₀ b hα.ne']
  simp

theorem fed_aligned_iff {α b : ℝ} (hα : 0 < α) (hb : 0 ≤ b) : (∀ E, 0 < fedGain α b E ↔ 0 < E) ↔ b = 0 := by
  constructor
  · intro h
    by_contra hne
    have hbp : 0 < b := lt_of_le_of_ne hb (Ne.symm hne)
    obtain ⟨E, hE, hg⟩ := fed_refuses_value hα hbp
    exact absurd ((h E).2 hE) (not_lt.2 hg)
  · rintro rfl E
    unfold fedGain
    rw [sub_zero]
    exact ⟨fun h => pos_of_mul_pos_right h hα.le, fun h => mul_pos hα h⟩

theorem doping_race {P c : ℝ} (hc : 0 < c) (hcP : 2 * c < P) :
    (∀ o, Employment.racePay P c false o < Employment.racePay P c true o) ∧
      Employment.racePay P c true true < Employment.racePay P c false false :=
  Employment.rat_race hc hcP

end Federations

section FederationsVeil

variable {W : World} {C : Contract W}

theorem vetoByStake_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lV lC : C.Law} {E k x0 : ℝ} (hS : Contract.SharesGain C G lV lC)
    (hV : Contract.Surplus C G k0 lV x0) (hC : Contract.Surplus C G k0 lC (x0 + (E - k)))
    (hout : ∀ s b, b ∉ G → C.welfare lV s b ≤ C.welfare lC s b) (hk : k < E) : ¬ C.Justified lV :=
  hS.not_justified_of_surplus hV hC hout (by linarith)

theorem vetoByStake_not_justified [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lV lC : C.Law}
    {E k x0 : ℝ} (hT : Contract.Transfers C G) (hlC : lC ∈ C.feasible)
    (hV : Contract.Surplus C G k0 lV x0) (hC : Contract.Surplus C G k0 lC (x0 + (E - k)))
    (hout : ∀ s b, b ∉ G → C.welfare lV s b ≤ C.welfare lC s b) (hk : k < E) : ¬ C.Justified lV :=
  vetoByStake_not_justified_of_sharesGain (hS := hT.sharesGain hlC (Contract.Surplus.toWaste hV hC hout (by
    linarith)).le) hV hC hout hk

theorem dopingRace_not_justified {lR lB : C.Law} {u : W.Being} (hB : lB ∈ C.feasible)
    (hle : ∀ s b, C.welfare lR s b ≤ C.welfare lB s b) (hlt : ∃ s, C.welfare lR s u < C.welfare lB s u) :
    ¬ C.Justified lR :=
  Employment.race_not_justified hB hle hlt

theorem dopingBan_stands {compt : C.State → W.Being → Prop} {l l' : C.Law} {b : W.Being} {t : ℝ}
    (hfl : ∀ s c, t ≤ C.welfare l s c) (hlow : ∃ s c, c ≠ b ∧ C.welfare l' s c < t) :
    ¬ C.PrefersP (C.judged compt l l' b) (C.welfare l) :=
  Employment.hoursCap_stands hfl hlow

end FederationsVeil

namespace Models

open Classical
open Worlds.Kinds (mkF mkT Tr mkT_transfers mkF_badMinority not_superior_mkF)
open Employment.Models (le_of_three)
open Worlds.Kinds (worldK)

inductive LA

  | excl

  | must
  deriving DecidableEq

noncomputable def wA : LA → Fin 3 → Fin 3 → ℝ
  | .excl, _, b => if b = 1 then 0 else 2
  | .must, _, b => if b = 1 then 1 else 2

noncomputable abbrev cA : Contract worldK := mkF LA Set.univ wA (fun _ _ _ => True)

noncomputable def dA : Disapproval cA where
  felt l s c := wA l s c - (if l = .must ∧ c ≠ 1 then 1 / 2 else 0)
  disapproval l _ c := if l = .must ∧ c ≠ 1 then 1 / 2 else 0
  disapproval_nonneg l _ c := by
    split_ifs
    · norm_num
    · exact le_rfl
  welfare_eq l s c := by
    show wA l s c = (wA l s c - (if l = .must ∧ c ≠ 1 then 1 / 2 else 0)) +
      (if l = .must ∧ c ≠ 1 then 1 / 2 else 0)
    ring

theorem cA_only : dA.Only .excl .must 1 := by
  intro s c hc
  show (wA .excl s c - (if LA.excl = .must ∧ c ≠ 1 then 1 / 2 else 0)) -
      (wA .must s c - (if LA.must = .must ∧ c ≠ 1 then 1 / 2 else 0)) ≤
    (if LA.must = .must ∧ c ≠ 1 then 1 / 2 else 0) - (if LA.excl = .must ∧ c ≠ 1 then 1 / 2 else 0)
  fin_cases c
  · norm_num [wA]
  · exact absurd rfl hc
  · norm_num [wA]

theorem cA_results : ¬ cA.Justified .excl ∧ cA.Justified .must ∧ BadMinority cA := by
  have hle : ∀ s b, wA .excl s b ≤ wA .must s b := fun s b => by
    fin_cases b <;> norm_num [wA]
  refine ⟨exclusionByDisapproval_not_justified dA (Set.mem_univ _) cA_only (fun s => hle s 1)
    ⟨0, by show wA .excl 0 1 < wA .must 0 1; norm_num [wA]⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩, mkF_badMinority⟩
  cases l'
  · exact Contract.not_superior_of_le hle
  · exact Contract.superior_irrefl _

noncomputable def wA2 : LA → Fin 3 → Fin 3 → ℝ
  | .excl, _, b => if b = 1 then 0 else 2
  | .must, _, _ => 1

noncomputable abbrev cA2 : Contract worldK := mkF LA Set.univ wA2 (fun _ _ _ => True)

theorem cA2_results : cA2.Justified .excl ∧ cA2.Justified .must ∧ BadMinority cA2 := by
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩, mkF_badMinority⟩
  · cases l'
    · exact Contract.superior_irrefl _
    · exact not_superior_mkF chooser_id (by norm_num [wA2, Fin.sum_univ_three])
  · cases l'
    · exact not_superior_mkF (chooser_min 1) (by norm_num [wA2, Fin.sum_univ_three, min_def])
    · exact Contract.superior_irrefl _

inductive LX

  | bar

  | leave
  deriving DecidableEq

noncomputable def lossX : Fin 3 → Fin 3 → ℝ := fun s _ => if s = 0 then 2 else 0

noncomputable def wX (e : ℝ) : LX → Fin 3 → Fin 3 → ℝ
  | .bar, s, b => if b = 1 then 2 - lossX s b else 1
  | .leave, s, b => if b = 1 then 2 - min (lossX s b) e else 1

noncomputable abbrev cX (e : ℝ) : Contract worldK := mkF LX Set.univ (wX e) (fun _ _ _ => True)

theorem cX_exitCap (e : ℝ) :
    Contract.ExitCap (cX e) LX.bar LX.leave {1} e (fun _ _ => 2) lossX where
  stay s r hr := by
    rw [Finset.mem_singleton.1 hr]
    show wX e .bar s 1 = 2 - lossX s 1
    simp [wX]
  leave s r hr := by
    rw [Finset.mem_singleton.1 hr]
    show wX e .leave s 1 = 2 - min (lossX s 1) e
    simp [wX]
  out s b hb := by
    have hb1 : b ≠ 1 := fun h => hb (Finset.mem_singleton.2 h)
    show wX e .leave s b = wX e .bar s b
    simp [wX, hb1]

theorem cX_results : ¬ (cX (1 / 2)).Justified .bar ∧ (cX (1 / 2)).Justified .leave ∧ BadMinority (cX (1 / 2)) := by
  refine ⟨noResignation_not_justified (cX_exitCap _) (Set.mem_univ _) ⟨0, 1, Finset.mem_singleton_self 1, ?_⟩,
    ⟨Set.mem_univ _, fun l' _ => ?_⟩, mkF_badMinority⟩
  · show (1 / 2 : ℝ) < lossX 0 1
    norm_num [lossX]
  · cases l'
    · exact Contract.not_superior_of_le (cX_exitCap _).le
    · exact Contract.superior_irrefl _

theorem cX2_results : (cX 3).Justified .bar ∧ (cX 3).Justified .leave ∧ BadMinority (cX 3) := by
  have hlow : ∀ s, ∀ r ∈ ({1} : Finset (Fin 3)), lossX s r ≤ 3 := fun s r _ => by
    unfold lossX
    split_ifs <;> norm_num
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩, mkF_badMinority⟩
  · cases l'
    · exact Contract.superior_irrefl _
    · exact (cX_exitCap 3).idle hlow
  · cases l'
    · exact Contract.not_superior_of_le (cX_exitCap _).le
    · exact Contract.superior_irrefl _

inductive LU

  | noDuty

  | duty
  deriving DecidableEq

noncomputable def wU : LU → Fin 3 → Fin 3 → ℝ
  | .noDuty, _, b => if b = 1 then 0 else 5 / 2
  | .duty, _, _ => 2

noncomputable abbrev cU : Contract worldK := mkT LU Set.univ wU

instance : Nonempty cU.State := ⟨(0 : Fin 3)⟩

theorem cU_surplus (l : LU) (τ : Tr) (hτ : ∀ s, ∑ b, τ s b = 0) :
    Contract.Surplus cU Finset.univ (fun _ => 0) (l, τ) (∑ b, wU l 0 b) := by
  intro s
  show ∑ b ∈ Finset.univ, (wU l s b + τ s b) = 0 + ∑ b, wU l 0 b
  rw [Finset.sum_add_distrib, hτ s]
  cases l <;> norm_num [wU, Fin.sum_univ_three]

theorem cU_results :
    Contract.Transfers cU Finset.univ ∧
    (∀ τ : Tr, (∀ s, ∑ b, τ s b = 0) → ¬ cU.Justified (LU.noDuty, τ)) ∧
    cU.Justified (LU.duty, 0) ∧ BadMinority cU := by
  have hduty : ((LU.duty, (0 : Tr)) : cU.Law) ∈ cU.feasible := ⟨Set.mem_univ _, fun s => by simp⟩
  refine ⟨mkT_transfers, fun τ hτ => ?_, ?_, mkF_badMinority⟩
  · have hX : Contract.Surplus cU Finset.univ (fun _ => 0) (LU.noDuty, τ) (6 - 1) := by
      have h := cU_surplus .noDuty τ hτ
      intro s
      rw [h s]
      norm_num [wU, Fin.sum_univ_three]
    have hD : Contract.Surplus cU Finset.univ (fun _ => 0) (LU.duty, 0) 6 := by
      have h := cU_surplus .duty 0 (fun s => by simp)
      intro s
      rw [h s]
      norm_num [wU, Fin.sum_univ_three]
    exact unfairTerms_not_justified mkT_transfers hduty hX hD
      (fun s b hb => absurd (Finset.mem_univ b) hb) one_pos
  · have hsure : ∀ s b, cU.welfare (LU.duty, 0) s b = 2 := fun s b => by
      show wU .duty s b + (0 : Tr) s b = 2
      simp [wU]
    refine Contract.justified_of_equal hduty hsure ?_
    rintro ⟨l, τ⟩ ⟨-, hτ⟩ hge s b
    have hsum : cU.welfare (l, τ) s 0 + cU.welfare (l, τ) s 1 + cU.welfare (l, τ) s 2 ≤ 3 * 2 := by
      have h := hτ s
      simp only [Fin.sum_univ_three] at h
      show (wU l s 0 + τ s 0) + (wU l s 1 + τ s 1) + (wU l s 2 + τ s 2) ≤ 3 * 2
      cases l <;> norm_num [wU] <;> linarith
    exact le_antisymm (le_of_three (f := fun b => cU.welfare (l, τ) s b) (hge s) hsum b) (hge s b)

noncomputable def wU2 : LU → Fin 3 → Fin 3 → ℝ
  | .noDuty, _, b => if b = 1 then 0 else 5 / 2
  | .duty, _, b => if b = 1 then 7 / 2 else 1

noncomputable abbrev cU2 : Contract worldK := mkF LU Set.univ wU2 (fun _ _ _ => True)

theorem cU2_results : cU2.Justified .noDuty ∧ cU2.Justified .duty ∧ BadMinority cU2 := by
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩, mkF_badMinority⟩
  · cases l'
    · exact Contract.superior_irrefl _
    · exact not_superior_mkF (chooser_min (5 / 2)) (by norm_num [wU2, Fin.sum_univ_three, min_def])
  · cases l'
    · exact not_superior_mkF chooser_id (by norm_num [wU2, Fin.sum_univ_three])
    · exact Contract.superior_irrefl _

end Models

@[deprecated (since := "2026-12-11")] alias noReview := Courts.noReview
@[deprecated (since := "2026-12-11")] alias withReview := Courts.withReview
@[deprecated (since := "2026-12-11")] alias review_worth_iff := Courts.review_worth_iff
@[deprecated (since := "2026-12-11")] alias review_value_mono_exit := Courts.review_value_mono_exit
@[deprecated (since := "2026-12-11")] alias cheap_exit_review_idle := Courts.cheap_exit_review_idle
@[deprecated (since := "2026-12-11")] alias sole_gate_review_iff := Courts.sole_gate_review_iff

end Lex.Associations
