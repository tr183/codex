import Lex.Migrate.PremisesW
import Lex.IP

namespace Lex.Migrate.IPW

open Contract Migrate.AxiomsW Migrate.PremisesW IP LambdaRatios

variable {W : World} {C : Contract W} {lam : ℝ}

theorem not_justified_of_total_lt_W [Nonempty C.State] {G : Finset W.Being} (hT : CostlyTransfers C G lam)
    (hlam : 0 ≤ lam) {l l' : C.Law} (hl' : l' ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hc : ∀ s, max (lam - 1) 0 * lossOf C G l l' s < total C G l' s - total C G l s) : ¬ C.Justified l := by
  obtain ⟨s₀⟩ := ‹Nonempty C.State›
  exact not_justified_states_W hT hlam hl' hout (fun s => (hc s).le) ⟨s₀, hc s₀⟩

section Family

variable {G : Finset W.Being} {base : C.State → ℝ} {Θ : Type*} {ΘF : Set Θ} {pol : Θ → C.Law}
  {policy : C.Law → Θ} {S : Θ → ℝ}

theorem PolicyFamily.justified_max_W [Nonempty C.State] (hF : PolicyFamily C G ΘF pol policy S base)
    (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) {l : C.Law} (h : C.Justified l) {θ : Θ} (hθ : θ ∈ ΘF)
    {L : ℝ} (hL : ∀ s, lossOf C G l (pol θ) s ≤ L) : S θ - S (policy l) ≤ max (lam - 1) 0 * L := by
  by_contra hlt
  push Not at hlt
  refine not_justified_W (D := S θ - S (policy l)) hT hlam (hF.pol_feasible θ hθ)
    (fun s b hb => (hF.outside _ h.1 _ (hF.pol_feasible θ hθ) s b hb).le) (fun s => ?_) hL hlt h
  have h1 := hF.total_le l h.1 s
  have h2 := hF.total_pol θ hθ s
  unfold total
  linarith

theorem PolicyFamily.justified_unique_W [Nonempty C.State] (hF : PolicyFamily C G ΘF pol policy S base)
    (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) {l : C.Law} (h : C.Justified l) {θs : Θ} (hθs : θs ∈ ΘF)
    {L : ℝ} (hL : ∀ s, lossOf C G l (pol θs) s ≤ L) (hgap : policy l ≠ θs → CoverW lam L (S θs - S (policy l))) :
    policy l = θs := by
  by_contra hne
  have h1 := PolicyFamily.justified_max_W hF hT hlam h hθs hL
  have h2 := hgap hne
  unfold CoverW at h2
  linarith

end Family

section One

variable {ip : ℝ → C.Law} {cr : W.Being} {U : Finset W.Being} {wk : Work} {val pay dw : W.Being → ℝ}
  {base' : C.State → W.Being → ℝ}

theorem OneWork.lossOf_eq [DecidableEq W.Being] (h : OneWork C ip cr U wk val pay dw base') (hπ : 0 < wk.prof)
    (hpd : ∀ u ∈ U, 0 ≤ pay u + dw u) {x : ℝ} (hx : wk.least ≤ x) (hx1 : x ≤ 1) (s : C.State) :
    lossOf C (insert cr U) (ip x) (ip wk.least) s = wk.prof * (x - wk.least) := by
  have hl0 : 0 ≤ wk.least := Work.least_nonneg
  have hl1 : wk.least ≤ 1 := le_trans hx hx1
  have hx0 : 0 ≤ x := le_trans hl0 hx
  have hmx : wk.Made x := (Work.made_iff_least hπ hx0).2 hx
  have hml : wk.Made wk.least := Work.least_made hπ
  unfold lossOf
  rw [Finset.sum_insert h.not_user, h.creator x s hx0 hx1, h.creator _ s hl0 hl1, Work.creatorGain_of_made hmx,
    Work.creatorGain_of_made hml]
  have hu : ∑ u ∈ U, max (C.welfare (ip x) s u - C.welfare (ip wk.least) s u) 0 = 0 :=
    Finset.sum_eq_zero fun u hu => by
      rw [h.user x s u hx0 hx1 hu, h.user _ s u hl0 hl1 hu, Work.share_of_made hmx, Work.share_of_made hml]
      apply max_eq_right
      nlinarith [hpd u hu]
  rw [hu, add_zero, max_eq_left (by nlinarith)]
  ring

theorem OneWork.total_gain [DecidableEq W.Being] (h : OneWork C ip cr U wk val pay dw base') (hπ : 0 < wk.prof)
    {x : ℝ} (hx : wk.least ≤ x) (hx1 : x ≤ 1) (s : C.State) :
    total C (insert cr U) (ip wk.least) s - total C (insert cr U) (ip x) s = wk.dwl * (x - wk.least) := by
  have hl0 : 0 ≤ wk.least := Work.least_nonneg
  have hl1 : wk.least ≤ 1 := le_trans hx hx1
  have hx0 : 0 ≤ x := le_trans hl0 hx
  unfold total
  rw [h.total_eq hl0 hl1, h.total_eq hx0 hx1, Work.surplus_of_made (Work.least_made hπ),
    Work.surplus_of_made ((Work.made_iff_least hπ hx0).2 hx)]
  ring

theorem OneWork.longer_not_justified_W [DecidableEq W.Being] [Nonempty C.State]
    (h : OneWork C ip cr U wk val pay dw base') (hT : CostlyTransfers C (insert cr U) lam) (hlam : 0 ≤ lam)
    (hπ : 0 < wk.prof) (hpd : ∀ u ∈ U, 0 ≤ pay u + dw u) {x : ℝ} (hx : wk.least < x) (hx1 : x ≤ 1)
    (hc : CoverW lam (wk.prof * (x - wk.least)) (wk.dwl * (x - wk.least))) : ¬ C.Justified (ip x) := by
  have hl0 : 0 ≤ wk.least := Work.least_nonneg
  have hl1 : wk.least ≤ 1 := le_trans hx.le hx1
  have hx0 : 0 ≤ x := le_trans hl0 hx.le
  refine not_justified_W hT hlam (h.feasible _ hl0 hl1) (fun s b hb => ?_)
    (fun s => (OneWork.total_gain h hπ hx.le hx1 s).ge) (fun s => (OneWork.lossOf_eq h hπ hpd hx.le hx1 s).le) hc
  rw [Finset.mem_insert, not_or] at hb
  rw [h.other x s b hx0 hx1 hb.1 hb.2, h.other _ s b hl0 hl1 hb.1 hb.2]

theorem OneWork.perpetual_not_justified_W [DecidableEq W.Being] [Nonempty C.State]
    (h : OneWork C ip cr U wk val pay dw base') (hT : CostlyTransfers C (insert cr U) lam) (hlam : 0 ≤ lam)
    (hπ : 0 < wk.prof) (hpd : ∀ u ∈ U, 0 ≤ pay u + dw u) (hlt : wk.cost - wk.own < wk.prof)
    (hc : CoverW lam (wk.prof * (1 - wk.least)) (wk.dwl * (1 - wk.least))) : ¬ C.Justified (ip 1) :=
  OneWork.longer_not_justified_W h hT hlam hπ hpd (Work.least_lt_one hπ hlt) le_rfl hc

theorem OneWork.longer_cover_iff {x : ℝ} (hπ : 0 < wk.prof) (hx : wk.least < x) (hlam : 1 ≤ lam) :
    CoverW lam (wk.prof * (x - wk.least)) (wk.dwl * (x - wk.least)) ↔ lam < 1 + wk.dwl / wk.prof := by
  have hd : 0 < x - wk.least := sub_pos.2 hx
  rw [coverW_iff_lt hlam (mul_pos hπ hd), mul_div_mul_right _ _ hd.ne']

theorem OneWork.longer_holds_iff {x : ℝ} (hπ : 0 < wk.prof) (hx : wk.least < x) :
    (∀ lam, Admitted lam → CoverW lam (wk.prof * (x - wk.least)) (wk.dwl * (x - wk.least))) ↔
      3 * wk.prof < wk.dwl := by
  have hd : 0 < x - wk.least := sub_pos.2 hx
  rw [coverW_holds_iff (mul_pos hπ hd)]
  constructor
  · intro h'; by_contra hn; push Not at hn; nlinarith
  · intro h'; nlinarith

theorem OneWork.longer_fails_iff {x : ℝ} (hπ : 0 < wk.prof) (hx : wk.least < x) :
    (∀ lam, Admitted lam → ¬ CoverW lam (wk.prof * (x - wk.least)) (wk.dwl * (x - wk.least))) ↔
      wk.dwl ≤ 3 * wk.prof / 100 := by
  have hd : 0 < x - wk.least := sub_pos.2 hx
  rw [coverW_fails_iff (mul_pos hπ hd)]
  constructor
  · intro h'; by_contra hn; push Not at hn; nlinarith
  · intro h'; nlinarith

end One

end Lex.Migrate.IPW
