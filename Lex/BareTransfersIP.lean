import Lex.BareTransfersTool
import Lex.IP
import Lex.APGRowsIIHyp

namespace Lex.BareTransfers.IP

open Finset Lex.Contract Lex.IP Lex.APGRowsIIHyp Lex.APCommonFactor

variable {W : World} {C : Contract W} {G : Finset W.Being} {Θ : Type*} {ΘF : Set Θ} {pol : Θ → C.Law} {policy : C.Law → Θ}
  {S : Θ → ℝ} {base : C.State → ℝ}

theorem total_lt (hF : PolicyFamily C G ΘF pol policy S base) {l : C.Law} (hl : l ∈ C.feasible) {θ : Θ} (hθ : θ ∈ ΘF)
    (hlt : S (policy l) < S θ) :
    (∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare (pol θ) s b) ∧ ∀ s, total C G l s < total C G (pol θ) s :=
  ⟨fun s b hb => (hF.outside _ hl _ (hF.pol_feasible θ hθ) s b hb).le, fun s =>
    calc total C G l s ≤ base s + S (policy l) := hF.total_le l hl s
      _ < base s + S θ := by linarith
      _ = total C G (pol θ) s := (hF.total_pol θ hθ s).symm⟩

theorem justified_max [Nonempty C.State] (hF : PolicyFamily C G ΘF pol policy S base) {l : C.Law} (h : C.Justified l) {θ : Θ}
    (hθ : θ ∈ ΘF) (hP : Repaid C G 1 l (pol θ)) : S θ ≤ S (policy l) := by
  by_contra hlt
  obtain ⟨hout, ht⟩ := total_lt hF h.1 hθ (lt_of_not_ge hlt)
  exact not_justified_of_repaid_one hP hout (fun s => (ht s).le) ⟨Classical.arbitrary _, ht _⟩ h

theorem justified_unique [Nonempty C.State] (hF : PolicyFamily C G ΘF pol policy S base) {l : C.Law} (h : C.Justified l) {θs : Θ}
    (hθs : θs ∈ ΘF) (hP : Repaid C G 1 l (pol θs)) (huniq : ∀ θ ∈ ΘF, θ ≠ θs → S θ < S θs) : policy l = θs := by
  by_contra hne
  exact absurd (justified_max hF h hθs hP) (not_le.2 (huniq _ (hF.policy_mem l h.1) hne))

theorem justified_least [Nonempty C.State] {wk : Work} {pol : ℝ → C.Law} {policy : C.Law → ℝ}
    (hF : PolicyFamily C G (Set.Icc 0 1) pol policy wk.surplus base) {l : C.Law} (h : C.Justified l) (hu : wk.UniqueOpt)
    (hP : Repaid C G 1 l (pol wk.least)) : policy l = wk.least :=
  justified_unique hF h ⟨Work.least_nonneg, Work.least_le_one hu.prof_pos hu.le_one⟩ hP
    fun _ hx hne => Work.surplus_lt_least hu.prof_pos hu.dwl_pos hu.value hx.1 hne

theorem justified_anyway [Nonempty C.State] {wk : Work} {pol : ℝ → C.Law} {policy : C.Law → ℝ}
    (hF : PolicyFamily C G (Set.Icc 0 1) pol policy wk.surplus base) {l : C.Law} (h : C.Justified l) (hπ : 0 < wk.prof)
    (hd : 0 < wk.dwl) (hanyway : wk.cost ≤ wk.own) (hv : wk.cost < wk.val + wk.own) (hP : Repaid C G 1 l (pol 0)) :
    policy l = 0 := by
  have h0 := Work.least_eq_zero hπ hanyway
  rw [justified_least hF h ⟨hπ, hd, by rw [h0]; linarith, by linarith⟩ (h0.symm ▸ hP), h0]

theorem justified_need [Nonempty C.State] {ι : Type*} [Fintype ι] {wk : ι → Work} {pol : (ι → ℝ) → C.Law}
    {policy : C.Law → ι → ℝ} (hF : PolicyFamily C G {τ : ι → ℝ | ∀ i, τ i ∈ Set.Icc 0 1} pol policy (Work.ruleTotal wk) base)
    {l : C.Law} (h : C.Justified l) (hu : ∀ i, (wk i).UniqueOpt) (hP : Repaid C G 1 l (pol fun i => (wk i).least)) :
    policy l = fun i => (wk i).least :=
  justified_unique hF h (fun i => ⟨Work.least_nonneg, Work.least_le_one (hu i).prof_pos (hu i).le_one⟩) hP
    fun _ hτ hne => Work.need_rule_unique wk hu (fun i => (hτ i).1) hne

theorem justified_kind_blind [Nonempty C.State] {ι : Type*} [Fintype ι] {wk : ι → Work} {pol : (ι → ℝ) → C.Law}
    {policy : C.Law → ι → ℝ} (hF : PolicyFamily C G {τ : ι → ℝ | ∀ i, τ i ∈ Set.Icc 0 1} pol policy (Work.ruleTotal wk) base)
    {l : C.Law} (h : C.Justified l) (hu : ∀ i, (wk i).UniqueOpt) (hP : Repaid C G 1 l (pol fun i => (wk i).least)) {i j : ι}
    (hij : wk i = wk j) : policy l i = policy l j := by
  rw [justified_need hF h hu hP]
  simp only [hij]

theorem justified_interior [Nonempty C.State] {ι : Type*} [Fintype ι] {wk : ι → Work} {pol : ℝ → C.Law} {policy : C.Law → ℝ}
    (hF : PolicyFamily C G (Set.Icc 0 1) pol policy (Work.total wk) base) {l : C.Law} (h : C.Justified l)
    (hπ : ∀ i, 0 < (wk i).prof) (hd : ∀ i, 0 ≤ (wk i).dwl) (hc : ∀ i, (wk i).own < (wk i).cost)
    (hne : ∀ i, (wk i).cost - (wk i).own ≠ (wk i).prof)
    (hv : ∀ i, (wk i).cost - (wk i).own < (wk i).prof → 0 ≤ (wk i).val + (wk i).own - (wk i).cost - (wk i).dwl)
    {j : ι} (hj : (wk j).cost - (wk j).own < (wk j).prof) (hdj : 0 < (wk j).dwl)
    {xs : ℝ} (hxs : xs ∈ Set.Icc (0 : ℝ) 1) (hbest : ∀ x ∈ Set.Icc (0 : ℝ) 1, Work.total wk x ≤ Work.total wk xs)
    (hP : Repaid C G 1 l (pol xs)) : 0 < policy l ∧ policy l < 1 := by
  have hm := hF.policy_mem l h.1
  exact Work.optimal_interior wk hπ hd hc hne hv hj hdj hm.1 hm.2 fun x hx0 hx1 =>
    (hbest x ⟨hx0, hx1⟩).trans (justified_max hF h hxs hP)

theorem justified_later_shortens [Nonempty C.State] {pol : ℝ → C.Law} {policy : C.Law → ℝ} {Sp Sl : ℝ → ℝ}
    (hF : PolicyFamily C G (Set.Icc 0 1) pol policy (fun x => Sp x + Sl x) base) {l : C.Law} (h : C.Justified l)
    (hl : StrictAntiOn Sl (Set.Icc 0 1)) {x₁ : ℝ} (hx₁ : x₁ ∈ Set.Icc (0 : ℝ) 1) (hmax : ∀ x ∈ Set.Icc (0 : ℝ) 1, Sp x ≤ Sp x₁)
    (hP : Repaid C G 1 l (pol x₁)) : policy l ≤ x₁ := by
  have hm := hF.policy_mem l h.1
  by_contra hgt
  have h1 := justified_max hF h hx₁ hP
  have h2 := hl hx₁ hm (lt_of_not_ge hgt)
  have h3 := hmax _ hm
  linarith

theorem justified_later_shortens_G2 [Nonempty C.State] {cap : W.Being → Prop} {pol : ℝ → C.Law} {policy : C.Law → ℝ}
    {Sp Sl : ℝ → ℝ} (hF : PolicyFamily C G (Set.Icc 0 1) pol policy (fun x => Sp x + Sl x) base) {l : C.Law}
    (h : JustifiedF C cap (kG C) l) (hl : StrictAntiOn Sl (Set.Icc 0 1)) {x₁ : ℝ} (hx₁ : x₁ ∈ Set.Icc (0 : ℝ) 1)
    (hmax : ∀ x ∈ Set.Icc (0 : ℝ) 1, Sp x ≤ Sp x₁) (hP : Payback C G 1 l (pol x₁)) : policy l ≤ x₁ := by
  have hm := hF.policy_mem l h.1
  by_contra hgt
  have h2 := hl hx₁ hm (lt_of_not_ge hgt)
  have h3 := hmax _ hm
  obtain ⟨hout, ht⟩ := total_lt hF h.1 hx₁ (show Sp (policy l) + Sl (policy l) < Sp x₁ + Sl x₁ by linarith)
  obtain ⟨l'', h'', hp⟩ := hP.paretoBetter_one hout (fun s => (ht s).le) ⟨Classical.arbitrary _, ht _⟩
  exact efficient_of_justifiedF h ⟨l'', h'', hp⟩

theorem OneWork.justified_least [Nonempty C.State] [DecidableEq W.Being] {ip : ℝ → C.Law} {cr : W.Being}
    {U : Finset W.Being} {wk : Work} {val pay dw : W.Being → ℝ} {base' : C.State → W.Being → ℝ}
    (h : OneWork C ip cr U wk val pay dw base') (hu : wk.UniqueOpt) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hP : Repaid C (insert cr U) 1 (ip x) (ip wk.least)) (hj : C.Justified (ip x)) : x = wk.least := by
  have hl0 : 0 ≤ wk.least := Work.least_nonneg
  have hl1 := Work.least_le_one hu.prof_pos hu.le_one
  by_contra hne
  have ht : ∀ s, total C (insert cr U) (ip x) s < total C (insert cr U) (ip wk.least) s := fun s => by
    unfold total
    rw [h.total_eq hx0 hx1, h.total_eq hl0 hl1]
    linarith [Work.surplus_lt_least hu.prof_pos hu.dwl_pos hu.value hx0 hne]
  refine not_justified_of_repaid_one hP (fun s b hb => ?_) (fun s => (ht s).le) ⟨Classical.arbitrary _, ht _⟩ hj
  rw [Finset.mem_insert, not_or] at hb
  rw [h.other x s b hx0 hx1 hb.1 hb.2, h.other _ s b hl0 hl1 hb.1 hb.2]

end Lex.BareTransfers.IP
