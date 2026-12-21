import Lex.Migrate.AxiomsW

namespace Lex.Migrate.PremisesW

open Contract Migrate.AxiomsW LambdaRatios

variable {W : World} {C : Contract W} {G : Finset W.Being} {l l' : C.Law} {lam : ℝ}

theorem costly_shares (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hl : l ∈ C.feasible)
    (hl' : l' ∈ C.feasible) (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hc : ∀ s, max (lam - 1) 0 * lossOf C G l l' s ≤ total C G l' s - total C G l s)
    (hgt : ∃ s, max (lam - 1) 0 * lossOf C G l l' s < total C G l' s - total C G l s) :
    ∃ l'' ∈ C.feasible, C.ParetoBetter l'' l :=
  costly_pareto hT hlam hl hl' hout (fun s => cover_state (hc s)) (let ⟨s, hs⟩ := hgt; ⟨s, cover_state_lt hs⟩)

theorem shareable_of_costly_le_one [Nonempty C.State] {mu : ℝ} (hT : CostlyTransfers C G mu) (h0 : 0 ≤ mu) (h1 : mu ≤ 1) :
    Shareable C G := by
  intro l hl l' hl' hout hlt
  have hm : max (mu - 1) 0 = 0 := max_eq_right (by linarith)
  obtain ⟨s₀⟩ := ‹Nonempty C.State›
  exact costly_shares hT h0 hl hl' hout
    (fun s => by rw [hm, zero_mul]; have := hlt s; unfold total; linarith)
    ⟨s₀, by rw [hm, zero_mul]; have := hlt s₀; unfold total; linarith⟩

noncomputable def varOf (C : Contract W) (G : Finset W.Being) (l l' : C.Law) (s : C.State) : ℝ :=
  ∑ b ∈ G, |C.welfare l' s b - C.welfare l s b|

theorem gainOf_add_lossOf (s : C.State) : gainOf C G l l' s + lossOf C G l l' s = varOf C G l l' s := by
  unfold gainOf lossOf varOf
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rcases le_total (C.welfare l' s b - C.welfare l s b) 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h]; ring
  · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]; ring

theorem lossOf_eq_half (s : C.State) :
    lossOf C G l l' s = (varOf C G l l' s - (total C G l' s - total C G l s)) / 2 := by
  have h1 := gainOf_add_lossOf (C := C) (G := G) (l := l) (l' := l') s
  have h2 := gainOf_sub_lossOf (C := C) (G := G) (l := l) (l' := l') s
  linarith

theorem not_justified_var_W [Nonempty C.State] {D V : ℝ} (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam)
    (hl' : l' ∈ C.feasible) (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hD : ∀ s, D ≤ total C G l' s - total C G l s) (hV : ∀ s, varOf C G l l' s ≤ V)
    (hc : CoverW lam ((V - D) / 2) D) : ¬ C.Justified l :=
  not_justified_W hT hlam hl' hout hD (fun s => by rw [lossOf_eq_half]; linarith [hD s, hV s]) hc

theorem coverV_iff_lt {D V : ℝ} (hlam : 1 ≤ lam) (hDV : D < V) :
    CoverW lam ((V - D) / 2) D ↔ lam < (V + D) / (V - D) := by
  have hp : 0 < V - D := by linarith
  rw [coverW_iff_lt hlam (by linarith), show 1 + D / ((V - D) / 2) = (V + D) / (V - D) by field_simp; ring]

theorem coverV_holds_iff {D V : ℝ} (hDV : D < V) :
    (∀ lam, Admitted lam → CoverW lam ((V - D) / 2) D) ↔ 3 * V < 5 * D := by
  rw [coverW_holds_iff (by linarith)]; constructor <;> intro h <;> linarith

theorem coverV_fails_iff {D V : ℝ} (hDV : D < V) :
    (∀ lam, Admitted lam → ¬ CoverW lam ((V - D) / 2) D) ↔ 203 * D ≤ 3 * V := by
  rw [coverW_fails_iff (by linarith)]; constructor <;> intro h <;> linarith

theorem loss_free {D L : ℝ} (hD : 0 < D) (hL : 0 ≤ L) :
    ∃ d₁ d₂ : ℝ, d₁ + d₂ = D ∧ max (-d₁) 0 + max (-d₂) 0 = L := by
  refine ⟨-L, D + L, by ring, ?_⟩
  rw [neg_neg, max_eq_left hL, max_eq_right (by linarith)]; ring

theorem lossOf_of_signs [DecidableEq W.Being] {A B : Finset W.Being} (hd : Disjoint A B) {s : C.State}
    (hA : ∀ b ∈ A, C.welfare l' s b ≤ C.welfare l s b) (hB : ∀ b ∈ B, C.welfare l s b ≤ C.welfare l' s b) :
    lossOf C (A ∪ B) l l' s = total C A l s - total C A l' s := by
  unfold lossOf total
  rw [Finset.sum_union hd, ← Finset.sum_sub_distrib]
  have h1 : ∑ b ∈ A, max (C.welfare l s b - C.welfare l' s b) 0 = ∑ b ∈ A, (C.welfare l s b - C.welfare l' s b) :=
    Finset.sum_congr rfl fun b hb => max_eq_left (by linarith [hA b hb])
  have h2 : ∑ b ∈ B, max (C.welfare l s b - C.welfare l' s b) 0 = 0 :=
    Finset.sum_eq_zero fun b hb => max_eq_right (by linarith [hB b hb])
  rw [h1, h2, add_zero]

theorem not_justified_signs_W [Nonempty C.State] [DecidableEq W.Being] {A B : Finset W.Being} {gA gB : ℝ} (hd : Disjoint A B)
    (hT : CostlyTransfers C (A ∪ B) lam) (hlam : 0 ≤ lam) (hl' : l' ∈ C.feasible)
    (hout : ∀ s b, b ∉ A ∪ B → C.welfare l s b ≤ C.welfare l' s b)
    (hA : ∀ s, ∀ b ∈ A, C.welfare l' s b ≤ C.welfare l s b) (hB : ∀ s, ∀ b ∈ B, C.welfare l s b ≤ C.welfare l' s b)
    (hgA : ∀ s, total C A l s - total C A l' s = gA) (hgB : ∀ s, total C B l' s - total C B l s = gB)
    (hc : CoverW lam gA (gB - gA)) : ¬ C.Justified l := by
  refine not_justified_W hT hlam hl' hout (fun s => ?_) (fun s => by rw [lossOf_of_signs hd (hA s) (hB s), hgA s]) hc
  have e : ∀ l₀ : C.Law, total C (A ∪ B) l₀ s = total C A l₀ s + total C B l₀ s := fun l₀ => by
    unfold total; rw [Finset.sum_union hd]
  rw [e, e]
  linarith [hgA s, hgB s]

theorem signs_holds_iff {gA gB : ℝ} (hA : 0 < gA) :
    (∀ lam, Admitted lam → CoverW lam gA (gB - gA)) ↔ 4 * gA < gB := by
  rw [coverW_holds_iff hA]; constructor <;> intro h <;> linarith

theorem signs_fails_iff {gA gB : ℝ} (hA : 0 < gA) :
    (∀ lam, Admitted lam → ¬ CoverW lam gA (gB - gA)) ↔ gB ≤ 103 / 100 * gA := by
  rw [coverW_fails_iff hA]; constructor <;> intro h <;> linarith

theorem not_justified_of_redistribution_W (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam)
    (hl' : l' ∈ C.feasible) (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hc : ∀ s, max (lam - 1) 0 * lossOf C G l l' s ≤ total C G l' s - total C G l s)
    (hgt : ∃ s, max (lam - 1) 0 * lossOf C G l l' s < total C G l' s - total C G l s) : ¬ C.Justified l :=
  not_justified_states_W hT hlam hl' hout hc hgt

theorem not_justified_of_surplus_R_W [Nonempty C.State] {κ : C.State → ℝ} {x y L : ℝ}
    (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hl' : l' ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hl : ∀ s, total C G l s = κ s + x) (hl'' : ∀ s, total C G l' s = κ s + y)
    (hL : ∀ s, lossOf C G l l' s ≤ L) (hc : CoverW lam L (y - x)) : ¬ C.Justified l :=
  not_justified_total_W hT hlam hl' hout hl hl'' hL hc

theorem not_justified_of_sure_W (hW : WastefulTransfers C G lam) (hl' : l' ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) {c : W.Being → ℝ}
    (hmean : ∀ b ∈ G, ∑ s ∈ C.states, C.prob s * C.welfare l s b ≤ mass C * c b) {b₀ : W.Being} (hb₀ : b₀ ∈ G)
    (hstrict : ∑ s ∈ C.states, C.prob s * C.welfare l s b₀ < mass C * c b₀)
    (hcost : ∀ s, (lam - 1) * received C G (fun s b => c b - C.welfare l' s b) s ≤ total C G l' s - ∑ b ∈ G, c b)
    (hreach : ∀ s, ∀ b ∈ G, WithinReach C s b (c b)) : ¬ C.Justified l :=
  General.CostlyCover.not_justified_of_sure hW hl' hout hreach hcost hmean hb₀ hstrict

end Lex.Migrate.PremisesW
