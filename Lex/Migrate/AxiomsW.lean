import Lex.LambdaRatios
import Lex.General.CostlyCover

open Finset

namespace Lex.Migrate.AxiomsW

open Contract LambdaRatios

section Cover

def CoverW (lam L D : ℝ) : Prop := max (lam - 1) 0 * L < D

variable {lam L D : ℝ}

theorem CoverW.pos (h : CoverW lam L D) (hL : 0 ≤ L) : 0 < D :=
  lt_of_le_of_lt (mul_nonneg (le_max_right _ _) hL) h

theorem coverW_no_loss (hD : 0 < D) : CoverW lam 0 D := by unfold CoverW; rw [mul_zero]; exact hD

theorem coverW_of_le_one (hlam : lam ≤ 1) (hD : 0 < D) : CoverW lam L D :=
  General.CostlyCover.cover_of_le_one hlam hD

theorem coverW_le_one_iff (hlam : lam ≤ 1) : CoverW lam L D ↔ 0 < D := by
  unfold CoverW; rw [max_eq_right (by linarith), zero_mul]

theorem coverW_iff_passes (hlam : 1 ≤ lam) : CoverW lam L D ↔ Passes lam (D + L) L := by
  unfold CoverW Passes; rw [max_eq_left (by linarith)]
  constructor <;> intro h <;> nlinarith

theorem coverW_iff_lt (hlam : 1 ≤ lam) (hL : 0 < L) : CoverW lam L D ↔ lam < 1 + D / L :=
  General.CostlyCover.max_cover_iff_breakpoint hlam hL

theorem coverW_holds_iff (hL : 0 < L) : (∀ lam, Admitted lam → CoverW lam L D) ↔ 3 * L < D := by
  have e : (∀ lam, Admitted lam → CoverW lam L D) ↔ (∀ lam, Admitted lam → Passes lam (D + L) L) :=
    forall_congr' fun lam => imp_congr_right fun h => coverW_iff_passes (by linarith [h.1])
  rw [e, holds_iff hL, lt_div_iff₀ hL]
  constructor <;> intro h <;> linarith

theorem coverW_fails_iff (hL : 0 < L) : (∀ lam, Admitted lam → ¬ CoverW lam L D) ↔ D ≤ 3 * L / 100 := by
  have e : (∀ lam, Admitted lam → ¬ CoverW lam L D) ↔ (∀ lam, Admitted lam → ¬ Passes lam (D + L) L) :=
    forall_congr' fun lam => imp_congr_right fun h => not_congr (coverW_iff_passes (by linarith [h.1]))
  rw [e, fails_iff hL, div_le_iff₀ hL]
  constructor <;> intro h <;> linarith

theorem CoverW.anti {mu : ℝ} (h : CoverW lam L D) (hL : 0 ≤ L) (hle : mu ≤ lam) : CoverW mu L D :=
  lt_of_le_of_lt (mul_le_mul_of_nonneg_right (max_le_max (by linarith) le_rfl) hL) h

end Cover

section General

variable {W : World} {C : Contract W} {G : Finset W.Being} {l l' : C.Law} {lam : ℝ}

theorem cover_state {s : C.State} (h : max (lam - 1) 0 * lossOf C G l l' s ≤ total C G l' s - total C G l s) :
    lam * lossOf C G l l' s ≤ gainOf C G l l' s :=
  (cover_iff_total s).2 (General.CostlyCover.cover_le_of_bound (lossOf_nonneg s) le_rfl h)

theorem cover_state_lt {s : C.State} (h : max (lam - 1) 0 * lossOf C G l l' s < total C G l' s - total C G l s) :
    lam * lossOf C G l l' s < gainOf C G l l' s :=
  (cover_lt_iff_total s).2 (General.CostlyCover.cover_of_bound (lossOf_nonneg s) le_rfl h)

theorem not_justified_states_W (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hl' : l' ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hc : ∀ s, max (lam - 1) 0 * lossOf C G l l' s ≤ total C G l' s - total C G l s)
    (hgt : ∃ s, max (lam - 1) 0 * lossOf C G l l' s < total C G l' s - total C G l s) : ¬ C.Justified l :=
  General.CostlyCover.not_justified_bound (L := lossOf C G l l') hT hlam hl' hout (fun _ => rfl) (fun _ => le_rfl)
    hc hgt

theorem not_justified_W [Nonempty C.State] {L D : ℝ} (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam)
    (hl' : l' ∈ C.feasible) (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hD : ∀ s, D ≤ total C G l' s - total C G l s) (hL : ∀ s, lossOf C G l l' s ≤ L) (hc : CoverW lam L D) :
    ¬ C.Justified l :=
  General.CostlyCover.not_justified_gap hT hlam hl' hout hD hL hc

theorem not_justified_total_W [Nonempty C.State] {κ : C.State → ℝ} {x y L : ℝ} (hT : CostlyTransfers C G lam)
    (hlam : 0 ≤ lam) (hl' : l' ∈ C.feasible) (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hl : ∀ s, total C G l s = κ s + x) (hl'' : ∀ s, total C G l' s = κ s + y)
    (hL : ∀ s, lossOf C G l l' s ≤ L) (hc : CoverW lam L (y - x)) : ¬ C.Justified l :=
  not_justified_W hT hlam hl' hout (fun s => by rw [hl s, hl'' s]; linarith) hL hc

theorem not_justified_surplus_W [Nonempty C.State] {k0 : C.State → ℝ} {x y L : ℝ} (hT : CostlyTransfers C G lam)
    (hlam : 0 ≤ lam) (hl' : l' ∈ C.feasible) (hx : Surplus C G k0 l x) (hy : Surplus C G k0 l' y)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hL : ∀ s, lossOf C G l l' s ≤ L) (hc : CoverW lam L (y - x)) : ¬ C.Justified l :=
  not_justified_total_W hT hlam hl' hout hx hy hL hc

theorem Waste.not_justified_upward {mu : ℝ} (h : Waste C G l l') (hT : CostlyTransfers C G mu) (hmu0 : 0 ≤ mu)
    (hmu1 : mu ≤ 1) (hl' : l' ∈ C.feasible) : ¬ C.Justified l :=
  General.CostlyCover.not_justified_upward hT hmu0 hmu1 hl' h.out h.le h.lt

theorem not_justified_total_upward [Nonempty C.State] {κ : C.State → ℝ} {x y mu : ℝ}
    (hT : CostlyTransfers C G mu) (hmu0 : 0 ≤ mu) (hmu1 : mu ≤ 1) (hl' : l' ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hl : ∀ s, total C G l s = κ s + x) (hl'' : ∀ s, total C G l' s = κ s + y) (hxy : x < y) : ¬ C.Justified l := by
  obtain ⟨s₀⟩ := ‹Nonempty C.State›
  exact Waste.not_justified_upward ⟨hout, fun s => by rw [hl s, hl'' s]; linarith,
    ⟨s₀, by rw [hl s₀, hl'' s₀]; linarith⟩⟩ hT hmu0 hmu1 hl'

end General

section Sure

variable {W : World} {C : Contract W} {G : Finset W.Being} {l l' : C.Law} {lam : ℝ}

theorem not_justified_of_risk_W (hW : WastefulTransfers C G lam) (hl' : l' ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) {c : W.Being → ℝ}
    (hmean : ∀ b ∈ G, ∑ s ∈ C.states, C.prob s * C.welfare l s b ≤ mass C * c b)
    (hcost : ∀ s, (lam - 1) * received C G (fun s b => c b - C.welfare l' s b) s ≤ total C G l' s - ∑ b ∈ G, c b)
    (hreach : ∀ s, ∀ b ∈ G, WithinReach C s b (c b)) {b₀ : W.Being} (hb₀ : b₀ ∈ G) {s₁ s₂ : C.State}
    (hrisk : C.welfare l s₁ b₀ ≠ C.welfare l s₂ b₀) : ¬ C.Justified l :=
  General.CostlyCover.not_justified_of_risk hW hl' hout hreach hcost hmean hb₀ hrisk

theorem sure_cover_of_bound {c : W.Being → ℝ} {τ0 R : ℝ} (hlam : 1 ≤ lam) (hsure : ∀ s, total C G l' s = τ0)
    (hR : ∀ s, received C G (fun s b => c b - C.welfare l' s b) s ≤ R) (hb : (lam - 1) * R ≤ τ0 - ∑ b ∈ G, c b) :
    ∀ s, (lam - 1) * received C G (fun s b => c b - C.welfare l' s b) s ≤ total C G l' s - ∑ b ∈ G, c b :=
  fun s => by rw [hsure s]; exact le_trans (mul_le_mul_of_nonneg_left (hR s) (by linarith)) hb

theorem sure_cover_of_le_one {c : W.Being → ℝ} (hlam : lam ≤ 1) (hsum : ∀ s, ∑ b ∈ G, c b ≤ total C G l' s) :
    ∀ s, (lam - 1) * received C G (fun s b => c b - C.welfare l' s b) s ≤ total C G l' s - ∑ b ∈ G, c b :=
  fun s => le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) (received_nonneg _ s)) (by linarith [hsum s])

end Sure

section Restated

variable {W : World} {C : Contract W} {G : Finset W.Being} {l l' : C.Law} {lam : ℝ}

theorem Waste.not_justified_W (h : Waste C G l l') (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam)
    (hf : l' ∈ C.feasible) (hc : ∀ s, max (lam - 1) 0 * lossOf C G l l' s ≤ total C G l' s - total C G l s)
    (hgt : ∃ s, max (lam - 1) 0 * lossOf C G l l' s < total C G l' s - total C G l s) : ¬ C.Justified l :=
  not_justified_states_W hT hlam hf h.out hc hgt

theorem Transfers.not_justified_of_total_W [Nonempty C.State] {κ : C.State → ℝ} {x y L : ℝ}
    (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hl' : l' ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hl : ∀ s, total C G l s = κ s + x) (hl'' : ∀ s, total C G l' s = κ s + y)
    (hL : ∀ s, lossOf C G l l' s ≤ L) (hc : CoverW lam L (y - x)) : ¬ C.Justified l :=
  not_justified_total_W hT hlam hl' hout hl hl'' hL hc

theorem Transfers.not_justified_of_surplus_W [Nonempty C.State] {k0 : C.State → ℝ} {x y L : ℝ}
    (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hl' : l' ∈ C.feasible) (hx : Surplus C G k0 l x)
    (hy : Surplus C G k0 l' y) (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hL : ∀ s, lossOf C G l l' s ≤ L) (hc : CoverW lam L (y - x)) : ¬ C.Justified l :=
  not_justified_surplus_W hT hlam hl' hx hy hout hL hc

theorem Transfers.not_justified_of_loss_W [Nonempty C.State] {k0 : C.State → ℝ} {x L₀ L₀' L : ℝ}
    (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hl' : l' ∈ C.feasible) (hl : Surplus C G k0 l (x - L₀))
    (hlS : Surplus C G k0 l' (x - L₀')) (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hL : ∀ s, lossOf C G l l' s ≤ L) (hc : CoverW lam L (L₀ - L₀')) : ¬ C.Justified l :=
  not_justified_surplus_W hT hlam hl' hl hlS hout hL (by unfold CoverW at hc ⊢; linarith)

theorem Transfers.not_justified_of_per_item_W [Nonempty C.State] {k0 : C.State → ℝ} {x n w w' L : ℝ}
    (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hl' : l' ∈ C.feasible) (hl : Surplus C G k0 l (x + n * w))
    (hlS : Surplus C G k0 l' (x + n * w')) (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hL : ∀ s, lossOf C G l l' s ≤ L) (hc : CoverW lam L (n * (w' - w))) : ¬ C.Justified l :=
  not_justified_surplus_W hT hlam hl' hl hlS hout hL (by unfold CoverW at hc ⊢; linarith)

theorem SocialCost.not_justified_W [Nonempty C.State] {κ : C.State → ℝ} {x y L : ℝ}
    (h : SocialCost C G l l' κ x y) (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hf : l' ∈ C.feasible)
    (hL : ∀ s, lossOf C G l l' s ≤ L) (hc : CoverW lam L (x - y)) : ¬ C.Justified l :=
  not_justified_total_W (x := -x) (y := -y) hT hlam hf h.out (fun s => by rw [h.total_l s]; ring)
    (fun s => by rw [h.total_l' s]; ring) hL (by unfold CoverW at hc ⊢; linarith)

theorem costlier_not_justified_W [Nonempty C.State] {κ : C.State → ℝ} {x y L : ℝ}
    (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hl' : l' ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hl : ∀ s, total C G l s = κ s - x) (hlc : ∀ s, total C G l' s = κ s - y)
    (hL : ∀ s, lossOf C G l l' s ≤ L) (hc : CoverW lam L (x - y)) : ¬ C.Justified l :=
  not_justified_total_W (x := -x) (y := -y) hT hlam hl' hout (fun s => by rw [hl s]; ring)
    (fun s => by rw [hlc s]; ring) hL (by unfold CoverW at hc ⊢; linarith)

theorem Costlier.not_justified_W {κ : C.State → ℝ} (h : Costlier C G l l' κ) (hT : CostlyTransfers C G lam)
    (hlam : 0 ≤ lam) (hf : l' ∈ C.feasible) (hc : ∀ s, max (lam - 1) 0 * lossOf C G l l' s ≤ κ s)
    (hgt : ∃ s, max (lam - 1) 0 * lossOf C G l l' s < κ s) : ¬ C.Justified l :=
  not_justified_states_W hT hlam hf h.out (fun s => by linarith [hc s, h.cost s])
    (let ⟨s, hs⟩ := hgt; ⟨s, by linarith [h.cost s]⟩)

theorem Burns.not_justified_W {lX lE : C.Law} {L : C.State → ℝ} (h : Burns C G lX lE L)
    (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hf : lE ∈ C.feasible)
    (hc : ∀ s, max (lam - 1) 0 * lossOf C G lX lE s ≤ L s)
    (hgt : ∃ s, max (lam - 1) 0 * lossOf C G lX lE s < L s) : ¬ C.Justified lX :=
  not_justified_states_W hT hlam hf h.out (fun s => by rw [h.total_eq s]; linarith [hc s])
    (let ⟨s, hs⟩ := hgt; ⟨s, by rw [h.total_eq s]; linarith⟩)

theorem Burns.not_justified_of_no_loss {lX lE : C.Law} {L : C.State → ℝ} (h : Burns C G lX lE L)
    (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hf : lE ∈ C.feasible)
    (hno : ∀ s, ∀ b ∈ G, C.welfare lX s b ≤ C.welfare lE s b) : ¬ C.Justified lX := by
  have h0 : ∀ s, lossOf C G lX lE s = 0 := fun s =>
    Finset.sum_eq_zero fun b hb => max_eq_right (sub_nonpos.2 (hno s b hb))
  exact Burns.not_justified_W h hT hlam hf (fun s => by rw [h0 s, mul_zero]; exact h.cost_nonneg s)
    (let ⟨s, hs⟩ := h.cost_pos; ⟨s, by rw [h0 s, mul_zero]; exact hs⟩)

open Selection in

theorem Selects.not_justified_W {ι : Type*} {I : Finset ι} {w v : ι → ℝ} {κ : C.State → ℝ} {d : ι → Bool}
    (h : Selects C G I w v κ l d) (h' : Selects C G I w v κ l' (best v))
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam)
    (hf : l' ∈ C.feasible)
    (hc : ∀ s, max (lam - 1) 0 * lossOf C G l l' s ≤ gain I w v (best v) - gain I w v d)
    (hgt : ∃ s, max (lam - 1) 0 * lossOf C G l l' s < gain I w v (best v) - gain I w v d) : ¬ C.Justified l :=
  not_justified_states_W hT hlam hf hout (fun s => by rw [h.total_eq s, h'.total_eq s]; linarith [hc s])
    (let ⟨s, hs⟩ := hgt; ⟨s, by rw [h.total_eq s, h'.total_eq s]; linarith⟩)

section Alloc

variable {ι : Type*} {I : Finset ι} {base : C.State → ℝ} {v : C.State → ι → ℝ} {goX goE ok : C.State → ι → Prop}

theorem Alloc.rise {lX lE : C.Law} (hX : Alloc C G lX I base v goX) (hE : Alloc C G lE I base v goE) (s : C.State) :
    total C G lE s - total C G lX s = ∑ i ∈ I, gated (goE s i) (v s i) - ∑ i ∈ I, gated (goX s i) (v s i) :=
  General.CostlyCover.alloc_rise hX hE s

theorem Alloc.not_justified_of_W {lX lE : C.Law} (hX : Alloc C G lX I base v goX) (hE : Alloc C G lE I base v goE)
    (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b) (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam)
    (hf : lE ∈ C.feasible)
    (hc : ∀ s, max (lam - 1) 0 * lossOf C G lX lE s ≤
      ∑ i ∈ I, gated (goE s i) (v s i) - ∑ i ∈ I, gated (goX s i) (v s i))
    (hgt : ∃ s, max (lam - 1) 0 * lossOf C G lX lE s <
      ∑ i ∈ I, gated (goE s i) (v s i) - ∑ i ∈ I, gated (goX s i) (v s i)) : ¬ C.Justified lX :=
  not_justified_states_W hT hlam hf hout (fun s => by rw [Alloc.rise hX hE s]; exact hc s)
    (let ⟨s, hs⟩ := hgt; ⟨s, by rw [Alloc.rise hX hE s]; exact hs⟩)

theorem Alloc.not_justified_W {lX lE : C.Law} (hX : Alloc C G lX I base v goX)
    (hE : Alloc C G lE I base v fun s i => 0 < v s i) (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hf : lE ∈ C.feasible)
    (hc : ∀ s, max (lam - 1) 0 * lossOf C G lX lE s ≤
      ∑ i ∈ I, gated (0 < v s i) (v s i) - ∑ i ∈ I, gated (goX s i) (v s i))
    (hgt : ∃ s, max (lam - 1) 0 * lossOf C G lX lE s <
      ∑ i ∈ I, gated (0 < v s i) (v s i) - ∑ i ∈ I, gated (goX s i) (v s i)) : ¬ C.Justified lX :=
  Alloc.not_justified_of_W hX hE hout hT hlam hf hc hgt

theorem Sorting.not_justified_W {lX lE : C.Law} (_hS : Sorting v ok) (hX : Alloc C G lX I base v goX)
    (hE : Alloc C G lE I base v ok) (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hf : lE ∈ C.feasible)
    (hc : ∀ s, max (lam - 1) 0 * lossOf C G lX lE s ≤
      ∑ i ∈ I, gated (ok s i) (v s i) - ∑ i ∈ I, gated (goX s i) (v s i))
    (hgt : ∃ s, max (lam - 1) 0 * lossOf C G lX lE s <
      ∑ i ∈ I, gated (ok s i) (v s i) - ∑ i ∈ I, gated (goX s i) (v s i)) : ¬ C.Justified lX :=
  Alloc.not_justified_of_W hX hE hout hT hlam hf hc hgt

theorem Sorting.all_not_justified_W {lX lE : C.Law} (_hS : Sorting v ok)
    (hX : Alloc C G lX I base v fun _ _ => True) (hE : Alloc C G lE I base v ok)
    (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hf : lE ∈ C.feasible)
    (hc : ∀ s, max (lam - 1) 0 * lossOf C G lX lE s ≤
      ∑ i ∈ I, gated (ok s i) (v s i) - ∑ i ∈ I, gated True (v s i))
    (hgt : ∃ s, max (lam - 1) 0 * lossOf C G lX lE s <
      ∑ i ∈ I, gated (ok s i) (v s i) - ∑ i ∈ I, gated True (v s i)) : ¬ C.Justified lX :=
  Alloc.not_justified_of_W hX hE hout hT hlam hf hc hgt

theorem Sorting.none_not_justified_W {lX lE : C.Law} (_hS : Sorting v ok)
    (hX : Alloc C G lX I base v fun _ _ => False) (hE : Alloc C G lE I base v ok)
    (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hf : lE ∈ C.feasible)
    (hc : ∀ s, max (lam - 1) 0 * lossOf C G lX lE s ≤
      ∑ i ∈ I, gated (ok s i) (v s i) - ∑ i ∈ I, gated False (v s i))
    (hgt : ∃ s, max (lam - 1) 0 * lossOf C G lX lE s <
      ∑ i ∈ I, gated (ok s i) (v s i) - ∑ i ∈ I, gated False (v s i)) : ¬ C.Justified lX :=
  Alloc.not_justified_of_W hX hE hout hT hlam hf hc hgt

end Alloc

section Pairs

variable [DecidableEq W.Being] {x y : W.Being}

theorem JointCost.not_justified_W {κ c c' : C.State → ℝ} (h : JointCost C x y l l' κ c c') (hxy : x ≠ y)
    (hT : CostlyTransfers C {x, y} lam) (hlam : 0 ≤ lam) (hf : l' ∈ C.feasible)
    (hc : ∀ s, max (lam - 1) 0 * lossOf C {x, y} l l' s ≤ c s - c' s)
    (hgt : ∃ s, max (lam - 1) 0 * lossOf C {x, y} l l' s < c s - c' s) : ¬ C.Justified l :=
  General.CostlyCover.not_justified_pair (Δ := fun s => c s - c' s) (L := lossOf C {x, y} l l') hxy hT hlam hf
    h.rest (fun s => show _ = c s - c' s by rw [h.pair s, h.pair' s]; ring) (fun _ => le_rfl) hc hgt

theorem not_justified_of_pairTotal_W (hxy : x ≠ y) (hT : CostlyTransfers C {x, y} lam) (hlam : 0 ≤ lam)
    (hl' : l' ∈ C.feasible) (hrest : ∀ s b, b ≠ x → b ≠ y → C.welfare l s b ≤ C.welfare l' s b)
    (hc : ∀ s, max (lam - 1) 0 * lossOf C {x, y} l l' s ≤
      (C.welfare l' s x + C.welfare l' s y) - (C.welfare l s x + C.welfare l s y))
    (hgt : ∃ s, max (lam - 1) 0 * lossOf C {x, y} l l' s <
      (C.welfare l' s x + C.welfare l' s y) - (C.welfare l s x + C.welfare l s y)) : ¬ C.Justified l :=
  General.CostlyCover.not_justified_pair (L := lossOf C {x, y} l l') hxy hT hlam hl' hrest (fun _ => rfl)
    (fun _ => le_rfl) hc hgt

theorem JointCost.not_justified_of_mean_W {κ c c' : C.State → ℝ} (h : JointCost C x y l l' κ c c') (_hxy : x ≠ y)
    (hW : WastefulTransfers C {x, y} lam) (hf : l' ∈ C.feasible) {p : W.Being → ℝ}
    (hmean : ∀ b ∈ ({x, y} : Finset W.Being), ∑ s ∈ C.states, C.prob s * C.welfare l s b ≤ mass C * p b)
    (hcost : ∀ s, (lam - 1) * received C {x, y} (fun s b => p b - C.welfare l' s b) s ≤
      total C {x, y} l' s - ∑ b ∈ ({x, y} : Finset W.Being), p b)
    (hreach : ∀ s, ∀ b ∈ ({x, y} : Finset W.Being), WithinReach C s b (p b)) {s₁ s₂ : C.State}
    (hrisk : C.welfare l s₁ x ≠ C.welfare l s₂ x) : ¬ C.Justified l := by
  refine not_justified_of_risk_W hW hf (fun s b hb => ?_) hmean hcost hreach (by simp) hrisk
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
  exact h.rest s b hb.1 hb.2

end Pairs

end Restated

end Lex.Migrate.AxiomsW
