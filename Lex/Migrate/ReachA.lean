import Lex.CostlyTransfers
import Lex.WorldStructure
import Lex.General.CostlyCover

namespace Lex.Migrate.ReachA

open Finset Contract

variable {W : Lex.World} {C : Contract W} {G : Finset W.Being} {l l' : C.Law} {lam : ℝ}

theorem cover_iff_breakpoint {M d : ℝ} (hM : 0 < M) : (lam - 1) * M < d ↔ lam < 1 + d / M :=
  General.CostlyCover.cover_iff_breakpoint hM

theorem holds_on_band {M d : ℝ} (hM : 0 ≤ M) (hd : 3 * M < d) (hlam : lam ≤ 4) : (lam - 1) * M < d :=
  General.CostlyCover.holds_on_band hM hd hlam

theorem fails_at {M d : ℝ} (hM : 0 ≤ M) (hd : d ≤ 3 * M / 100) (hlam : 103 / 100 ≤ lam) : ¬ (lam - 1) * M < d := by
  intro h
  nlinarith

theorem not_justified_states {L : C.State → ℝ} (hT : CostlyTransfers C G lam) (hlam : 1 ≤ lam)
    (hl' : l' ∈ C.feasible) (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hL : ∀ s, lossOf C G l l' s ≤ L s)
    (hcov : ∀ s, (lam - 1) * L s ≤ total C G l' s - total C G l s)
    (hstr : ∃ s, (lam - 1) * L s < total C G l' s - total C G l s) : ¬ C.Justified l :=
  General.CostlyCover.not_justified_bound_of_one_le hT hlam hl' hout (fun _ => rfl) hL hcov hstr

theorem not_justified_of_surplus_reach [Nonempty C.State] {k0 : C.State → ℝ} {x y M : ℝ}
    (hT : CostlyTransfers C G lam) (hlam : 1 ≤ lam) (hl' : l' ∈ C.feasible) (hx : Surplus C G k0 l x)
    (hy : Surplus C G k0 l' y) (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hM : ∀ s, lossOf C G l l' s ≤ M) (hcov : (lam - 1) * M < y - x) : ¬ C.Justified l :=
  not_justified_of_total_costly hT hlam hl' hout hx hy hM hcov

theorem not_justified_of_gain_reach [Nonempty C.State] {d M : ℝ} (hT : CostlyTransfers C G lam) (hlam : 1 ≤ lam)
    (hl' : l' ∈ C.feasible) (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hd : ∀ s, total C G l' s = total C G l s + d) (hM : ∀ s, lossOf C G l l' s ≤ M)
    (hcov : (lam - 1) * M < d) : ¬ C.Justified l :=
  General.CostlyCover.not_justified_gap (D := d) hT (zero_le_one.trans hlam) hl' hout (fun s => by linarith [hd s]) hM
    (by rw [General.CostlyCover.max_sub_one_of_one_le hlam]; exact hcov)

theorem Costlier.not_justified_reach {κ L : C.State → ℝ} (h : Costlier C G l l' κ) (hT : CostlyTransfers C G lam)
    (hlam : 1 ≤ lam) (hl' : l' ∈ C.feasible) (hL : ∀ s, lossOf C G l l' s ≤ L s)
    (hcov : ∀ s, (lam - 1) * L s ≤ κ s) (hstr : ∃ s, (lam - 1) * L s < κ s) : ¬ C.Justified l :=
  not_justified_states hT hlam hl' h.out hL (fun s => by linarith [hcov s, h.cost s])
    (let ⟨s, hs⟩ := hstr; ⟨s, by linarith [h.cost s]⟩)

theorem pair_reach [DecidableEq W.Being] {x y : W.Being} {g L : C.State → ℝ} (hxy : x ≠ y)
    (hT : CostlyTransfers C {x, y} lam) (hlam : 1 ≤ lam) (hl' : l' ∈ C.feasible)
    (hrest : ∀ s b, b ≠ x → b ≠ y → C.welfare l s b ≤ C.welfare l' s b)
    (hg : ∀ s, C.welfare l' s x + C.welfare l' s y = C.welfare l s x + C.welfare l s y + g s)
    (hL : ∀ s, lossOf C {x, y} l l' s ≤ L s) (hcov : ∀ s, (lam - 1) * L s ≤ g s)
    (hstr : ∃ s, (lam - 1) * L s < g s) : ¬ C.Justified l :=
  General.CostlyCover.not_justified_pair (Δ := g) hxy hT (zero_le_one.trans hlam) hl' hrest
    (fun s => by rw [hg s]; ring) hL (by rw [General.CostlyCover.max_sub_one_of_one_le hlam]; exact hcov)
    (by rw [General.CostlyCover.max_sub_one_of_one_le hlam]; exact hstr)

theorem Waste.not_justified_reach {L : C.State → ℝ} (h : Waste C G l l') (hT : CostlyTransfers C G lam)
    (hlam : 1 ≤ lam) (hl' : l' ∈ C.feasible) (hL : ∀ s, lossOf C G l l' s ≤ L s)
    (hcov : ∀ s, (lam - 1) * L s ≤ total C G l' s - total C G l s)
    (hstr : ∃ s, (lam - 1) * L s < total C G l' s - total C G l s) : ¬ C.Justified l :=
  not_justified_states hT hlam hl' h.out hL hcov hstr

theorem not_justified_low (hT : CostlyTransfers C G lam) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hl' : l' ∈ C.feasible) (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hge : ∀ s, total C G l s ≤ total C G l' s) (hgt : ∃ s, total C G l s < total C G l' s) : ¬ C.Justified l :=
  General.CostlyCover.not_justified_upward hT hlam0 hlam1 hl' hout hge hgt

theorem Waste.not_justified_low (h : Waste C G l l') (hT : CostlyTransfers C G lam) (hlam0 : 0 ≤ lam)
    (hlam1 : lam ≤ 1) (hl' : l' ∈ C.feasible) : ¬ C.Justified l :=
  ReachA.not_justified_low hT hlam0 hlam1 hl' h.out h.le h.lt

section Alloc

variable {lX lE : C.Law} {ι : Type*} {I : Finset ι} {base : C.State → ℝ} {v : C.State → ι → ℝ}
  {goX goE : C.State → ι → Prop}

noncomputable def allocGain (I : Finset ι) (v : C.State → ι → ℝ) (goX goE : C.State → ι → Prop) (s : C.State) : ℝ :=
  ∑ i ∈ I, (gated (goE s i) (v s i) - gated (goX s i) (v s i))

theorem alloc_total_sub (hX : Alloc C G lX I base v goX) (hE : Alloc C G lE I base v goE) (s : C.State) :
    total C G lE s - total C G lX s = allocGain I v goX goE s := by
  rw [General.CostlyCover.alloc_rise hX hE, allocGain, Finset.sum_sub_distrib]

theorem alloc_reach {L : C.State → ℝ} (hX : Alloc C G lX I base v goX) (hE : Alloc C G lE I base v goE)
    (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b) (hT : CostlyTransfers C G lam) (hlam : 1 ≤ lam)
    (hf : lE ∈ C.feasible) (hL : ∀ s, lossOf C G lX lE s ≤ L s)
    (hcov : ∀ s, (lam - 1) * L s ≤ allocGain I v goX goE s)
    (hstr : ∃ s, (lam - 1) * L s < allocGain I v goX goE s) : ¬ C.Justified lX :=
  General.CostlyCover.not_justified_bound_of_one_le hT hlam hf hout (alloc_total_sub hX hE) hL hcov hstr

end Alloc

theorem balanced_costly_zero (hlam : lam ≠ 1) {τ : C.State → W.Being → ℝ} {s : C.State}
    (hpaid : paid C G τ s = lam * received C G τ s) (hbal : ∑ b ∈ G, τ s b = 0) : ∀ b ∈ G, τ s b = 0 :=
  General.CostlyCover.balanced_costly_zero hlam hpaid hbal

theorem split_needs_equal (hlam : lam ≠ 1) (hG : G.Nonempty) {lmax : C.Law} {τ : C.State → W.Being → ℝ}
    (hpaid : ∀ s, paid C G τ s = lam * received C G τ s)
    (hsplit : ∀ s, ∀ b ∈ G, C.welfare lmax s b + τ s b = total C G lmax s / G.card) :
    ∀ s, ∀ b ∈ G, τ s b = 0 ∧ C.welfare lmax s b = total C G lmax s / G.card := by
  intro s
  have hn : (G.card : ℝ) ≠ 0 := by exact_mod_cast hG.card_pos.ne'
  have hbal : ∑ b ∈ G, τ s b = 0 := by
    have e : ∀ b ∈ G, τ s b = total C G lmax s / G.card - C.welfare lmax s b := fun b hb => by
      linarith [hsplit s b hb]
    rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hn]
    unfold total
    ring
  have hz := balanced_costly_zero hlam (hpaid s) hbal
  intro b hb
  refine ⟨hz b hb, ?_⟩
  have := hsplit s b hb
  rw [hz b hb, add_zero] at this
  exact this

open WorldStructure in

theorem world_not_justified_of_surplus (w : WorldStructure.World) :
    ∃ D : Set w.W.Being, D.Infinite ∧ ∀ G : Finset w.W.Being, (∀ a ∈ G, a ∈ D) →
      ∀ [Nonempty w.C.State] {k0 : w.C.State → ℝ} {l l' : w.C.Law} {x y M : ℝ}, l' ∈ w.C.feasible →
        Surplus w.C G k0 l x → Surplus w.C G k0 l' y →
        (∀ s b, b ∉ G → w.C.welfare l s b ≤ w.C.welfare l' s b) → (∀ s, lossOf w.C G l l' s ≤ M) →
        (w.p.lam - 1) * M < y - x → ¬ w.C.Justified l := by
  obtain ⟨D, hD, -, hT⟩ := w.costlyTransfers
  exact ⟨D, hD, fun G hG _ _ _ _ _ _ _ hl' hx hy hout hM hcov =>
    not_justified_of_surplus_reach (hT G hG) w.p.one_le_lam hl' hx hy hout hM hcov⟩

open WorldStructure in

theorem world_not_justified_states (w : WorldStructure.World) :
    ∃ D : Set w.W.Being, D.Infinite ∧ ∀ G : Finset w.W.Being, (∀ a ∈ G, a ∈ D) →
      ∀ {l l' : w.C.Law} {L : w.C.State → ℝ}, l' ∈ w.C.feasible →
        (∀ s b, b ∉ G → w.C.welfare l s b ≤ w.C.welfare l' s b) → (∀ s, lossOf w.C G l l' s ≤ L s) →
        (∀ s, (w.p.lam - 1) * L s ≤ total w.C G l' s - total w.C G l s) →
        (∃ s, (w.p.lam - 1) * L s < total w.C G l' s - total w.C G l s) → ¬ w.C.Justified l := by
  obtain ⟨D, hD, -, hT⟩ := w.costlyTransfers
  exact ⟨D, hD, fun G hG _ _ _ hl' hout hL hcov hstr =>
    not_justified_states (hT G hG) w.p.one_le_lam hl' hout hL hcov hstr⟩

end Lex.Migrate.ReachA
