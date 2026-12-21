import Lex.CostlyTransfers
import Lex.SharesGain
import Lex.General.CostlyCover

open Finset

namespace Lex

namespace Migrate

namespace CommonB

open Contract

variable {W : World} {C : Contract W}

theorem cover_of_bound {lam M D L : ℝ} (hL0 : 0 ≤ L) (hL : L ≤ M) (hcov : max (lam - 1) 0 * M < D) :
    (lam - 1) * L < D :=
  General.CostlyCover.cover_of_bound hL0 hL hcov

theorem not_justified_of_gap [Nonempty C.State] {G : Finset W.Being} {lX lE : C.Law} {lam M D : ℝ}
    (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hlE : lE ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (hgap : ∀ s, total C G lE s - total C G lX s = D)
    (hM : ∀ s, lossOf C G lX lE s ≤ M) (hcov : max (lam - 1) 0 * M < D) : ¬ C.Justified lX :=
  General.CostlyCover.not_justified_gap hT hlam hlE hout (fun s => (hgap s).ge) hM hcov

theorem cover_iff_lt_breakpoint {lam M D : ℝ} (hlam : 1 ≤ lam) (hM : 0 < M) :
    max (lam - 1) 0 * M < D ↔ lam < 1 + D / M :=
  General.CostlyCover.max_cover_iff_breakpoint hlam hM

theorem cover_zero_iff {lam D : ℝ} : max (lam - 1) 0 * 0 < D ↔ 0 < D := by
  rw [mul_zero]

theorem cover_of_le_one {lam M D : ℝ} (hlam : lam ≤ 1) (hD : 0 < D) : max (lam - 1) 0 * M < D :=
  General.CostlyCover.cover_of_le_one hlam hD

theorem cover_band_iff {M D : ℝ} (hM : 0 ≤ M) :
    (∀ lam : ℝ, 103 / 100 ≤ lam → lam ≤ 4 → max (lam - 1) 0 * M < D) ↔ 3 * M < D := by
  constructor
  · intro h
    have := h 4 (by norm_num) le_rfl
    rw [max_eq_left (by norm_num)] at this
    linarith
  · intro h lam h1 h4
    rw [max_eq_left (by linarith)]
    exact General.CostlyCover.holds_on_band hM h h4

theorem not_justified_of_cover {G : Finset W.Being} {lX lE : C.Law} {lam : ℝ} {Δ : C.State → ℝ}
    (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hlE : lE ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (hΔ : ∀ s, total C G lE s - total C G lX s = Δ s)
    (hcov : ∀ s, (lam - 1) * lossOf C G lX lE s ≤ Δ s) (hgt : ∃ s, (lam - 1) * lossOf C G lX lE s < Δ s) :
    ¬ C.Justified lX :=
  General.CostlyCover.not_justified_rise hT hlam hlE hout hΔ hcov hgt

theorem alloc_not_justified {G : Finset W.Being} {lX lE : C.Law} {ι : Type*} {I : Finset ι}
    {base : C.State → ℝ} {v : C.State → ι → ℝ} {goX goE : C.State → ι → Prop} {lam : ℝ}
    (hX : Alloc C G lX I base v goX) (hE : Alloc C G lE I base v goE)
    (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hlE : lE ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (hcov : ∀ s, (lam - 1) * lossOf C G lX lE s ≤
      ∑ i ∈ I, gated (goE s i) (v s i) - ∑ i ∈ I, gated (goX s i) (v s i))
    (hgt : ∃ s, (lam - 1) * lossOf C G lX lE s <
      ∑ i ∈ I, gated (goE s i) (v s i) - ∑ i ∈ I, gated (goX s i) (v s i)) : ¬ C.Justified lX :=
  General.CostlyCover.not_justified_rise hT hlam hlE hout (General.CostlyCover.alloc_rise hX hE) hcov hgt

theorem jointCost_not_justified [DecidableEq W.Being] [Nonempty C.State] {x y : W.Being} {l l' : C.Law}
    {κ : C.State → ℝ} {c c' lam M : ℝ} (h : JointCost C x y l l' κ (fun _ => c) (fun _ => c')) (hxy : x ≠ y)
    (hT : CostlyTransfers C {x, y} lam) (hlam : 0 ≤ lam) (hf : l' ∈ C.feasible)
    (hM : ∀ s, lossOf C {x, y} l l' s ≤ M) (hcov : max (lam - 1) 0 * M < c - c') : ¬ C.Justified l :=
  General.CostlyCover.not_justified_gap (D := c - c') hT hlam hf (General.CostlyCover.out_pair h.rest)
    (fun s => (General.CostlyCover.JointCost.rise h hxy s).ge) hM hcov

theorem sure_law {G : Finset W.Being} {lE : C.Law} {lam : ℝ} {c : W.Being → ℝ}
    (hT : WastefulTransfers C G lam) (hlE : lE ∈ C.feasible)
    (hreach : ∀ s, ∀ b ∈ G, WithinReach C s b (c b))
    (hpay : ∀ s, (lam - 1) * ∑ b ∈ G, max (c b - C.welfare lE s b) 0 ≤ total C G lE s - ∑ b ∈ G, c b) :
    ∃ l'' ∈ C.feasible, (∀ s, ∀ b ∈ G, C.welfare l'' s b = c b) ∧
      ∀ s b, b ∉ G → C.welfare l'' s b = C.welfare lE s b :=
  General.CostlyCover.sure_law hT hlE hreach hpay

theorem sure_not_justified {G : Finset W.Being} {l lE : C.Law} {lam : ℝ} {c : W.Being → ℝ}
    (hT : WastefulTransfers C G lam) (hlE : lE ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare lE s b)
    (hreach : ∀ s, ∀ b ∈ G, WithinReach C s b (c b))
    (hpay : ∀ s, (lam - 1) * ∑ b ∈ G, max (c b - C.welfare lE s b) 0 ≤ total C G lE s - ∑ b ∈ G, c b)
    (hmean : ∀ b ∈ G, ∑ s ∈ C.states, C.prob s * C.welfare l s b ≤ mass C * c b)
    (hlt : ∃ b0 ∈ G, ∑ s ∈ C.states, C.prob s * C.welfare l s b0 < mass C * c b0) : ¬ C.Justified l :=
  let ⟨_, hb0, hlt0⟩ := hlt
  General.CostlyCover.not_justified_of_sure hT hlE hout hreach hpay hmean hb0 hlt0

theorem risk_not_justified {G : Finset W.Being} {l lE : C.Law} {lam : ℝ} {c : W.Being → ℝ}
    (hT : WastefulTransfers C G lam) (hlE : lE ∈ C.feasible)
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare lE s b)
    (hreach : ∀ s, ∀ b ∈ G, WithinReach C s b (c b))
    (hpay : ∀ s, (lam - 1) * ∑ b ∈ G, max (c b - C.welfare lE s b) 0 ≤ total C G lE s - ∑ b ∈ G, c b)
    (hmean : ∀ b ∈ G, ∑ s ∈ C.states, C.prob s * C.welfare l s b ≤ mass C * c b)
    {b₀ : W.Being} (hb₀ : b₀ ∈ G) {s₁ s₂ : C.State} (hrisk : C.welfare l s₁ b₀ ≠ C.welfare l s₂ b₀) :
    ¬ C.Justified l :=
  General.CostlyCover.not_justified_of_risk hT hlE hout hreach hpay hmean hb₀ hrisk

namespace CostlyToyP

def Moves (lam : ℝ) : Set (ℝ × ℝ) := {d | ∃ r s : ℝ, 0 ≤ r ∧ 0 ≤ s ∧ d = (s - lam * r, r - lam * s)}

def Reached (g m lam : ℝ) : Set (ℝ × ℝ) := {v | ∃ d ∈ Moves lam, v = (0, 0) + d ∨ v = (g, -m) + d}

def ParetoAbove (v w : ℝ × ℝ) : Prop := w.1 ≤ v.1 ∧ w.2 ≤ v.2 ∧ (w.1 < v.1 ∨ w.2 < v.2)

theorem moves_add {lam : ℝ} {d e : ℝ × ℝ} (hd : d ∈ Moves lam) (he : e ∈ Moves lam) : d + e ∈ Moves lam :=
  Contract.CostlyToy.moves_add hd he

theorem reached_add {g m lam : ℝ} {v e : ℝ × ℝ} (hv : v ∈ Reached g m lam) (he : e ∈ Moves lam) :
    v + e ∈ Reached g m lam := by
  obtain ⟨d, hd, rfl | rfl⟩ := hv
  · exact ⟨d + e, moves_add hd he, Or.inl (add_assoc _ _ _)⟩
  · exact ⟨d + e, moves_add hd he, Or.inr (add_assoc _ _ _)⟩

theorem pareto_iff {g m lam : ℝ} (hlam : 1 ≤ lam) (hm : 0 < m) :
    (∃ v ∈ Reached g m lam, ParetoAbove v (0, 0)) ↔ lam * m < g := by
  constructor
  · rintro ⟨v, ⟨d, ⟨r, s, hr, hs, rfl⟩, rfl | rfl⟩, h1, h2, h3⟩
    · simp only [Prod.fst_add, Prod.snd_add] at h1 h2 h3
      have k1 := mul_nonneg (sub_nonneg.2 hlam) hr
      have k2 := mul_nonneg (sub_nonneg.2 hlam) hs
      exfalso
      rcases h3 with h3 | h3 <;> nlinarith
    · simp only [Prod.fst_add, Prod.snd_add] at h1 h2 h3
      by_contra hge'
      have hge : g ≤ lam * m := not_lt.1 hge'

      have hr' : m + lam * s ≤ r := by linarith
      have hlr : lam * (m + lam * s) ≤ lam * r := mul_le_mul_of_nonneg_left hr' (by linarith)
      have hss : 0 ≤ (lam * lam - 1) * s := mul_nonneg (by nlinarith) hs
      rcases h3 with h3 | h3
      · nlinarith
      · have hlr' : lam * (m + lam * s) < lam * r := mul_lt_mul_of_pos_left (by linarith) (by linarith)
        nlinarith
  · intro h
    refine ⟨(g, -m) + (0 - lam * m, m - lam * 0), ⟨_, ⟨m, 0, hm.le, le_refl _, rfl⟩, Or.inr rfl⟩, ?_⟩
    show (0 : ℝ) ≤ g + (0 - lam * m) ∧ (0 : ℝ) ≤ -m + (m - lam * 0) ∧
      ((0 : ℝ) < g + (0 - lam * m) ∨ (0 : ℝ) < -m + (m - lam * 0))
    exact ⟨by linarith, by linarith, Or.inl (by linarith)⟩

theorem choosers_split {g m : ℝ} (hm : 0 < m) (hmg : m < g) :
    Chooser id ∧ Chooser (fun x => min x 0) ∧ id (0 : ℝ) + id 0 < id g + id (-m) ∧
      min g 0 + min (-m) 0 < min (0 : ℝ) 0 + min 0 0 := by
  refine ⟨chooser_id, chooser_min 0, by simp only [id]; linarith, ?_⟩
  rw [min_eq_right (by linarith : (0 : ℝ) ≤ g), min_eq_left (by linarith : -m ≤ 0), min_self]
  linarith

end CostlyToyP

end CommonB

end Migrate

end Lex
