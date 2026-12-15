import Lex.Associations
import Lex.Migrate.CommonB

namespace Lex.Migrate.AssociationsW

open Lex Lex.Associations Lex.Contract Lex.Migrate.CommonB

variable {W : World} {C : Contract W}

theorem forcedAdmission_not_justified_W [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lA lE : C.Law}
    {v c n x0 lam M : ℝ} (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hlE : lE ∈ C.feasible)
    (hA : Contract.Surplus C G k0 lA (x0 + entrySurplus v c n)) (hE : Contract.Surplus C G k0 lE x0)
    (hout : ∀ s b, b ∉ G → C.welfare lA s b ≤ C.welfare lE s b) (hM : ∀ s, lossOf C G lA lE s ≤ M)
    (hcov : max (lam - 1) 0 * M < -entrySurplus v c n) : ¬ C.Justified lA :=
  not_justified_of_gap hT hlam hlE hout (fun s => by rw [hE s, hA s]; ring) hM hcov

theorem noDuty_not_justified_W [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lN lD : C.Law}
    {g V e x0 lam M : ℝ} (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hlD : lD ∈ C.feasible)
    (hN : Contract.Surplus C G k0 lN x0) (hD : Contract.Surplus C G k0 lD (x0 + (min V e - g)))
    (hout : ∀ s b, b ∉ G → C.welfare lN s b ≤ C.welfare lD s b) (hM : ∀ s, lossOf C G lN lD s ≤ M)
    (hcov : max (lam - 1) 0 * M < min V e - g) : ¬ C.Justified lN :=
  not_justified_of_gap hT hlam hlD hout (fun s => by rw [hD s, hN s]; ring) hM hcov

theorem duty_not_justified_W [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lN lD : C.Law}
    {g V e x0 lam M : ℝ} (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hlN : lN ∈ C.feasible)
    (hN : Contract.Surplus C G k0 lN x0) (hD : Contract.Surplus C G k0 lD (x0 + (min V e - g)))
    (hout : ∀ s b, b ∉ G → C.welfare lD s b ≤ C.welfare lN s b) (hM : ∀ s, lossOf C G lD lN s ≤ M)
    (hcov : max (lam - 1) 0 * M < g - min V e) : ¬ C.Justified lD :=
  not_justified_of_gap hT hlam hlN hout (fun s => by rw [hN s, hD s]; ring) hM hcov

theorem noReview_not_justified_W [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lD lR : C.Law}
    {q r L e h x0 lam M : ℝ} (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hlR : lR ∈ C.feasible)
    (hD : Contract.Surplus C G k0 lD (x0 - Courts.noReview q L e))
    (hR : Contract.Surplus C G k0 lR (x0 - Courts.withReview q r L e h))
    (hout : ∀ s b, b ∉ G → C.welfare lD s b ≤ C.welfare lR s b) (hM : ∀ s, lossOf C G lD lR s ≤ M)
    (hcov : max (lam - 1) 0 * M < q * r * min L e - h) : ¬ C.Justified lD :=
  not_justified_of_gap hT hlam hlR hout
    (fun s => by rw [hR s, hD s]; unfold Courts.withReview Courts.noReview; ring) hM hcov

theorem review_not_justified_W [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lD lR : C.Law}
    {q r L e h x0 lam M : ℝ} (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hlD : lD ∈ C.feasible)
    (hD : Contract.Surplus C G k0 lD (x0 - Courts.noReview q L e))
    (hR : Contract.Surplus C G k0 lR (x0 - Courts.withReview q r L e h))
    (hout : ∀ s b, b ∉ G → C.welfare lR s b ≤ C.welfare lD s b) (hM : ∀ s, lossOf C G lR lD s ≤ M)
    (hcov : max (lam - 1) 0 * M < h - q * r * min L e) : ¬ C.Justified lR :=
  not_justified_of_gap hT hlam hlD hout
    (fun s => by rw [hR s, hD s]; unfold Courts.withReview Courts.noReview; ring) hM hcov

theorem summaryExpulsion_not_justified_W [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lS lH : C.Law} {e₀ e₁ V h x0 lam M : ℝ} (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam)
    (hlH : lH ∈ C.feasible) (hS : Contract.Surplus C G k0 lS (x0 - e₀ * V))
    (hH : Contract.Surplus C G k0 lH (x0 - (e₁ * V + h)))
    (hout : ∀ s b, b ∉ G → C.welfare lS s b ≤ C.welfare lH s b) (hM : ∀ s, lossOf C G lS lH s ≤ M)
    (hcov : max (lam - 1) 0 * M < (e₀ - e₁) * V - h) : ¬ C.Justified lS :=
  not_justified_of_gap hT hlam hlH hout (fun s => by rw [hH s, hS s]; ring) hM hcov

theorem nonuniform_not_justified_W [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lQ lC : C.Law}
    {Δ x0 lam M : ℝ} (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hlC : lC ∈ C.feasible)
    (hQ : Contract.Surplus C G k0 lQ (x0 + Δ)) (hC : Contract.Surplus C G k0 lC x0)
    (hout : ∀ s b, b ∉ G → C.welfare lQ s b ≤ C.welfare lC s b) (hM : ∀ s, lossOf C G lQ lC s ≤ M)
    (hcov : max (lam - 1) 0 * M < -Δ) : ¬ C.Justified lQ :=
  not_justified_of_gap hT hlam hlC hout (fun s => by rw [hC s, hQ s]; ring) hM hcov

theorem unfairTerms_not_justified_W [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lX lD : C.Law}
    {d x0 lam M : ℝ} (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hlD : lD ∈ C.feasible)
    (hX : Contract.Surplus C G k0 lX (x0 - d)) (hD : Contract.Surplus C G k0 lD x0)
    (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lD s b) (hM : ∀ s, lossOf C G lX lD s ≤ M)
    (hcov : max (lam - 1) 0 * M < d) : ¬ C.Justified lX :=
  not_justified_of_gap hT hlam hlD hout (fun s => by rw [hD s, hX s]; ring) hM hcov

theorem vetoByStake_not_justified_W [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lV lC : C.Law}
    {E k x0 lam M : ℝ} (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hlC : lC ∈ C.feasible)
    (hV : Contract.Surplus C G k0 lV x0) (hC : Contract.Surplus C G k0 lC (x0 + (E - k)))
    (hout : ∀ s b, b ∉ G → C.welfare lV s b ≤ C.welfare lC s b) (hM : ∀ s, lossOf C G lV lC s ≤ M)
    (hcov : max (lam - 1) 0 * M < E - k) : ¬ C.Justified lV :=
  not_justified_of_gap hT hlam hlC hout (fun s => by rw [hC s, hV s]; ring) hM hcov

end Lex.Migrate.AssociationsW
