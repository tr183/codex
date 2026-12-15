import Lex.EqualityII
import Lex.Migrate.CommonB

namespace Lex.Migrate.EqualityIIW

open Lex.Contract Lex.Migrate.CommonB

variable {W : World} {C : Contract W}

theorem stuck_not_justified_W [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lN lM : C.Law}
    {x0 Sbad Sgood K lam M : ℝ} (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hlM : lM ∈ C.feasible)
    (hN : Contract.Surplus C G k0 lN (x0 + Sbad)) (hMs : Contract.Surplus C G k0 lM (x0 + Sgood - K))
    (hout : ∀ s b, b ∉ G → C.welfare lN s b ≤ C.welfare lM s b) (hM : ∀ s, lossOf C G lN lM s ≤ M)
    (hcov : max (lam - 1) 0 * M < Sgood - K - Sbad) : ¬ C.Justified lN :=
  not_justified_of_gap hT hlam hlM hout (fun s => by rw [hMs s, hN s]; ring) hM hcov

theorem permanentPreference_not_justified_W [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lP lM : C.Law} {x0 Sp Sgood K lam M : ℝ} (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam)
    (hlM : lM ∈ C.feasible) (hP : Contract.Surplus C G k0 lP (x0 + Sp))
    (hMs : Contract.Surplus C G k0 lM (x0 + Sgood - K))
    (hout : ∀ s b, b ∉ G → C.welfare lP s b ≤ C.welfare lM s b) (hM : ∀ s, lossOf C G lP lM s ≤ M)
    (hcov : max (lam - 1) 0 * M < Sgood - K - Sp) : ¬ C.Justified lP :=
  not_justified_of_gap hT hlam hlM hout (fun s => by rw [hMs s, hP s]; ring) hM hcov

theorem proxy_not_justified_W [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lZ lA : C.Law}
    {ι : Type*} {I : Finset ι} {θ : ι → ℝ} {c x0 lam M : ℝ} {d d' : ι → Bool} (hT : CostlyTransfers C G lam)
    (hlam : 0 ≤ lam) (hA : lA ∈ C.feasible) (hZ : Contract.Surplus C G k0 lZ (x0 + Lex.matchSurplus I θ c d))
    (hAs : Contract.Surplus C G k0 lA (x0 + Lex.matchSurplus I θ c d'))
    (hout : ∀ s b, b ∉ G → C.welfare lZ s b ≤ C.welfare lA s b) (hM : ∀ s, lossOf C G lZ lA s ≤ M)
    (hcov : max (lam - 1) 0 * M < Lex.matchSurplus I θ c d' - Lex.matchSurplus I θ c d) : ¬ C.Justified lZ :=
  not_justified_of_gap hT hlam hA hout (fun s => by rw [hAs s, hZ s]; ring) hM hcov

theorem groupTarget_not_justified_W [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lG lI : C.Law}
    {ι κ : Type*} {I : Finset ι} {θ : ι → ℝ} {c x0 lam M : ℝ} (g : ι → κ) (D : κ → Bool)
    (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hlI : lI ∈ C.feasible)
    (hG : Contract.Surplus C G k0 lG (x0 + Lex.matchSurplus I θ c (fun i => D (g i))))
    (hI : Contract.Surplus C G k0 lI (x0 + Lex.matchSurplus I θ c (fun i => decide (c ≤ θ i))))
    (hout : ∀ s b, b ∉ G → C.welfare lG s b ≤ C.welfare lI s b) (hM : ∀ s, lossOf C G lG lI s ≤ M)
    (hcov : max (lam - 1) 0 * M <
      Lex.matchSurplus I θ c (fun i => decide (c ≤ θ i)) - Lex.matchSurplus I θ c (fun i => D (g i))) :
    ¬ C.Justified lG :=
  proxy_not_justified_W hT hlam hlI hG hI hout hM hcov

theorem proxyByGroup_not_justified_W [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lZ lI : C.Law}
    {ι : Type*} {I : Finset ι} {θ : ι → ℝ} {c x0 lam M : ℝ} {d : ι → Bool}
    (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hlI : lI ∈ C.feasible)
    (hZ : Contract.Surplus C G k0 lZ (x0 + Lex.matchSurplus I θ c d))
    (hI : Contract.Surplus C G k0 lI (x0 + Lex.matchSurplus I θ c (fun i => decide (c ≤ θ i))))
    (hout : ∀ s b, b ∉ G → C.welfare lZ s b ≤ C.welfare lI s b) (hM : ∀ s, lossOf C G lZ lI s ≤ M)
    (hcov : max (lam - 1) 0 * M < Lex.matchSurplus I θ c (fun i => decide (c ≤ θ i)) - Lex.matchSurplus I θ c d) :
    ¬ C.Justified lZ :=
  proxy_not_justified_W hT hlam hlI hZ hI hout hM hcov

theorem unconditionalDuty_not_justified_W [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lU lR : C.Law} {ι : Type*} {I : Finset ι} {gain cost : ι → ℝ} {x0 lam M : ℝ} (hT : CostlyTransfers C G lam)
    (hlam : 0 ≤ lam) (hR : lR ∈ C.feasible)
    (hU : Contract.Surplus C G k0 lU (x0 + Lex.matchSurplus I (fun i => gain i - cost i) 0 (fun _ => true)))
    (hRs : Contract.Surplus C G k0 lR
      (x0 + Lex.matchSurplus I (fun i => gain i - cost i) 0 (fun i => decide (0 ≤ gain i - cost i))))
    (hout : ∀ s b, b ∉ G → C.welfare lU s b ≤ C.welfare lR s b) (hM : ∀ s, lossOf C G lU lR s ≤ M)
    (hcov : max (lam - 1) 0 * M <
      Lex.matchSurplus I (fun i => gain i - cost i) 0 (fun i => decide (0 ≤ gain i - cost i)) -
        Lex.matchSurplus I (fun i => gain i - cost i) 0 (fun _ => true)) : ¬ C.Justified lU :=
  proxy_not_justified_W hT hlam hR hU hRs hout hM hcov

theorem kindAccommodation_not_justified_W [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lK lR : C.Law} {ι : Type*} {I : Finset ι} {gain cost : ι → ℝ} {x0 lam M : ℝ} (kindOf : ι → Kind)
    (D : Kind → Bool) (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hR : lR ∈ C.feasible)
    (hK : Contract.Surplus C G k0 lK
      (x0 + Lex.matchSurplus I (fun i => gain i - cost i) 0 (fun i => D (kindOf i))))
    (hRs : Contract.Surplus C G k0 lR
      (x0 + Lex.matchSurplus I (fun i => gain i - cost i) 0 (fun i => decide (0 ≤ gain i - cost i))))
    (hout : ∀ s b, b ∉ G → C.welfare lK s b ≤ C.welfare lR s b) (hM : ∀ s, lossOf C G lK lR s ≤ M)
    (hcov : max (lam - 1) 0 * M <
      Lex.matchSurplus I (fun i => gain i - cost i) 0 (fun i => decide (0 ≤ gain i - cost i)) -
        Lex.matchSurplus I (fun i => gain i - cost i) 0 (fun i => D (kindOf i))) : ¬ C.Justified lK :=
  proxy_not_justified_W hT hlam hR hK hRs hout hM hcov

theorem proxyCategory_not_justified_W [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ} {lP lK : C.Law}
    {ι κ : Type*} {I : Finset ι} {θ : ι → ℝ} {x0 lam M : ℝ} (g : ι → κ) (D : κ → Bool)
    (hT : CostlyTransfers C G lam) (hlam : 0 ≤ lam) (hK : lK ∈ C.feasible)
    (hP : Contract.Surplus C G k0 lP (x0 + Lex.matchSurplus I θ 0 (fun i => D (g i))))
    (hKs : Contract.Surplus C G k0 lK (x0 + Lex.matchSurplus I θ 0 (fun i => decide (0 ≤ θ i))))
    (hout : ∀ s b, b ∉ G → C.welfare lP s b ≤ C.welfare lK s b) (hM : ∀ s, lossOf C G lP lK s ≤ M)
    (hcov : max (lam - 1) 0 * M <
      Lex.matchSurplus I θ 0 (fun i => decide (0 ≤ θ i)) - Lex.matchSurplus I θ 0 (fun i => D (g i))) :
    ¬ C.Justified lP :=
  proxy_not_justified_W hT hlam hK hP hKs hout hM hcov

end Lex.Migrate.EqualityIIW
