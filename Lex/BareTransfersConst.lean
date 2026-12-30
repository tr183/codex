import Lex.BareTransfersTool
import Lex.Administration
import Lex.LambdaRatios
import Lex.Migrate.EqualityIIW
import Lex.Migrate.LineagesW
import Lex.Migrate.LitigationW
import Lex.Migrate.PolitiesW

namespace Lex.BareTransfers

open Finset Lex.Contract

theorem Administration.bureau_budget_not_justified {W : World} {C : Contract W} [Nonempty C.State]
    {G : Finset W.Being} {lB lL : C.Law} (hP : Repaid C G 1 lB lL)
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lB s b ≤ C.welfare lL s b) {base : C.State → ℝ} {a b c q : ℝ}
    (hb : 0 < b) (hq : q ≠ (a - c) / b)
    (hB : ∀ (s : C.State), C.total G lB s = base s + Administration.nSurplus a b c q)
    (hL : ∀ (s : C.State), C.total G lL s = base s + Administration.nSurplus a b c ((a - c) / b)) : ¬C.Justified lB :=
  bare% Administration.bureau_budget_not_justified

theorem EqualityII.groupTarget_not_justified {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being}
    {k0 : C.State → ℝ} {lG lI : C.Law} {ι : Type*} {κ : Type*} {I : Finset ι} {θ : ι → ℝ} {c x0 lam M : ℝ}
    (g : ι → κ) (D : κ → Bool) (hP : Repaid C G lam lG lI)
    (hG : C.Surplus G k0 lG (x0 + matchSurplus I θ c fun i ↦ D (g i)))
    (hI : C.Surplus G k0 lI (x0 + matchSurplus I θ c fun i ↦ decide (c ≤ θ i)))
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lG s b ≤ C.welfare lI s b)
    (hM : ∀ (s : C.State), C.lossOf G lG lI s ≤ M)
    (hcov : max (lam - 1) 0 * M < (matchSurplus I θ c fun i ↦ decide (c ≤ θ i)) - matchSurplus I θ c fun i ↦ D (g i))
    : ¬C.Justified lG :=
  bare% Migrate.EqualityIIW.groupTarget_not_justified_W

theorem EqualityII.permanentPreference_not_justified {W : World} {C : Contract W} [Nonempty C.State]
    {G : Finset W.Being} {k0 : C.State → ℝ} {lP lM : C.Law} {x0 Sp Sgood K lam M : ℝ} (hP : Repaid C G lam lP lM)
 (hP2 : C.Surplus G k0 lP (x0 + Sp)) (hMs : C.Surplus G k0 lM (x0 + Sgood - K))
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lP s b ≤ C.welfare lM s b)
    (hM : ∀ (s : C.State), C.lossOf G lP lM s ≤ M) (hcov : max (lam - 1) 0 * M < Sgood - K - Sp) : ¬C.Justified lP :=
  bare% Migrate.EqualityIIW.permanentPreference_not_justified_W

theorem EqualityII.proxyByGroup_not_justified {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being}
    {k0 : C.State → ℝ} {lZ lI : C.Law} {ι : Type*} {I : Finset ι} {θ : ι → ℝ} {c x0 lam M : ℝ} {d : ι → Bool}
    (hP : Repaid C G lam lZ lI) (hZ : C.Surplus G k0 lZ (x0 + matchSurplus I θ c d))
    (hI : C.Surplus G k0 lI (x0 + matchSurplus I θ c fun i ↦ decide (c ≤ θ i)))
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lZ s b ≤ C.welfare lI s b)
    (hM : ∀ (s : C.State), C.lossOf G lZ lI s ≤ M)
    (hcov : max (lam - 1) 0 * M < (matchSurplus I θ c fun i ↦ decide (c ≤ θ i)) - matchSurplus I θ c d)
    : ¬C.Justified lZ :=
  bare% Migrate.EqualityIIW.proxyByGroup_not_justified_W

theorem EqualityII.proxyCategory_not_justified {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being}
    {k0 : C.State → ℝ} {lP lK : C.Law} {ι : Type*} {κ : Type*} {I : Finset ι} {θ : ι → ℝ} {x0 lam M : ℝ}
    (g : ι → κ) (D : κ → Bool) (hP : Repaid C G lam lP lK)
    (hP2 : C.Surplus G k0 lP (x0 + matchSurplus I θ 0 fun i ↦ D (g i)))
    (hKs : C.Surplus G k0 lK (x0 + matchSurplus I θ 0 fun i ↦ decide (0 ≤ θ i)))
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lP s b ≤ C.welfare lK s b)
    (hM : ∀ (s : C.State), C.lossOf G lP lK s ≤ M)
    (hcov : max (lam - 1) 0 * M < (matchSurplus I θ 0 fun i ↦ decide (0 ≤ θ i)) - matchSurplus I θ 0 fun i ↦ D (g i))
    : ¬C.Justified lP :=
  bare% Migrate.EqualityIIW.proxyCategory_not_justified_W

theorem EqualityII.proxy_not_justified {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being}
    {k0 : C.State → ℝ} {lZ lA : C.Law} {ι : Type*} {I : Finset ι} {θ : ι → ℝ} {c x0 lam M : ℝ} {d d' : ι → Bool}
    (hP : Repaid C G lam lZ lA) (hZ : C.Surplus G k0 lZ (x0 + matchSurplus I θ c d))
    (hAs : C.Surplus G k0 lA (x0 + matchSurplus I θ c d'))
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lZ s b ≤ C.welfare lA s b)
    (hM : ∀ (s : C.State), C.lossOf G lZ lA s ≤ M)
    (hcov : max (lam - 1) 0 * M < matchSurplus I θ c d' - matchSurplus I θ c d) : ¬C.Justified lZ :=
  bare% Migrate.EqualityIIW.proxy_not_justified_W

theorem EqualityII.stuck_not_justified {W : World} {C : Contract W} [Nonempty C.State] {G : Finset W.Being}
    {k0 : C.State → ℝ} {lN lM : C.Law} {x0 Sbad Sgood K lam M : ℝ} (hP : Repaid C G lam lN lM)
    (hN : C.Surplus G k0 lN (x0 + Sbad)) (hMs : C.Surplus G k0 lM (x0 + Sgood - K))
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lN s b ≤ C.welfare lM s b)
    (hM : ∀ (s : C.State), C.lossOf G lN lM s ≤ M) (hcov : max (lam - 1) 0 * M < Sgood - K - Sbad)
    : ¬C.Justified lN :=
  bare% Migrate.EqualityIIW.stuck_not_justified_W

theorem LambdaRatios.not_justified_of_split_lt_ratio {W : World} {C : Contract W} {G : Finset W.Being} {l l' : C.Law}
    {lam : ℝ} [Nonempty C.State] [DecidableEq W.Being] {A : Finset W.Being} {g L : ℝ} (hA : A ⊆ G)
    (hP : Repaid C G lam l l') (hlam : 0 ≤ lam) (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b)
    (hgain : ∀ (s : C.State), ∀ b ∈ A, C.welfare l s b ≤ C.welfare l' s b)
    (hlose : ∀ (s : C.State), ∀ b ∈ G \ A, C.welfare l' s b ≤ C.welfare l s b)
    (hg : ∀ (s : C.State), ∑ b ∈ A, (C.welfare l' s b - C.welfare l s b) = g)
    (hL : ∀ (s : C.State), ∑ b ∈ G \ A, (C.welfare l s b - C.welfare l' s b) = L) (hLpos : 0 < L) (hlt : lam < g / L)
    : ¬C.Justified l :=
  bare% LambdaRatios.not_justified_of_split_lt_ratio

open Classical in

theorem Lineages.ownership_beaten_by_contract {W : World} {C : Contract W} {lam : ℝ} {o b : W.Being} {lO lK : C.Law}
    {L : C.State → ℝ} (hP : Repaid C {o, b} lam lO lK) (hlam : 1 ≤ lam)
    (hout : ∀ (s : C.State), ∀ c ∉ ({o, b} : Finset W.Being), C.welfare lO s c ≤ C.welfare lK s c)
    (hL : ∀ (s : C.State), C.lossOf {o, b} lO lK s ≤ L s)
    (hcov : ∀ (s : C.State), (lam - 1) * L s ≤ C.total {o, b} lK s - C.total {o, b} lO s)
    (hstr : ∃ s, (lam - 1) * L s < C.total {o, b} lK s - C.total {o, b} lO s) : ¬C.Justified lO :=
  bare% Migrate.LineagesW.ownership_beaten_by_contract_reach

theorem Litigation.ban_not_justified {W : World} {C : Contract W} {ι : Type*} {G : Finset W.Being} {I : Finset ι}
    {w v : ι → ℝ} {κ : C.State → ℝ} {lB lC : C.Law} {lam M : ℝ} [Nonempty C.State]
    (hB : C.Selects G I w v κ lB fun _ ↦ false) (hC : C.Selects G I w v κ lC (Selection.best v))
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lB s b ≤ C.welfare lC s b) (hP : Repaid C G lam lB lC)
 (hM : ∀ (s : C.State), C.lossOf G lB lC s ≤ M)
    (hcov : max (lam - 1) 0 * M < Selection.gain I w v (Selection.best v) - Selection.gain I w v fun _ ↦ false)
    : ¬C.Justified lB :=
  bare% Migrate.LitigationW.ban_not_justified_W

theorem Litigation.collective_required {W : World} {C : Contract W} {ι : Type*} {G : Finset W.Being} {I : Finset ι}
    {w v : ι → ℝ} {κ : C.State → ℝ} {lI lA : C.Law} {lam M : ℝ} [Nonempty C.State]
    (hI : C.Selects G I w v κ lI fun _ ↦ false) (hA : C.Selects G I w v κ lA (Selection.best v))
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare lI s b ≤ C.welfare lA s b) (hP : Repaid C G lam lI lA)
 (hM : ∀ (s : C.State), C.lossOf G lI lA s ≤ M)
    (hcov : max (lam - 1) 0 * M < Selection.gain I w v (Selection.best v) - Selection.gain I w v fun _ ↦ false)
    : ¬C.Justified lI :=
  bare% Migrate.LitigationW.collective_required_W

theorem Litigation.suit_fee_not_justified {W : World} {C : Contract W} {ι : Type*} {G : Finset W.Being}
    {I : Finset ι} {w : ι → ℝ} {κ : C.State → ℝ} {J Δ cp cd cs : ι → ℝ} {τ lam M : ℝ} {l l' : C.Law}
    [Nonempty C.State]
    (h : C.Selects G I w (fun i ↦ Litigation.socialValue (Δ i) (cp i) (cd i) (cs i)) κ l (Litigation.suesWith J cp τ))
    (h' : C.Selects G I w (fun i ↦ Litigation.socialValue (Δ i) (cp i) (cd i) (cs i)) κ l' (Selection.best fun i ↦
      Litigation.socialValue (Δ i) (cp i) (cd i) (cs i)))
    (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b) (hP : Repaid C G lam l l')
    (hM : ∀ (s : C.State), C.lossOf G l l' s ≤ M)
    (hcov : max (lam - 1) 0 * M < Selection.gain I w (fun i ↦ Litigation.socialValue (Δ i) (cp i) (cd i) (cs i))
      (Selection.best fun i ↦ Litigation.socialValue (Δ i) (cp i) (cd i) (cs i))
      - Selection.gain I w (fun i ↦ Litigation.socialValue (Δ i) (cp i) (cd i) (cs i)) (Litigation.suesWith J cp τ))
    : ¬C.Justified l :=
  bare% Migrate.LitigationW.suit_fee_not_justified_W

theorem Polities.border_change_rejected {W : World} {C : Contract W} {G : Finset W.Being} {lam : ℝ}
    {l l' : C.Law} (hP : Repaid C G lam l l') (hout : ∀ (s : C.State), ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b)
    (hc : ∀ (s : C.State), max (lam - 1) 0 * C.lossOf G l l' s ≤ C.total G l' s - C.total G l s)
    (hgt : ∃ s, max (lam - 1) 0 * C.lossOf G l l' s < C.total G l' s - C.total G l s) : ¬C.Justified l :=
  bare% Migrate.PolitiesW.border_change_rejected_W

open Classical in

theorem Polities.veto_by_remainder_rejected {W : World} {C : Contract W} [Nonempty C.State] {S R : Finset W.Being}
    {lam : ℝ} (hR : R.Nonempty) {lU lX : C.Law} (hP : Repaid C (S ∪ R) lam lU lX)
    (hkeep : ∀ b ∈ R, C.expWelfare lX b < C.expWelfare lU b)
    (hout : ∀ (s : C.State), ∀ b ∉ S ∪ R, C.welfare lU s b ≤ C.welfare lX s b)
    (hc : ∀ (s : C.State), max (lam - 1) 0 * C.lossOf (S ∪ R) lU lX s < C.total (S ∪ R) lX s - C.total (S ∪ R) lU s)
    : 0 < C.margin R lU lX ∧ ¬C.Justified lU :=
  bare% Migrate.PolitiesW.veto_by_remainder_rejected_W

end Lex.BareTransfers
