/-
Lex.SharesGainII: the modules' "given transfers" rejections, re-proved under the local premise `SharesGain`.

Every chooser means every increasing concave `φ` (`Chooser`).

`Lex.SharesGain` shows that the core's global transfers premise (`Contract.Transfers`) cannot hold beside a fixed
present environment or a non-sentient group member, and introduces the local, bounded premise
`Contract.SharesGain C G l l'`: the gain of `l'` over `l` can be shared within `G` by one feasible law so that every
member is at least as well off as under `l`. Here each module theorem that rejects a law "given transfers" is
re-proved under the local premise, as a new theorem whose name ends in `_of_sharesGain` (or `_of_sharesSure`, for
the two that pay a sure amount), in the namespace of the original. Each takes the original's hypotheses with
`Transfers C G` and the better law's feasibility replaced by `SharesGain C G l l'`; hypotheses the local premise
makes redundant (that the better law's total is nowhere lower) are dropped. Since `Transfers` gives `SharesGain`
(`Contract.Transfers.sharesGain`), each new theorem implies its original.
-/
import Lex.SharesGain
import Lex.MarketFailures
import Lex.SecuritiesII
import Lex.Securities
import Lex.Litigation
import Lex.ExportRenewal
import Lex.Employment
import Lex.Polities
import Lex.Family
import Lex.Insolvency
import Lex.EqualityII
import Lex.Associations
import Lex.PropertyII
import Lex.TaxInternational
import Lex.TaxFinance
import Lex.QuickWins
import Lex.Obligations
import Lex.CulturalProperty
import Lex.Antitrust
import Lex.Transitions
import Lex.Intermediaries
import Lex.Health
import Lex.ContractsII
import Lex.CommercialFinance
import Lex.TradeII
import Lex.SocialInsurance
import Lex.Resources
import Lex.Immigration
import Lex.CostBenefit
import Lex.CorporationsIII
import Lex.BequestJoint
import Lex.BequestFinite
import Lex.BenchmarkGapsII
import Lex.BasicIncome
import Lex.Utilities
import Lex.Treaties
import Lex.Transport
import Lex.TaxBases
import Lex.Succession
import Lex.Lineages
import Lex.IPII
import Lex.Cyberspace
import Lex.CorporationsII

open Finset

/-! ## Market failures (Chapter 5, M4; Chapter 6) -/

namespace Lex.MarketFailures

variable {W : World} {C : Contract W}

/-- **A rule against a harmful conduct is required where its gain can be shared (every chooser)**: `rule_required`
under the local premise. Where a conduct lowers the market's surplus by `D` and a rule forbidding it costs `e < D`,
the law without the rule is not justified if the rule's gain can be shared within the market's beings. -/
theorem rule_required_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lFree lRule : C.Law} {x D e : ℝ} (hS : Contract.SharesGain C G lFree lRule)
    (hF : Contract.Surplus C G k0 lFree (x - D)) (hRu : Contract.Surplus C G k0 lRule (x - e))
    (hout : ∀ s b, b ∉ G → C.welfare lFree s b ≤ C.welfare lRule s b) (he : e < D) : ¬ C.Justified lFree :=
  hS.not_justified_of_surplus hF hRu hout (by linarith)

/-- **A ban that reaches a harmless case is rejected where the saving can be shared (every chooser)**:
`ban_not_justified_of_harmless` under the local premise. -/
theorem ban_not_justified_of_harmless_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lBan lScoped : C.Law} {x e : ℝ} (hS : Contract.SharesGain C G lBan lScoped)
    (hB : Contract.Surplus C G k0 lBan (x - e)) (hSc : Contract.Surplus C G k0 lScoped x)
    (hout : ∀ s b, b ∉ G → C.welfare lBan s b ≤ C.welfare lScoped s b) (he : 0 < e) : ¬ C.Justified lBan :=
  hS.not_justified_of_surplus hB hSc hout (by linarith)

/-- **A pure deadweight loss is rejected where the gain can be shared (every chooser)**:
`not_justified_of_deadweight` under the local premise. -/
theorem not_justified_of_deadweight_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {l l' : C.Law}
    {S S' : ℝ} (hS : Contract.SharesGain C G l l') (hlt : S < S')
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hacc : ∀ s, Contract.total C G l s - S = Contract.total C G l' s - S') : ¬ C.Justified l := by
  obtain ⟨s⟩ := ‹Nonempty C.State›
  exact hS.not_justified hout ⟨s, by linarith [hacc s]⟩

/-- **A price wedge is rejected where the gain can be shared (every chooser)**: `not_justified_of_wedge` under the
local premise. -/
theorem not_justified_of_wedge_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {f : ℝ → ℝ}
    {x xo q q₀ d : ℝ} (hx : ∀ x', f x' - q * x' ≤ f x - q * x) (hd : HasDerivAt f d x)
    (hxo : ∀ x', x' ≠ xo → f x' - q₀ * x' < f xo - q₀ * xo) (hq : q ≠ q₀) {l l' : C.Law}
    (hS : Contract.SharesGain C G l l') (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hacc : ∀ s, Contract.total C G l s - (f x - q₀ * x) = Contract.total C G l' s - (f xo - q₀ * xo)) :
    ¬ C.Justified l :=
  not_justified_of_deadweight_of_sharesGain hS (wedge_loss hx hd hxo hq) hout hacc

end Lex.MarketFailures

/-! ## Securities and markets in financial claims (Chapter 5) -/

namespace Lex.SecuritiesII


variable {W : World} {C : Contract W} {G : Finset W.Being}

/-- **Continuous trading that burns the race is rejected where the saving can be shared (every chooser)**:
`race_not_justified` under the local premise. -/
theorem race_not_justified_of_sharesGain {lC lB : C.Law} {L : C.State → ℝ} (h : Contract.Burns C G lC lB L)
    (hS : Contract.SharesGain C G lC lB) : ¬ C.Justified lC :=
  h.not_justified_of_sharesGain hS

/-- **The circular class action is rejected where the saving can be shared (every chooser)**:
`circular_not_justified` under the local premise. -/
theorem circular_not_justified_of_sharesGain {lX lE : C.Law} {L : C.State → ℝ} (h : Contract.Burns C G lX lE L)
    (hS : Contract.SharesGain C G lX lE) : ¬ C.Justified lX :=
  h.not_justified_of_sharesGain hS

/-- **The wealth proxy is rejected where a capacity test is feasible and its gain can be shared (every chooser)**:
`proxy_not_justified` under the local premise. -/
theorem proxy_not_justified_of_sharesGain {ι : Type*} {I : Finset ι} {base : C.State → ℝ} {v : C.State → ι → ℝ}
    {lP lT : C.Law} {Rich Able : ι → Prop}
    (hP : Contract.Alloc C G lP I base v fun _ i => Rich i) (hTt : Contract.Alloc C G lT I base v fun _ i => Able i)
    (hout : ∀ s b, b ∉ G → C.welfare lP s b ≤ C.welfare lT s b)
    (hable : ∀ s, ∀ i ∈ I, Able i → 0 ≤ v s i) (hunable : ∀ s, ∀ i ∈ I, ¬ Able i → v s i ≤ 0)
    (herr : ∃ s, ∃ i ∈ I, (Rich i ∧ ¬ Able i ∧ v s i < 0) ∨ (Able i ∧ ¬ Rich i ∧ 0 < v s i))
    (hS : Contract.SharesGain C G lP lT) : ¬ C.Justified lP :=
  Contract.Alloc.not_justified_of_corrects_sharesGain hP hTt hout (fun s i hi _ hA => hunable s i hi hA)
    (fun s i hi hA _ => hable s i hi hA) herr hS

end Lex.SecuritiesII

namespace Lex.Securities

variable {W : World} {C : Contract W} {G : Finset W.Being} {ι : Type*} {I : Finset ι} {base : C.State → ℝ}

/-- **Merit review is rejected where disclosure is feasible and its gain can be shared (every chooser)**:
`merit_not_justified` under the local premise. -/
theorem merit_not_justified_of_sharesGain {lM lD : C.Law} {v : C.State → ι → ℝ} {A : Finset ι}
    (hM : Contract.Alloc C G lM I base v fun s i => i ∈ A ∧ 0 < v s i) (hD : Contract.Alloc C G lD I base v fun s i => 0 < v s i)
    (hout : ∀ s b, b ∉ G → C.welfare lM s b ≤ C.welfare lD s b)
    (hstop : ∃ s, ∃ i ∈ I, i ∉ A ∧ 0 < v s i) (hS : Contract.SharesGain C G lM lD) : ¬ C.Justified lM := by
  refine Contract.Alloc.not_justified_of_sharesGain hM hD hout ?_ hS
  obtain ⟨s, i, hi, hA, hv⟩ := hstop
  exact ⟨s, i, hi, Or.inr ⟨fun h => hA h.1, hv⟩⟩

/-- **No disclosure is rejected where disclosure is feasible and its gain can be shared (every chooser)**:
`voluntary_not_justified` under the local premise. -/
theorem voluntary_not_justified_of_sharesGain {ln ld : C.Law} {lam sG bG bB sB N κ : ℝ} [Nonempty C.State]
    (hS : Contract.SharesGain C G ln ld)
    (hno : ∀ s, Contract.total C G ln s = N * ((1 - lam) * (bB - sB)) + κ)
    (hdis : ∀ s, Contract.total C G ld s = N * (lam * (bG - sG) + (1 - lam) * (bB - sB)) + κ)
    (hout : ∀ s c, c ∉ G → C.welfare ln s c ≤ C.welfare ld s c) (hN : 0 < N) (hlam : 0 < lam)
    (hG : sG < bG) : ¬ C.Justified ln := by
  obtain ⟨s⟩ := ‹Nonempty C.State›
  refine hS.not_justified hout ⟨s, ?_⟩
  rw [hno s, hdis s]
  have : 0 < N * (lam * (bG - sG)) := mul_pos hN (mul_pos hlam (by linarith))
  nlinarith

/-- **Defences are rejected in favour of board neutrality where the gain can be shared (every chooser)**:
`defence_not_justified` under the local premise. -/
theorem defence_not_justified_of_sharesGain {lD lN : C.Law} {v : C.State → ι → ℝ} {allow : C.State → ι → Prop}
    (hD : Contract.Alloc C G lD I base v fun s i => allow s i ∧ 0 < v s i) (hN : Contract.Alloc C G lN I base v fun s i => 0 < v s i)
    (hout : ∀ s b, b ∉ G → C.welfare lD s b ≤ C.welfare lN s b)
    (hstop : ∃ s, ∃ i ∈ I, ¬ allow s i ∧ 0 < v s i) (hS : Contract.SharesGain C G lD lN) : ¬ C.Justified lD := by
  refine Contract.Alloc.not_justified_of_sharesGain hD hN hout ?_ hS
  obtain ⟨s, i, hi, ha, hv⟩ := hstop
  exact ⟨s, i, hi, Or.inr ⟨fun h => ha h.1, hv⟩⟩

end Lex.Securities

/-! ## Litigation and courts (Chapters 2–3) -/

namespace Lex.Litigation


variable {W : World} {C : Contract W}

/-- **Collective redress is required where it is worth its cost and its gain can be shared (every chooser)**:
`collective_required` under the local premise. -/
theorem collective_required_of_sharesGain {ι : Type*} {G : Finset W.Being} {I : Finset ι} {w v : ι → ℝ}
    {κ : C.State → ℝ} {lI lA : C.Law} [Nonempty C.State] (hI : Contract.Selects C G I w v κ lI fun _ => false)
    (hA : Contract.Selects C G I w v κ lA (Selection.best v)) (hw : ∀ i ∈ I, 0 ≤ w i)
    (hout : ∀ s b, b ∉ G → C.welfare lI s b ≤ C.welfare lA s b) {i₀ : ι} (hi : i₀ ∈ I) (hw₀ : 0 < w i₀)
    (hv : 0 < v i₀) (hS : Contract.SharesGain C G lI lA) : ¬ C.Justified lI :=
  hI.not_justified_of_sharesGain hA hw hout hi hw₀ (Or.inr ⟨rfl, hv⟩) hS

/-- **A ban on contingency fees and funding that blocks suits worth bringing is rejected where the gain can be shared
(every chooser)**: `ban_not_justified` under the local premise. -/
theorem ban_not_justified_of_sharesGain {ι : Type*} {G : Finset W.Being} {I : Finset ι} {w v : ι → ℝ}
    {κ : C.State → ℝ} {lB lC : C.Law} [Nonempty C.State] (hB : Contract.Selects C G I w v κ lB fun _ => false)
    (hC : Contract.Selects C G I w v κ lC (Selection.best v)) (hw : ∀ i ∈ I, 0 ≤ w i)
    (hout : ∀ s b, b ∉ G → C.welfare lB s b ≤ C.welfare lC s b) {i₀ : ι} (hi : i₀ ∈ I) (hw₀ : 0 < w i₀)
    (hv : 0 < v i₀) (hS : Contract.SharesGain C G lB lC) : ¬ C.Justified lB :=
  collective_required_of_sharesGain hB hC hw hout hi hw₀ hv hS

end Lex.Litigation

/-! ## Trade, tax and international (Chapters 6–7) -/

namespace Lex.ExportRenewal

variable {W : World} {C : Contract W}

/-- **Only the best export charge is justified where the gain can be shared (every chooser)**:
`charge_not_justified` under the local premise. -/
theorem charge_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {lg lB : C.Law}
    {κ : C.State → ℝ} {A b c a h f g : ℝ} (hb : 0 < b) (hc : 0 < c) (ha : 0 < a)
    (hS : Contract.SharesGain C G lg lB) (hout : ∀ s x, x ∉ G → C.welfare lg s x ≤ C.welfare lB s x)
    (hg : ∀ s, Contract.total C G lg s = κ s + lWorld A b c a h g f)
    (hB : ∀ s, Contract.total C G lB s = κ s + lWorld A b c a h (exportCharge a b h f) f)
    (hne : g ≠ exportCharge a b h f) : ¬ C.Justified lg :=
  hS.not_justified_of_total hout hg hB (export_charge_unique hb hc ha hne)

end Lex.ExportRenewal

namespace Lex.QuickWins

open TradeII

variable {W : World} {C : Contract W}

/-- **No liability for failing to file is rejected where the gain can be shared (every chooser)**:
`noLiability_not_justified` under the local premise. -/
theorem noLiability_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {lN lL : C.Law}
    {κ : C.State → ℝ} {g D : ℝ} (hS : Contract.SharesGain C G lN lL)
    (hout : ∀ s x, x ∉ G → C.welfare lN s x ≤ C.welfare lL s x)
    (hN : ∀ s, Contract.total C G lN s = κ s + (g * D - D)) (hL : ∀ s, Contract.total C G lL s = κ s + 0)
    (hg : g < 1) (hD : 0 < D) : ¬ C.Justified lN :=
  hS.not_justified_of_total hout hN hL (by nlinarith)

/-- **Rebating is rejected where both charge and the gain can be shared (every chooser)**: `rebate_not_justified`
under the local premise. -/
theorem rebate_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {lR lK : C.Law}
    {κ : C.State → ℝ} {c h f : ℝ} (hS : Contract.SharesGain C G lR lK)
    (hout : ∀ s x, x ∉ G → C.welfare lR s x ≤ C.welfare lK s x)
    (hR : ∀ s, Contract.total C G lR s = κ s + mWorld c h 0 f)
    (hK : ∀ s, Contract.total C G lK s = κ s + mWorld c h h f) (hh : 0 < h) (hf : 0 < f) : ¬ C.Justified lR :=
  hS.not_justified_of_total hout hR hK ((keep_better_iff hh).2 hf)

end Lex.QuickWins

namespace Lex.TaxInternational

variable {W : World} {C : Contract W}

/-- **An exit charge other than the net fiscal loss is rejected where the gain can be shared (every chooser)**:
`exit_charge_not_justified` under the local premise. -/
theorem exit_charge_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {l l' : C.Law}
    {g F x : ℝ} (hlt : exitW g F x < exitW g F F) (hS : Contract.SharesGain C G l l')
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hacc : ∀ s, Contract.total C G l s - exitW g F x = Contract.total C G l' s - exitW g F F) :
    ¬ C.Justified l :=
  MarketFailures.not_justified_of_deadweight_of_sharesGain hS hlt hout hacc

/-- **The costlier pricing rule is rejected where the saving can be shared (every chooser)**:
`costlier_rule_not_justified` under the local premise. -/
theorem costlier_rule_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {l l' : C.Law}
    {cA cR : ℝ} (hc : cR < cA) (hS : Contract.SharesGain C G l l')
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hacc : ∀ s, Contract.total C G l s - (-cA) = Contract.total C G l' s - (-cR)) : ¬ C.Justified l :=
  MarketFailures.not_justified_of_deadweight_of_sharesGain hS (by linarith) hout hacc

end Lex.TaxInternational

namespace Lex.TaxFinance

variable {W : World} {C : Contract W}

/-- **No law that pays beings to restructure economically identical positions is justified where the saving can be
shared (every chooser)**: `Justified.no_costly_structuring` under the local premise. -/
theorem no_costly_structuring_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {l l' : C.Law} {S k : ℝ}
    (hk : 0 < k) (hS : Contract.SharesGain C G l l') (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hacc : ∀ s, Contract.total C G l s - (S - k) = Contract.total C G l' s - S) : ¬ C.Justified l :=
  MarketFailures.not_justified_of_deadweight_of_sharesGain hS (by linarith) hout hacc

end Lex.TaxFinance

namespace Lex.TradeII

variable {W : World} {C : Contract W}

/-- **The large polity's optimal tariff is rejected where free trade's gain can be shared (every chooser)**:
`largeTariff_not_justified` under the local premise. -/
theorem largeTariff_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {lT lF : C.Law}
    {κ : C.State → ℝ} {a t : ℝ} (hS : Contract.SharesGain C G lT lF)
    (hout : ∀ s b, b ∉ G → C.welfare lT s b ≤ C.welfare lF s b)
    (hlT : ∀ s, Contract.total C G lT s = κ s + worldSurplus a t)
    (hlF' : ∀ s, Contract.total C G lF s = κ s + worldSurplus a 0) (ht : t ≠ 0) : ¬ C.Justified lT :=
  hS.not_justified_of_total hout hlT hlF' (by rw [world_loss]; linarith [sq_pos_of_ne_zero ht])

/-- **A duty on non-predatory imports is rejected where free trade's gain can be shared (every chooser)**:
`duty_not_justified` under the local premise. -/
theorem duty_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {lD lF : C.Law}
    {κ : C.State → ℝ} {α pw t : ℝ} (hS : Contract.SharesGain C G lD lF)
    (hout : ∀ s b, b ∉ G → C.welfare lD s b ≤ C.welfare lF s b)
    (hlD : ∀ s, Contract.total C G lD s = κ s + International.tariffSurplus α pw t)
    (hlF' : ∀ s, Contract.total C G lF s = κ s + International.tariffSurplus α pw 0) (ht : t ≠ 0) :
    ¬ C.Justified lD :=
  hS.not_justified_of_total hout hlD hlF' (by
    rw [International.tariff_loss]; linarith [sq_pos_of_ne_zero ht])

end Lex.TradeII

namespace Lex.Immigration

variable {W : World} {C : Contract W}

/-- **Points, quotas and free entry are rejected where a charge at the external cost is feasible and its gain can be
shared (every chooser)**: `quota_not_justified` under the local premise. -/
theorem quota_not_justified_of_sharesGain [Nonempty C.State] {ι : Type*} {G : Finset W.Being}
    {k0 : C.State → ℝ} {lQ lC : C.Law} {N S : Finset ι} {v e : ι → ℝ} (hSG : Contract.SharesGain C G lQ lC)
    (hQ : Contract.Surplus C G k0 lQ (admitSurplus S v e)) (hC : Contract.Surplus C G k0 lC (chargeSurplus N v e))
    (hout : ∀ s b, b ∉ G → C.welfare lQ s b ≤ C.welfare lC s b) (hS : S ⊆ N) {i : ι} (hi : i ∈ N) (hiS : i ∉ S)
    (hv : e i < v i) : ¬ C.Justified lQ :=
  hSG.not_justified_of_surplus hQ hC hout (admit_lt_charge_of_excluded hS hi hiS hv)

end Lex.Immigration

namespace Lex.BasicIncome

variable {W : World} {C : Contract W}

/-- **Rents first replace distorting taxes where the saving can be shared (every chooser)**:
`dividend_before_needs_not_justified` under the local premise. -/
theorem dividend_before_needs_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being}
    {lD l0 : C.Law} {X R D D' : ℝ} (hS : Contract.SharesGain C G lD l0)
    (hout : ∀ s b, b ∉ G → C.welfare lD s b ≤ C.welfare l0 s b)
    (hacc : ∀ s, Contract.total C G lD s + divBurden X R D' = Contract.total C G l0 s + divBurden X R D)
    (hD : D < D') (hpos : 0 < R - X + D') : ¬ C.Justified lD :=
  MarketFailures.not_justified_of_deadweight_of_sharesGain hS (S := -divBurden X R D') (S' := -divBurden X R D)
    (by linarith [divBurden_lt (X := X) (R := R) hD hpos]) hout (fun s => by linarith [hacc s])

end Lex.BasicIncome

namespace Lex.SocialInsurance

variable {W : World} {C : Contract W}

/-- **A tax on a technology's use is rejected where its gains can be shared (every chooser)**:
`useTax_not_justified` under the local premise. -/
theorem useTax_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lX lG : C.Law} {x0 a t : ℝ} (hS : Contract.SharesGain C G lX lG)
    (hX : Contract.Surplus C G k0 lX (x0 + techSurplus a (a - t)))
    (hG : Contract.Surplus C G k0 lG (x0 + techSurplus a a))
    (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lG s b) (ht : t ≠ 0) : ¬ C.Justified lX :=
  hS.not_justified_of_surplus hX hG hout (by linarith [useTax_lt (a := a) ht])

/-- **Financing insurance by a general tax in place of linked contributions is rejected where the gain can be shared
(every chooser)**: `unlinked_not_justified` under the local premise. -/
theorem unlinked_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lX lC : C.Law} {x0 w τ v : ℝ} (hS : Contract.SharesGain C G lX lC)
    (hX : Contract.Surplus C G k0 lX (x0 + laborSurplus w ((1 - τ) * w)))
    (hC : Contract.Surplus C G k0 lC (x0 + laborSurplus w ((1 - τ * (1 - v)) * w)))
    (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lC s b)
    (hv0 : 0 < v) (hv1 : v ≤ 1) (hτw : τ * w ≠ 0) : ¬ C.Justified lX :=
  hS.not_justified_of_surplus hX hC hout (by linarith [summers_strict hv0 hv1 hτw])

end Lex.SocialInsurance

namespace Lex.Resources

variable {W : World} {C : Contract W}

/-- **Price supports are rejected where direct transfers are feasible and the gain can be shared (every chooser)**:
`priceSupport_not_justified` under the local premise. -/
theorem priceSupport_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {κ : C.State → ℝ}
    {lS lD : C.Law} {N P p₀ : ℝ} (hN : 0 < N) (hP : P ≠ p₀) (hSG : Contract.SharesGain C G lS lD)
    (hS : ∀ s, Contract.total C G lS s = κ s + -(N * ((P - p₀) ^ 2 / 2)))
    (hDt : ∀ s, Contract.total C G lD s = κ s + 0)
    (hout : ∀ s b, b ∉ G → C.welfare lS s b ≤ C.welfare lD s b) : ¬ C.Justified lS := by
  refine hSG.not_justified_of_surplus hS hDt hout ?_
  have := mul_pos hN (CostBenefit.misprice_loss_pos hP)
  linarith

/-- **Free water is rejected where cash is feasible and the gain can be shared (every chooser)**:
`freeWater_not_justified` under the local premise. -/
theorem freeWater_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {κ : C.State → ℝ}
    {lF lC : C.Law} {N p : ℝ} (hN : 0 < N) (hp : p ≠ 0) (hS : Contract.SharesGain C G lF lC)
    (hF : ∀ s, Contract.total C G lF s = κ s + -(N * (p ^ 2 / 2))) (hCt : ∀ s, Contract.total C G lC s = κ s + 0)
    (hout : ∀ s b, b ∉ G → C.welfare lF s b ≤ C.welfare lC s b) : ¬ C.Justified lF := by
  refine hS.not_justified_of_surplus hF hCt hout ?_
  have := CostBenefit.misprice_loss_pos (m := 0) hp
  simp only [sub_zero] at this
  have := mul_pos hN this
  linarith

end Lex.Resources

namespace Lex.CostBenefit

variable {W : World} {C : Contract W}

/-- **The quota is rejected where marginal cost is steeper and the price's gain can be shared (every chooser)**:
`quota_not_justified` under the local premise. -/
theorem quota_not_justified_of_sharesGain {G : Finset W.Being} {lQ lP : C.Law} {κ θ : C.State → ℝ}
    {b₀ β c₀ γ : ℝ} (hS : Contract.SharesGain C G lQ lP) (hγ : 0 < γ) (hβ : 0 ≤ β) (hβγ : β < γ)
    (hout : ∀ s b, b ∉ G → C.welfare lQ s b ≤ C.welfare lP s b)
    (hQ : ∀ s, Contract.total C G lQ s = κ s + wz b₀ β c₀ γ (θ s) (qStar b₀ β c₀ γ))
    (hPt : ∀ s, Contract.total C G lP s = κ s + wz b₀ β c₀ γ (θ s) (qPrice b₀ β c₀ γ (θ s)))
    (hθ : ∃ s, θ s ≠ 0) : ¬ C.Justified lQ := by
  refine hS.not_justified hout ?_
  obtain ⟨s, hs⟩ := hθ
  refine ⟨s, ?_⟩
  rw [hQ, hPt]
  have h1 := prices_ge (b₀ := b₀) (c₀ := c₀) hγ hβ hβγ.le (θ s)
  have h2 := price_sub_quota_ne (b₀ := b₀) (c₀ := c₀) hγ.ne' (by linarith) hs hβγ.ne
  have h3 : wz b₀ β c₀ γ (θ s) (qStar b₀ β c₀ γ) < wz b₀ β c₀ γ (θ s) (qPrice b₀ β c₀ γ (θ s)) :=
    lt_of_le_of_ne h1 fun e => h2 (by rw [e]; ring)
  linarith

end Lex.CostBenefit

namespace Lex.BenchmarkGapsII

variable {W : World} {C : Contract W}

/-- **Every rate on the responsive part of an estate but the best is rejected where the gain can be shared (every
chooser)**: `rate_not_justified` under the local premise. -/
theorem rate_not_justified_of_sharesGain [Nonempty C.State] {ι : Type*} [Fintype ι] [Nonempty ι] {k : ι → ℝ}
    (hk : ∀ i, 0 < k i) {η ω β : ℝ} (hβ : 0 < β) {G : Finset W.Being} {inhL : ℝ → C.Law} {κ : C.State → ℝ}
    {τ : ℝ} (hS : Contract.SharesGain C G (inhL τ) (inhL (tauStar η ω β)))
    (hout : ∀ τ τ' s b, b ∉ G → C.welfare (inhL τ) s b = C.welfare (inhL τ') s b)
    (htot : ∀ τ s, Contract.total C G (inhL τ) s = κ s + ∑ i, famTot η ω β (k i) τ)
    (hτ : τ ≠ tauStar η ω β) : ¬ C.Justified (inhL τ) :=
  hS.not_justified_of_total (fun s b hb => (hout _ _ s b hb).le) (htot τ) (htot (tauStar η ω β))
    (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => fam_lt (hk i) hβ.ne' hτ)

/-- **The zero rate is rejected where the best rate's gain can be shared (every chooser)**:
`zero_rate_not_justified` under the local premise. -/
theorem zero_rate_not_justified_of_sharesGain [Nonempty C.State] {ι : Type*} [Fintype ι] [Nonempty ι]
    {k : ι → ℝ} (hk : ∀ i, 0 < k i) {β : ℝ} (hβ : 0 < β) {G : Finset W.Being} {inhL : ℝ → C.Law}
    {κ : C.State → ℝ} (hS : Contract.SharesGain C G (inhL 0) (inhL (tauStar 1 1 β)))
    (hout : ∀ τ τ' s b, b ∉ G → C.welfare (inhL τ) s b = C.welfare (inhL τ') s b)
    (htot : ∀ τ s, Contract.total C G (inhL τ) s = κ s + ∑ i, famTot 1 1 β (k i) τ) :
    ¬ C.Justified (inhL 0) :=
  rate_not_justified_of_sharesGain hk hβ hS hout htot fun h => by linarith [(tauStar_veil hβ).2]

end Lex.BenchmarkGapsII

namespace Lex.BequestJoint

open BenchmarkGapsII (bq famTot tauStar)

variable {W : World} {C : Contract W}

/-- **With unequal estates, every rate on the responsive part but `−1/β` is rejected where the gain can be shared
(every chooser)**: `rate_not_justified` under the local premise. -/
theorem rate_not_justified_of_sharesGain [Nonempty C.State] {ι : Type*} [Fintype ι] [Nonempty ι] {A k : ι → ℝ}
    (hk : ∀ i, 0 ≤ k i) (hk1 : ∃ i, 0 < k i) {β : ℝ} (hβ : 0 < β) {σ : ℝ → ℝ} {G : Finset W.Being}
    {inhL : ℝ → C.Law} {κ : C.State → ℝ} {τ : ℝ} (hS : Contract.SharesGain C G (inhL τ) (inhL (-1 / β)))
    (hout : ∀ τ τ' s b, b ∉ G → C.welfare (inhL τ) s b = C.welfare (inhL τ') s b)
    (htot : ∀ τ s, Contract.total C G (inhL τ) s = κ s +
      ∑ i, (heirW (A i) (k i) (MarketFailures.avg A) (MarketFailures.avg k) β (σ τ) τ +
        giverW (A i) (k i) (MarketFailures.avg A) (MarketFailures.avg k) β (σ τ) τ))
    (hτ : τ ≠ -1 / β) : ¬ C.Justified (inhL τ) :=
  hS.not_justified_of_total (fun s b hb => (hout _ _ s b hb).le) (htot τ) (htot _)
    (total_lt hk hk1 hβ (σ τ) (σ (-1 / β)) hτ)

end Lex.BequestJoint

namespace Lex.BequestFinite

open BenchmarkGapsII (bq famTot tauStar)

variable {W : World} {C : Contract W}

/-- **With `N ≥ 2` strategic families, every rate but `tauN β N` is rejected where the gain can be shared (every
chooser)**: `rate_not_justified_strat` under the local premise. -/
theorem rate_not_justified_strat_of_sharesGain [Nonempty C.State] {ι : Type*} [Fintype ι] [Nonempty ι]
    {A k : ι → ℝ} (hk : ∀ i, 0 ≤ k i) (hk1 : ∃ i, 0 < k i) {β : ℝ} (hβ : 0 < β)
    (hN : 1 < (Fintype.card ι : ℝ)) {σ : ℝ → ℝ} {G : Finset W.Being} {inhL : ℝ → C.Law} {κ : C.State → ℝ}
    {τ : ℝ} (hS : Contract.SharesGain C G (inhL τ) (inhL (tauN β (Fintype.card ι))))
    (hout : ∀ τ τ' s b, b ∉ G → C.welfare (inhL τ) s b = C.welfare (inhL τ') s b)
    (htot : ∀ τ s, Contract.total C G (inhL τ) s = κ s +
      ∑ i, (heirS A (eqGift k β τ) (σ τ) τ i + giverS A k (eqGift k β τ) β (σ τ) τ i))
    (hτ : τ ≠ tauN β (Fintype.card ι)) : ¬ C.Justified (inhL τ) :=
  hS.not_justified_of_total (fun s b hb => (hout _ _ s b hb).le) (htot τ) (htot _)
    (total_lt_strat hk hk1 hβ hN (σ τ) (σ _) hτ)

end Lex.BequestFinite

/-! ## Labour, equality and associations (Chapters 1, 3, 5) -/

namespace Lex.Employment

variable {W : World} {C : Contract W}

/-- **Without disclosure the market's safety is rejected where the gain can be shared (every chooser)**:
`nondisclosure_not_justified` under the local premise. -/
theorem nondisclosure_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lN lD : C.Law} {X : Type*} {cs π : X → ℝ} {H x0 : ℝ} {x xs : X} (hS : Contract.SharesGain C G lN lD)
    (hN : Contract.Surplus C G k0 lN (x0 - (cs x + π x * H)))
    (hDs : Contract.Surplus C G k0 lD (x0 - (cs xs + π xs * H)))
    (hout : ∀ s b, b ∉ G → C.welfare lN s b ≤ C.welfare lD s b) (heff : cs xs + π xs * H < cs x + π x * H) :
    ¬ C.Justified lN :=
  hS.not_justified_of_surplus hN hDs hout (by linarith)

/-- **A minimum wage in a competitive labour market is rejected where the gain can be shared (every chooser)**:
`minimumWage_not_justified` under the local premise. -/
theorem minimumWage_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lF lW : C.Law} {a b c p Ls Ld m : ℝ} (hS : Contract.SharesGain C G lW lF)
    (hW : Contract.Surplus C G k0 lW ((p - a) * Ld - (b + c) * Ld ^ 2 / 2))
    (hF : Contract.Surplus C G k0 lF ((p - a) * Ls - (b + c) * Ls ^ 2 / 2))
    (hout : ∀ s x, x ∉ G → C.welfare lW s x ≤ C.welfare lF s x) (hb : 0 < b) (hc : 0 < c)
    (hs : p - c * Ls = a + b * Ls) (hm : a + b * Ls < m) (hd : p - c * Ld = m) : ¬ C.Justified lW :=
  hS.not_justified_of_surplus hW hF hout (competitive_minimum_wage hb hc hs hm hd).2

/-- **Hiring by group is rejected where individual assessment is feasible and its gain can be shared (every
chooser)**: `groupRule_not_justified` under the local premise. -/
theorem groupRule_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lG lI : C.Law} {ι : Type*} {I : Finset ι} {θ : ι → ℝ} {c x0 : ℝ} {d : ι → Bool}
    (hS : Contract.SharesGain C G lG lI) (hG : Contract.Surplus C G k0 lG (x0 + Lex.matchSurplus I θ c d))
    (hI : Contract.Surplus C G k0 lI (x0 + Lex.matchSurplus I θ c (fun i => decide (c ≤ θ i))))
    (hout : ∀ s b, b ∉ G → C.welfare lG s b ≤ C.welfare lI s b) {i₀ : ι} (hi₀ : i₀ ∈ I)
    (herr : (d i₀ = true ∧ θ i₀ < c) ∨ (d i₀ = false ∧ c < θ i₀)) : ¬ C.Justified lG :=
  hS.not_justified_of_surplus hG hI hout (by
    have := Lex.individual_beats_group_strict hi₀ herr
    linarith)

/-- **An unregulated monopsony is rejected where a minimum wage in the band is feasible and its gain can be shared
(every chooser)**: `monopsony_not_justified` under the local premise. -/
theorem monopsony_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lM lW : C.Law} {a b p m Lm LM : ℝ} (hS : Contract.SharesGain C G lM lW)
    (hM : Contract.Surplus C G k0 lM ((p - a) * LM - b * LM ^ 2 / 2))
    (hW : Contract.Surplus C G k0 lW ((p - a) * Lm - b * Lm ^ 2 / 2))
    (hout : ∀ s x, x ∉ G → C.welfare lM s x ≤ C.welfare lW s x) (hb : 0 < b) (hmp : m ≤ p)
    (hmM : a + p < 2 * m) (hLm : b * Lm = m - a) (hLM : 2 * b * LM = p - a) : ¬ C.Justified lM :=
  hS.not_justified_of_surplus hM hW hout ((minimum_wage_surplus hb hmp hmM.le hLm hLM).2.2.2 hmM)

/-- **A union cartel facing competitive employers is rejected where the gain can be shared (every chooser)**:
`cartel_not_justified` under the local premise. -/
theorem cartel_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lU lB : C.Law} {a c p LU Lstar : ℝ} (hS : Contract.SharesGain C G lU lB)
    (hU : Contract.Surplus C G k0 lU ((p - a) * LU - c * LU ^ 2 / 2))
    (hB : Contract.Surplus C G k0 lB ((p - a) * Lstar - c * Lstar ^ 2 / 2))
    (hout : ∀ s x, x ∉ G → C.welfare lU s x ≤ C.welfare lB s x) (hc : 0 < c) (hap : a < p)
    (hLU : 2 * c * LU = p - a) (hL : c * Lstar = p - a) : ¬ C.Justified lU := by
  obtain ⟨-, -, -, h4, h5, h6⟩ := union_cartel hc hap hLU hL
  exact hS.not_justified_of_surplus hU hB hout (by linarith)

end Lex.Employment

namespace Lex.EqualityII

variable {W : World} {C : Contract W}

/-- **A permanent preference is rejected where a temporary measure does better and its gain can be shared (every
chooser)**: `permanentPreference_not_justified` under the local premise. -/
theorem permanentPreference_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being}
    {k0 : C.State → ℝ} {lP lM : C.Law} {x0 Sp Sgood K : ℝ} (hS : Contract.SharesGain C G lP lM)
    (hP : Contract.Surplus C G k0 lP (x0 + Sp)) (hMs : Contract.Surplus C G k0 lM (x0 + Sgood - K))
    (hout : ∀ s b, b ∉ G → C.welfare lP s b ≤ C.welfare lM s b) (hlt : Sp < Sgood - K) : ¬ C.Justified lP :=
  hS.not_justified_of_surplus hP hMs hout (by linarith)

/-- **A criterion beaten by a feasible alternative is rejected where the gain can be shared (every chooser)**:
`proxy_not_justified` under the local premise. -/
theorem proxy_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lZ lA : C.Law} {ι : Type*} {I : Finset ι} {θ : ι → ℝ} {c x0 : ℝ} {d d' : ι → Bool}
    (hS : Contract.SharesGain C G lZ lA) (hZ : Contract.Surplus C G k0 lZ (x0 + Lex.matchSurplus I θ c d))
    (hAs : Contract.Surplus C G k0 lA (x0 + Lex.matchSurplus I θ c d'))
    (hout : ∀ s b, b ∉ G → C.welfare lZ s b ≤ C.welfare lA s b)
    (hlt : Lex.matchSurplus I θ c d < Lex.matchSurplus I θ c d') : ¬ C.Justified lZ :=
  hS.not_justified_of_surplus hZ hAs hout (by linarith)

/-- **A measure targeted by group is rejected where an individual signal exists and its gain can be shared (every
chooser)**: `groupTarget_not_justified` under the local premise. -/
theorem groupTarget_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lG lI : C.Law} {ι κ : Type*} {I : Finset ι} {θ : ι → ℝ} {c x0 : ℝ} (g : ι → κ) (D : κ → Bool)
    (hS : Contract.SharesGain C G lG lI)
    (hG : Contract.Surplus C G k0 lG (x0 + Lex.matchSurplus I θ c (fun i => D (g i))))
    (hI : Contract.Surplus C G k0 lI (x0 + Lex.matchSurplus I θ c (fun i => decide (c ≤ θ i))))
    (hout : ∀ s b, b ∉ G → C.welfare lG s b ≤ C.welfare lI s b) {i₀ : ι} (hi₀ : i₀ ∈ I)
    (herr : (D (g i₀) = true ∧ θ i₀ < c) ∨ (D (g i₀) = false ∧ c < θ i₀)) : ¬ C.Justified lG :=
  Employment.groupRule_not_justified_of_sharesGain hS hG hI hout hi₀ herr

/-- **A duty to adapt regardless of cost is rejected where the gain can be shared (every chooser)**:
`unconditionalDuty_not_justified` under the local premise. -/
theorem unconditionalDuty_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being}
    {k0 : C.State → ℝ} {lU lR : C.Law} {ι : Type*} {I : Finset ι} {gain cost : ι → ℝ} {x0 : ℝ}
    (hS : Contract.SharesGain C G lU lR)
    (hU : Contract.Surplus C G k0 lU (x0 + Lex.matchSurplus I (fun i => gain i - cost i) 0 (fun _ => true)))
    (hRs : Contract.Surplus C G k0 lR
      (x0 + Lex.matchSurplus I (fun i => gain i - cost i) 0 (fun i => decide (0 ≤ gain i - cost i))))
    (hout : ∀ s b, b ∉ G → C.welfare lU s b ≤ C.welfare lR s b) {i₀ : ι} (hi₀ : i₀ ∈ I)
    (hcost : gain i₀ < cost i₀) : ¬ C.Justified lU :=
  Employment.groupRule_not_justified_of_sharesGain hS hU hRs hout hi₀ (Or.inl ⟨rfl, by linarith⟩)

/-- **Accommodation by kind is rejected where the gain can be shared (every chooser)**:
`kindAccommodation_not_justified` under the local premise. -/
theorem kindAccommodation_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being}
    {k0 : C.State → ℝ} {lK lR : C.Law} {ι : Type*} {I : Finset ι} {gain cost : ι → ℝ} {x0 : ℝ}
    (kindOf : ι → Kind) (D : Kind → Bool) (hS : Contract.SharesGain C G lK lR)
    (hK : Contract.Surplus C G k0 lK
      (x0 + Lex.matchSurplus I (fun i => gain i - cost i) 0 (fun i => D (kindOf i))))
    (hRs : Contract.Surplus C G k0 lR
      (x0 + Lex.matchSurplus I (fun i => gain i - cost i) 0 (fun i => decide (0 ≤ gain i - cost i))))
    (hout : ∀ s b, b ∉ G → C.welfare lK s b ≤ C.welfare lR s b) {i₀ : ι} (hi₀ : i₀ ∈ I)
    (herr : (D (kindOf i₀) = true ∧ gain i₀ - cost i₀ < 0) ∨ (D (kindOf i₀) = false ∧ 0 < gain i₀ - cost i₀)) :
    ¬ C.Justified lK :=
  Employment.groupRule_not_justified_of_sharesGain hS hK hRs hout hi₀ herr

end Lex.EqualityII

namespace Lex.Associations

variable {W : World} {C : Contract W}

/-- **No duty to admit, at a sole gate, is rejected where the gain can be shared (every chooser)**:
`noDuty_not_justified` under the local premise. -/
theorem noDuty_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lN lD : C.Law} {g V e x0 : ℝ} (hS : Contract.SharesGain C G lN lD)
    (hN : Contract.Surplus C G k0 lN x0) (hD : Contract.Surplus C G k0 lD (x0 + (min V e - g)))
    (hout : ∀ s b, b ∉ G → C.welfare lN s b ≤ C.welfare lD s b) (hlt : g < min V e) : ¬ C.Justified lN :=
  hS.not_justified_of_surplus hN hD hout (by linarith [admitDuty_iff.2 hlt])

/-- **A duty to admit is rejected where substitutes are close and the gain can be shared (every chooser)**:
`duty_not_justified` under the local premise. -/
theorem duty_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lN lD : C.Law} {g V e x0 : ℝ} (hS : Contract.SharesGain C G lD lN)
    (hN : Contract.Surplus C G k0 lN x0) (hD : Contract.Surplus C G k0 lD (x0 + (min V e - g)))
    (hout : ∀ s b, b ∉ G → C.welfare lD s b ≤ C.welfare lN s b) (hlt : min V e < g) : ¬ C.Justified lD :=
  hS.not_justified_of_surplus hD hN hout (by linarith)

end Lex.Associations

/-! ## Constitution: borders (Chapter 1, Chapter 7) -/

namespace Lex.Polities

open Classical

variable {W : World} {C : Contract W}

/-- **A change of borders is judged by the total it gives the beings it affects, where the gain can be shared (every
chooser)**: `border_change_rejected` under the local premise. If the gain of `l'` over `l` can be shared within the
affected group `G`, nobody outside `G` is worse off under `l'`, and `G`'s total is higher under `l'` in some state,
then `l` is not justified. -/
theorem border_change_rejected_of_sharesGain {G : Finset W.Being} {l l' : C.Law} (hS : Contract.SharesGain C G l l')
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hgt : ∃ s, Contract.total C G l s < Contract.total C G l' s) : ¬ C.Justified l :=
  hS.not_justified hout hgt

/-- **Secession by the part alone is rejected where the remainder loses more and the union's gain can be shared
(every chooser)**: `secession_by_part_rejected` under the local premise. -/
theorem secession_by_part_rejected_of_sharesGain [Nonempty C.State] {S R : Finset W.Being} (hS : S.Nonempty)
    {lU lX : C.Law} (hSG : Contract.SharesGain C (S ∪ R) lX lU)
    (hgain : ∀ b ∈ S, C.expWelfare lU b < C.expWelfare lX b)
    (hout : ∀ s b, b ∉ S ∪ R → C.welfare lX s b ≤ C.welfare lU s b)
    (hloss : ∀ s, Contract.total C (S ∪ R) lX s < Contract.total C (S ∪ R) lU s) :
    0 < Contract.margin C S lX lU ∧ ¬ C.Justified lX :=
  ⟨Contract.margin_pos_of_all hS hgain, border_change_rejected_of_sharesGain hSG hout ⟨Classical.arbitrary _, hloss _⟩⟩

/-- **The remainder's veto is rejected where secession raises the total and its gain can be shared (every
chooser)**: `veto_by_remainder_rejected` under the local premise. -/
theorem veto_by_remainder_rejected_of_sharesGain [Nonempty C.State] {S R : Finset W.Being} (hR : R.Nonempty)
    {lU lX : C.Law} (hS : Contract.SharesGain C (S ∪ R) lU lX)
    (hkeep : ∀ b ∈ R, C.expWelfare lX b < C.expWelfare lU b)
    (hout : ∀ s b, b ∉ S ∪ R → C.welfare lU s b ≤ C.welfare lX s b)
    (hgain : ∀ s, Contract.total C (S ∪ R) lU s < Contract.total C (S ∪ R) lX s) :
    0 < Contract.margin C R lU lX ∧ ¬ C.Justified lU :=
  ⟨Contract.margin_pos_of_all hR hkeep, border_change_rejected_of_sharesGain hS hout ⟨Classical.arbitrary _, hgain _⟩⟩

end Lex.Polities

/-! ## Civil law (Chapter 3) -/

namespace Lex.Family

variable {W : World} {C : Contract W}

/-- **Compensation for the specific investment is required where the spouses can share the gain (every chooser)**:
`compensation_required` under the local premise. -/
theorem compensation_required_of_sharesGain [DecidableEq W.Being] {lN lC : C.Law} {x y : W.Being}
    {gain : C.State → ℝ} (hxy : x ≠ y) (hS : Contract.SharesGain C {x, y} lN lC)
    (htot : ∀ s, C.welfare lC s x + C.welfare lC s y = C.welfare lN s x + C.welfare lN s y + gain s)
    (hpos : ∃ s, 0 < gain s) (hrest : ∀ s b, b ≠ x → b ≠ y → C.welfare lN s b ≤ C.welfare lC s b) :
    ¬ C.Justified lN :=
  hS.not_justified_of_pairTotal hxy hrest (hpos.imp fun s hs => by rw [htot]; linarith)

/-- **The duty of support falls on the decider where the pair can share the saving (every chooser)**: `decider_duty`
under the local premise. -/
theorem decider_duty_of_sharesGain [DecidableEq W.Being] {lO lD : C.Law} {x y : W.Being} {gain : C.State → ℝ}
    (hxy : x ≠ y) (hS : Contract.SharesGain C {x, y} lO lD)
    (htot : ∀ s, C.welfare lD s x + C.welfare lD s y = C.welfare lO s x + C.welfare lO s y + gain s)
    (hpos : ∃ s, 0 < gain s) (hrest : ∀ s b, b ≠ x → b ≠ y → C.welfare lO s b ≤ C.welfare lD s b) :
    ¬ C.Justified lO :=
  compensation_required_of_sharesGain hxy hS htot hpos hrest

end Lex.Family

namespace Lex.Insolvency

variable {W : World} {C : Contract W}

/-- **Deviations from the entitlements are rejected where the saving can be shared (every chooser)**:
`deviation_not_justified` under the local premise. -/
theorem deviation_not_justified_of_sharesGain {G : Finset W.Being} {lD lA : C.Law} (h : Contract.Waste C G lD lA)
    (hS : Contract.SharesGain C G lD lA) : ¬ C.Justified lD :=
  hS.not_justified_of_waste h

/-- **The law without a duty to file is rejected where the creditors' safe value can be paid out for sure (every
chooser)**: `noDuty_not_justified` under the sure form of the local premise (`SharesSure`). -/
theorem noDuty_not_justified_of_sharesSure {G : Finset W.Being} {lN lF : C.Law} {Vs : ℝ}
    (hS : Contract.SharesSure C G lN lF) (hout : ∀ s b, b ∉ G → C.welfare lN s b ≤ C.welfare lF s b)
    (hsure : ∀ s, Contract.total C G lF s = Vs)
    (hmean : ∑ s ∈ C.states, C.prob s * Contract.total C G lN s < Contract.mass C * Vs) : ¬ C.Justified lN :=
  hS.not_justified hout hsure hmean

end Lex.Insolvency

namespace Lex.PropertyII

variable {W : World} {C : Contract W}

/-- **The rule that puts the loss on the dearer avoider is rejected where the price can share the saving (every
chooser)**: `dearerAvoider_not_justified` under the local premise. -/
theorem dearerAvoider_not_justified_of_sharesGain [Nonempty C.State] [DecidableEq W.Being] {o bu : W.Being}
    {lD lC : C.Law} (hS : Contract.SharesGain C {o, bu} lD lC) {κ : C.State → ℝ} {a b L : ℝ} (hab : a < b)
    (haL : a < L) (hout : ∀ s c, c ∉ ({o, bu} : Finset W.Being) → C.welfare lD s c ≤ C.welfare lC s c)
    (hD : ∀ s, Contract.total C {o, bu} lD s = κ s - borne b L)
    (hCt : ∀ s, Contract.total C {o, bu} lC s = κ s - borne a L) : ¬ C.Justified lD :=
  hS.costlier_not_justified hout hD hCt (cheaper_avoider_lt hab haL)

/-- **Rent control is rejected where the market's gain can be shared (every chooser)**: `rentControl_not_justified`
under the local premise. -/
theorem rentControl_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {lc lm : C.Law}
    (hS : Contract.SharesGain C G lc lm) {κ : C.State → ℝ} {dw : ℝ} (hdw : 0 < dw)
    (hout : ∀ s b, b ∉ G → C.welfare lc s b ≤ C.welfare lm s b) (hc : ∀ s, Contract.total C G lc s = κ s - dw)
    (hmk : ∀ s, Contract.total C G lm s = κ s) : ¬ C.Justified lc :=
  hS.costlier_not_justified hout hc (y := 0) (fun s => by rw [hmk s]; ring) hdw

end Lex.PropertyII

namespace Lex.CulturalProperty

variable {W : World} {C : Contract W}

/-- **A ban whose public value is below the owner's loss is rejected where the gain can be shared (every chooser)**:
`costlyBan_not_justified` under the local premise. -/
theorem costlyBan_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {lB lO : C.Law}
    (hS : Contract.SharesGain C G lB lO) {κ : C.State → ℝ} {vf vd g : ℝ}
    (hout : ∀ s b, b ∉ G → C.welfare lB s b ≤ C.welfare lO s b)
    (hB : ∀ s, Contract.total C G lB s = κ s + (vd + g))
    (hOt : ∀ s, Contract.total C G lO s = κ s + optionSurplus vf vd g) (hlt : vd + g < vf) : ¬ C.Justified lB :=
  hS.costlier_not_justified hout (x := -(vd + g)) (y := -optionSurplus vf vd g)
    (fun s => by rw [hB s]; ring) (fun s => by rw [hOt s]; ring) (by have := option_gt_ban hlt; linarith)

/-- **A stolen work stays its owner's against a good-faith buyer where owner and buyer can share the saving (every
chooser)**: `stolenWork_owner_wins` under the local premise. -/
theorem stolenWork_owner_wins_of_sharesGain [Nonempty C.State] [DecidableEq W.Being] {o bu : W.Being}
    {lKeep lReturn : C.Law} (hS : Contract.SharesGain C {o, bu} lKeep lReturn) {κ : C.State → ℝ} {k a L : ℝ}
    (hka : k < a) (hkL : k < L)
    (hout : ∀ s c, c ∉ ({o, bu} : Finset W.Being) → C.welfare lKeep s c ≤ C.welfare lReturn s c)
    (hK : ∀ s, Contract.total C {o, bu} lKeep s = κ s - PropertyII.borne a L)
    (hRt : ∀ s, Contract.total C {o, bu} lReturn s = κ s - PropertyII.borne k L) : ¬ C.Justified lKeep :=
  PropertyII.dearerAvoider_not_justified_of_sharesGain hS hka hkL hout hK hRt

end Lex.CulturalProperty

namespace Lex.Obligations

variable {W : World} {C : Contract W}

/-- **The rule that puts a risk on the costlier avoider is rejected where the parties can share the saving (every
chooser)**: `cheaper_bearer_not_justified` under the local premise. -/
theorem cheaper_bearer_not_justified_of_sharesGain [DecidableEq W.Being] {x y : W.Being} {lE lB : C.Law}
    {κ : C.State → ℝ} {cE cB : ℝ} (h : Contract.JointCost C x y lE lB κ (fun _ => cE) (fun _ => cB))
    (hxy : x ≠ y) (hS : Contract.SharesGain C {x, y} lE lB) (hlt : cB < cE) (s₀ : C.State) : ¬ C.Justified lE :=
  h.not_justified_of_sharesGain hxy hS ⟨s₀, hlt⟩

end Lex.Obligations

namespace Lex.ContractsII

variable {W : World} {C : Contract W}

/-- **The loss on the superior risk bearer where the price can pay a sure amount (every chooser weakly, the cautious
chooser strictly)**: `superiorRiskBearer` under the sure form of the local premise (`SharesSure`). -/
theorem superiorRiskBearer_of_sharesSure {G : Finset W.Being} {lY lX : C.Law} {y : W.Being}
    (hS : Contract.SharesSure C G lY lX) (hout : ∀ s b, b ∉ G → C.welfare lY s b ≤ C.welfare lX s b)
    (hy : y ∈ G) {s₁ s₂ : C.State} (hrisk : C.welfare lY s₁ y ≠ C.welfare lY s₂ y) : ¬ C.Justified lY :=
  hS.not_justified_of_risk hout hy hrisk

end Lex.ContractsII

namespace Lex.CommercialFinance

variable {W : World} {C : Contract W}

/-- **Secret liens are rejected where later lenders cannot verify and the saving can be shared (every chooser)**:
`hiddenLien_not_justified` under the local premise. -/
theorem hiddenLien_not_justified_of_sharesGain {G : Finset W.Being} {lS lN : C.Law} {κ : C.State → ℝ}
    (h : Contract.Costlier C G lS lN κ) (hS : Contract.SharesGain C G lS lN) : ¬ C.Justified lS :=
  h.not_justified_of_sharesGain hS

end Lex.CommercialFinance

namespace Lex.Transitions

/-- **Permanent grandfathering is rejected where the saving can be shared (every chooser)**:
`permanent_grandfathering_not_justified` under the local premise. -/
theorem permanent_grandfathering_not_justified_of_sharesGain {W : World} {C : Contract W} [Nonempty C.State]
    {G : Finset W.Being} {lP lE : C.Law} (hS : Contract.SharesGain C G lP lE) {κ : C.State → ℝ}
    {P : Finset ℕ} {h : ℝ} {c : ℕ → ℝ} (hout : ∀ s b, b ∉ G → C.welfare lP s b ≤ C.welfare lE s b)
    (hP : ∀ s, Contract.total C G lP s = κ s - gfCost P P h c)
    (hE : ∀ s, Contract.total C G lE s = κ s - gfCost P (effSet P h c) h c) {t : ℕ} (ht : t ∈ P) (hlt : c t < h) :
    ¬ C.Justified lP :=
  hS.costlier_not_justified hout hP hE (permanent_lt ht hlt)

end Lex.Transitions

/-! ## Competition, intermediaries, health, corporations (Chapters 3, 5) -/

namespace Lex.Antitrust

variable {W : World} {C : Contract W}

/-- **A ban on vertical integration that ends double marginalization is rejected where the two firms can share the
gain (every chooser)**: `separation_not_justified` under the local premise. -/
theorem separation_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lSep lInt : C.Law} {πS πI : ℝ} (hSG : Contract.SharesGain C G lSep lInt)
    (hS : Contract.Surplus C G k0 lSep πS) (hIs : Contract.Surplus C G k0 lInt πI)
    (hout : ∀ s b, b ∉ G → C.welfare lSep s b ≤ C.welfare lInt s b) (hlt : πS < πI) : ¬ C.Justified lSep :=
  hSG.not_justified_of_surplus hS hIs hout hlt

/-- **Blocking a merger that raises total surplus is rejected where the gain can be shared (every chooser)**:
`blocking_not_justified` under the local premise. -/
theorem blocking_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lBlock lMerge : C.Law} {x y : ℝ} (hS : Contract.SharesGain C G lBlock lMerge)
    (hB : Contract.Surplus C G k0 lBlock x) (hMs : Contract.Surplus C G k0 lMerge y)
    (hout : ∀ s b, b ∉ G → C.welfare lBlock s b ≤ C.welfare lMerge s b) (hxy : x < y) : ¬ C.Justified lBlock :=
  hS.not_justified_of_surplus hB hMs hout hxy

end Lex.Antitrust

namespace Lex.Intermediaries

variable {W : World} {C : Contract W}

/-- **Blocking is rejected where non-discrimination costs less than the users' loss and the gain can be shared
(every chooser)**: `blocking_not_justified` under the local premise. -/
theorem blocking_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lB lN : C.Law} {x Δ e : ℝ} (hS : Contract.SharesGain C G lB lN)
    (hB : Contract.Surplus C G k0 lB (x - Δ)) (hNS : Contract.Surplus C G k0 lN (x - e))
    (hout : ∀ s b, b ∉ G → C.welfare lB s b ≤ C.welfare lN s b) (hlt : e < Δ) : ¬ C.Justified lB :=
  hS.not_justified_of_loss hB hNS hout hlt

end Lex.Intermediaries

namespace Lex.Health

variable {W : World} {C : Contract W}

open Classical in
/-- **A package that omits a treatment above the threshold is rejected where the gain can be shared (every
chooser)**: `omission_not_justified` under the local premise. -/
theorem omission_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {lS lP : C.Law}
    {κ : C.State → ℝ} {ι : Type*} {U S : Finset ι} {g c : ι → ℝ} {k : ℝ} {i : ι}
    (hSG : Contract.SharesGain C G lS lP) (hout : ∀ s b, b ∉ G → C.welfare lS s b ≤ C.welfare lP s b)
    (hS : S ⊆ U) (hiU : i ∈ U) (hiS : i ∉ S) (hpos : 0 < g i - k * c i)
    (hlS : ∀ s, Contract.total C G lS s = κ s + ∑ j ∈ S, (g j - k * c j))
    (hlP : ∀ s, Contract.total C G lP s = κ s + ∑ j ∈ U.filter (fun j => 0 ≤ g j - k * c j), (g j - k * c j)) :
    ¬ C.Justified lS := by
  have h1 := package_add (S := S) (g := g) (c := c) (k := k) hiS hpos
  have h2 := package_optimal U (insert i S) (Finset.insert_subset hiU hS) g c k
  exact hSG.costlier_not_justified (κ := κ) (x := -∑ j ∈ S, (g j - k * c j))
    (y := -∑ j ∈ U.filter (fun j => 0 ≤ g j - k * c j), (g j - k * c j)) hout
    (fun s => by rw [hlS s]; ring) (fun s => by rw [hlP s]; ring) (by linarith)

end Lex.Health

namespace Lex.CorporationsIII

variable {W : World} {C : Contract W}

/-- **Liability for honest losses is rejected where the gain can be shared (every chooser)**:
`outcomeLiability_not_justified` under the local premise. -/
theorem outcomeLiability_not_justified_of_sharesGain {G : Finset W.Being} {lX lE : C.Law} {ι : Type*}
    {I : Finset ι} {base : C.State → ℝ} {v : C.State → ι → ℝ} {go : C.State → ι → Prop}
    (hX : Contract.Alloc C G lX I base v go) (hE : Contract.Alloc C G lE I base v fun s i => 0 < v s i)
    (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (herr : ∃ s, ∃ i ∈ I, ¬ go s i ∧ 0 < v s i) (hS : Contract.SharesGain C G lX lE) : ¬ C.Justified lX := by
  obtain ⟨s, i, hi, h1, h2⟩ := herr
  exact Contract.Alloc.not_justified_of_sharesGain hX hE hout ⟨s, i, hi, Or.inr ⟨h1, h2⟩⟩ hS

end Lex.CorporationsIII

/-! ## Further rejections (second batch) -/

namespace Lex.Utilities

variable {W : World} {C : Contract W}

/-- **A uniform markup is rejected where Ramsey pricing's gain can be shared (every chooser)**:
`uniform_markup_not_justified` under the local premise. -/
theorem uniform_markup_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lU lR : C.Law} {x Du Dr e : ℝ} (hS : Contract.SharesGain C G lU lR)
    (hUs : Contract.Surplus C G k0 lU (x - Du)) (hRs : Contract.Surplus C G k0 lR (x - Dr - e))
    (hout : ∀ s b, b ∉ G → C.welfare lU s b ≤ C.welfare lR s b) (he : Dr + e < Du) : ¬ C.Justified lU :=
  hS.not_justified_of_surplus hUs hRs hout (by linarith)

/-- **Rate-of-return regulation is rejected where a price cap's gain can be shared (every chooser)**:
`ror_not_justified` under the local premise. -/
theorem ror_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lRor lCap : C.Law} {x Wst e : ℝ} (hS : Contract.SharesGain C G lRor lCap)
    (hR : Contract.Surplus C G k0 lRor (x - Wst)) (hCp : Contract.Surplus C G k0 lCap (x - e))
    (hout : ∀ s b, b ∉ G → C.welfare lRor s b ≤ C.welfare lCap s b) (he : e < Wst) : ¬ C.Justified lRor :=
  hS.not_justified_of_surplus hR hCp hout (by linarith)

/-- **A cross-subsidy is rejected where a direct subsidy's gain can be shared (every chooser)**:
`crossSubsidy_not_justified` under the local premise. -/
theorem crossSubsidy_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lX lD : C.Law} {x Dx lam S e : ℝ} (hS : Contract.SharesGain C G lX lD)
    (hXs : Contract.Surplus C G k0 lX (x - Dx)) (hDs : Contract.Surplus C G k0 lD (x - (lam * S + e)))
    (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lD s b) (he : lam * S + e < Dx) : ¬ C.Justified lX :=
  hS.not_justified_of_surplus hXs hDs hout (by linarith)

/-- **Access at cost is rejected where the efficient component price's gain can be shared (every chooser)**:
`costAccess_not_justified` under the local premise. -/
theorem costAccess_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lCost lEcpr : C.Law} {x cE cI qE e : ℝ} (hS : Contract.SharesGain C G lCost lEcpr)
    (hC : Contract.Surplus C G k0 lCost (x - (cE - cI) * qE)) (hEc : Contract.Surplus C G k0 lEcpr (x - e))
    (hout : ∀ s b, b ∉ G → C.welfare lCost s b ≤ C.welfare lEcpr s b) (he : e < (cE - cI) * qE) :
    ¬ C.Justified lCost :=
  hS.not_justified_of_surplus hC hEc hout (by linarith)

end Lex.Utilities

namespace Lex.Treaties

variable {W : World} {C : Contract W}

/-- **A treaty's loss on the party that can bear it, where a sure amount can be paid (every chooser weakly, the
cautious chooser strictly)**: `change_of_circumstances` under the sure form of the local premise. -/
theorem change_of_circumstances_of_sharesSure {G : Finset W.Being} {lY lX : C.Law} {y : W.Being}
    (hS : Contract.SharesSure C G lY lX) (hout : ∀ s b, b ∉ G → C.welfare lY s b ≤ C.welfare lX s b)
    (hy : y ∈ G) {s₁ s₂ : C.State} (hrisk : C.welfare lY s₁ y ≠ C.welfare lY s₂ y) : ¬ C.Justified lY :=
  hS.not_justified_of_risk hout hy hrisk

end Lex.Treaties

namespace Lex.Transport

variable {W : World} {C : Contract W}

/-- **The nautical-fault exception is rejected where carrier and shipper can share the saving (every chooser)**:
`nauticalFault_not_justified` under the local premise. -/
theorem nauticalFault_not_justified_of_sharesGain [DecidableEq W.Being] {x y : W.Being} {lE lL : C.Law}
    {κ c c' : C.State → ℝ} (h : Contract.JointCost C x y lE lL κ c c') (hxy : x ≠ y)
    (hS : Contract.SharesGain C {x, y} lE lL) (hlt : ∃ s, c' s < c s) : ¬ C.Justified lE :=
  h.not_justified_of_sharesGain hxy hS hlt

end Lex.Transport

namespace Lex.TradeII

variable {W : World} {C : Contract W}

/-- **A safeguard duty is rejected where free trade's gain can be shared (every chooser)**: `safeguard_not_justified`
under the local premise. -/
theorem safeguard_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {lS lC : C.Law}
    {κ : C.State → ℝ} {α pw t : ℝ} (hS : Contract.SharesGain C G lS lC)
    (hout : ∀ s b, b ∉ G → C.welfare lS s b ≤ C.welfare lC s b)
    (hlS : ∀ s, Contract.total C G lS s = κ s + International.tariffSurplus α pw t)
    (hlC' : ∀ s, Contract.total C G lC s = κ s + International.tariffSurplus α pw 0) (ht : t ≠ 0) :
    ¬ C.Justified lS :=
  duty_not_justified_of_sharesGain hS hout hlS hlC' ht

/-- **Nash tariffs are rejected where free trade's gain can be shared (every chooser)**: `nashTariffs_not_justified`
under the local premise. -/
theorem nashTariffs_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {lN lB : C.Law}
    {κ : C.State → ℝ} {a t : ℝ} (hS : Contract.SharesGain C G lN lB)
    (hout : ∀ s b, b ∉ G → C.welfare lN s b ≤ C.welfare lB s b)
    (hlN : ∀ s, Contract.total C G lN s = κ s + (payoff a t t + payoff a t t))
    (hlB' : ∀ s, Contract.total C G lB s = κ s + (payoff a 0 0 + payoff a 0 0)) (ht : t ≠ 0) :
    ¬ C.Justified lN :=
  hS.not_justified_of_total hout hlN hlB' (by rw [payoff_sym, payoff_sym]; linarith [sq_pos_of_ne_zero ht])

/-- **Currency manipulation is rejected where free trade's gain can be shared (every chooser)**:
`manipulation_not_justified` under the local premise. -/
theorem manipulation_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {lM lF : C.Law}
    {κ : C.State → ℝ} {a b t : ℝ} (hS : Contract.SharesGain C G lM lF)
    (hout : ∀ s x, x ∉ G → C.welfare lM s x ≤ C.welfare lF s x)
    (hlM : ∀ s, Contract.total C G lM s = κ s + (worldSurplus a t + exportWorld b t))
    (hlF' : ∀ s, Contract.total C G lF s = κ s + (worldSurplus a 0 + exportWorld b 0)) (ht : t ≠ 0) :
    ¬ C.Justified lM :=
  hS.not_justified_of_total hout hlM hlF' (by rw [manipulation_loss]; linarith [sq_pos_of_ne_zero ht])

/-- **Discriminating tariffs are rejected where the uniform tariff's gain can be shared (every chooser)**:
`discrimination_not_justified` under the local premise. -/
theorem discrimination_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {lD lM : C.Law}
    {κ : C.State → ℝ} {p t₁ t₂ : ℝ} (hS : Contract.SharesGain C G lD lM)
    (hout : ∀ s b, b ∉ G → C.welfare lD s b ≤ C.welfare lM s b)
    (hlD : ∀ s, Contract.total C G lD s = κ s + -supplyCost (p - t₁) (p - t₂))
    (hlM' : ∀ s, Contract.total C G lM s = κ s + -supplyCost (p - (t₁ + t₂) / 2) (p - (t₁ + t₂) / 2))
    (ht : t₁ ≠ t₂) : ¬ C.Justified lD :=
  hS.not_justified_of_total hout hlD hlM' (by
    have := (discrimination_extra p t₁ t₂).2
    linarith [sq_pos_of_ne_zero (sub_ne_zero.2 ht)])

/-- **A border charge other than the harm is rejected where the gain can be shared (every chooser)**:
`border_charge_not_justified` under the local premise. -/
theorem border_charge_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {lB lH : C.Law}
    {κ : C.State → ℝ} {c h b : ℝ} (hS : Contract.SharesGain C G lB lH)
    (hout : ∀ s x, x ∉ G → C.welfare lB s x ≤ C.welfare lH s x)
    (hlB : ∀ s, Contract.total C G lB s = κ s + mWorld c h h b)
    (hlH' : ∀ s, Contract.total C G lH s = κ s + mWorld c h h h) (hb : b ≠ h) : ¬ C.Justified lB :=
  hS.not_justified_of_total hout hlB hlH' (by
    rw [border_adjustment, border_adjustment]
    have := sq_pos_of_ne_zero (sub_ne_zero.2 hb)
    nlinarith)

end Lex.TradeII

namespace Lex.TaxInternational

variable {W : World} {C : Contract W}

/-- **A location wedge is rejected where the gain can be shared (every chooser)**: `wedge_not_justified` under the
local premise. -/
theorem wedge_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {l l' : C.Law}
    {a₁ a₂ K d : ℝ} (hd : d ≠ 0) (hS : Contract.SharesGain C G l l')
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hacc : ∀ s, Contract.total C G l s - out a₁ a₂ K (kEq a₁ a₂ K d) =
      Contract.total C G l' s - out a₁ a₂ K (kEq a₁ a₂ K 0)) : ¬ C.Justified l :=
  MarketFailures.not_justified_of_deadweight_of_sharesGain hS (location_loss_pos hd) hout hacc

/-- **A reach that costs more than it collects is rejected where the saving can be shared (every chooser)**:
`reach_not_justified` under the local premise. -/
theorem reach_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {l l' : C.Law}
    {μ θ t R c : ℝ} (hc : c < μ * ((1 - θ) * (t * R))) (hS : Contract.SharesGain C G l l')
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hacc : ∀ s, Contract.total C G l s - (-(μ * ((1 - θ) * (t * R)))) = Contract.total C G l' s - (-c)) :
    ¬ C.Justified l :=
  MarketFailures.not_justified_of_deadweight_of_sharesGain hS (by linarith) hout hacc

/-- **A national rule is rejected where the common rule's gain can be shared (every chooser)**:
`national_rule_not_justified` under the local premise. -/
theorem national_rule_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {l l' : C.Law}
    {a₁ a₂ s K : ℝ} (hs : s * a₂ ≠ 0) (hS : Contract.SharesGain C G l l')
    (hout : ∀ st b, b ∉ G → C.welfare l st b ≤ C.welfare l' st b)
    (hacc : ∀ st, Contract.total C G l st - worldY a₁ a₂ K (a₁ - (1 - s) * a₂) =
      Contract.total C G l' st - worldY a₁ a₂ K (a₁ - a₂)) : ¬ C.Justified l := by
  have hlt : worldY a₁ a₂ K (a₁ - (1 - s) * a₂) < worldY a₁ a₂ K (a₁ - a₂) := by
    have := national_rule_loss a₁ a₂ s K
    have : 0 < (s * a₂) ^ 2 := by positivity
    linarith
  exact MarketFailures.not_justified_of_deadweight_of_sharesGain hS hlt hout hacc

/-- **Deferral is rejected where the gain can be shared (every chooser)**: `deferral_not_justified` under the local
premise. -/
theorem deferral_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {l l' : C.Law}
    {a₁ a₂ K τ r : ℝ} {n : ℕ} (hτ : 0 < τ) (hr : 0 < r) (hn : 0 < n) (hS : Contract.SharesGain C G l l')
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hacc : ∀ s, Contract.total C G l s - out a₁ a₂ K (kEq a₁ a₂ K (τ - τ / (1 + r) ^ n)) =
      Contract.total C G l' s - out a₁ a₂ K (kEq a₁ a₂ K 0)) : ¬ C.Justified l :=
  wedge_not_justified_of_sharesGain (deferral_wedge_pos hτ hr hn).ne' hS hout hacc

end Lex.TaxInternational

namespace Lex.TaxBases

variable {W : World} {C : Contract W}

/-- **An excise other than the harm is rejected where the gain can be shared (every chooser)**:
`excise_not_justified` under the local premise. -/
theorem excise_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {β h R x tp τ t : ℝ}
    (hne : tp ≠ h) {l l' : C.Law} (hS : Contract.SharesGain C G l l')
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hacc : ∀ s, Contract.total C G l s - Tax.surplus β h R x tp τ t =
      Contract.total C G l' s - Tax.surplus β h R x h τ t) : ¬ C.Justified l :=
  MarketFailures.not_justified_of_deadweight_of_sharesGain hS (excise_loss hne) hout hacc

end Lex.TaxBases

namespace Lex.Succession

variable {W : World} {C : Contract W}

/-- **No forced share for adults who can support themselves, where the gain can be shared (every chooser)**:
`ForcedShare.not_justified` under the local premise. -/
theorem ForcedShare.not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {lN lF : C.Law}
    {κ : C.State → ℝ} {d : ℝ} (h : ForcedShare C G lN lF κ d) (hS : Contract.SharesGain C G lF lN) :
    ¬ C.Justified lF :=
  hS.costlier_not_justified h.outside (x := d) (y := 0) h.forced_total (fun s => by rw [h.free_total]; ring)
    h.cost_pos

end Lex.Succession

namespace Lex.SocialInsurance

variable {W : World} {C : Contract W}

/-- **Tort is rejected where no-fault compensation costs less and the saving can be shared (every chooser)**:
`tort_not_justified` under the local premise. -/
theorem tort_not_justified_of_sharesGain {X : Type*} [Nonempty C.State] {G : Finset W.Being}
    {k0 : C.State → ℝ} {lT lN : C.Law} {x0 : ℝ} {c π : X → ℝ} {H AN AT : ℝ} {xN xT : X}
    (hS : Contract.SharesGain C G lT lN)
    (hTs : Contract.Surplus C G k0 lT (x0 - adminCost c π H AT xT))
    (hNs : Contract.Surplus C G k0 lN (x0 - adminCost c π H AN xN))
    (hout : ∀ s b, b ∉ G → C.welfare lT s b ≤ C.welfare lN s b)
    (hmin : Lex.Minimizes (adminCost c π H AN) xN) (hπ : 0 < π xT) (hA : AN < AT) : ¬ C.Justified lT :=
  hS.not_justified_of_surplus hTs hNs hout (by linarith [noFault_lt hmin hπ hA])

end Lex.SocialInsurance

namespace Lex.SecuritiesII

variable {W : World} {C : Contract W} {G : Finset W.Being}

/-- **An auditor under the issuer's control is rejected where an independent one's gain can be shared (every
chooser)**: `captured_audit_not_justified` under the local premise. -/
theorem captured_audit_not_justified_of_sharesGain {ι : Type*} {I : Finset ι} {base : C.State → ℝ}
    {v : C.State → ι → ℝ} {lK lI : C.Law} {Made Missed : C.State → ι → Prop}
    (hK : Contract.Alloc C G lK I base v fun s i => Made s i)
    (hI : Contract.Alloc C G lI I base v fun s i => Made s i ∧ Missed s i)
    (hout : ∀ s b, b ∉ G → C.welfare lK s b ≤ C.welfare lI s b) (hv : ∀ s, ∀ i ∈ I, v s i ≤ 0)
    (hcatch : ∃ s, ∃ i ∈ I, Made s i ∧ ¬ Missed s i ∧ v s i < 0) (hS : Contract.SharesGain C G lK lI) :
    ¬ C.Justified lK := by
  refine Contract.Alloc.not_justified_of_corrects_sharesGain hK hI hout (fun s i hi _ _ => hv s i hi)
    (fun s i _ h hn => absurd h.1 hn) ?_ hS
  obtain ⟨s, i, hi, hm, hn, hlt⟩ := hcatch
  exact ⟨s, i, hi, Or.inl ⟨hm, fun h => hn h.2, hlt⟩⟩

end Lex.SecuritiesII

namespace Lex.Securities

variable {W : World} {C : Contract W} {G : Finset W.Being} {ι : Type*} {I : Finset ι} {base : C.State → ℝ}

/-- **Separate national procedures are rejected where a single procedure's gain can be shared (every chooser)**:
`single_procedure_not_justified` under the local premise. -/
theorem single_procedure_not_justified_of_sharesGain {lT lS : C.Law} {v : C.State → ι → ℝ}
    (hTr : Contract.Alloc C G lT I base v fun _ _ => False)
    (hS : Contract.Alloc C G lS I base v fun s i => 0 < v s i)
    (hout : ∀ s b, b ∉ G → C.welfare lT s b ≤ C.welfare lS s b) (hgain : ∃ s, ∃ i ∈ I, 0 < v s i)
    (hSG : Contract.SharesGain C G lT lS) : ¬ C.Justified lT := by
  refine Contract.Alloc.not_justified_of_sharesGain hTr hS hout ?_ hSG
  obtain ⟨s, i, hi, hv⟩ := hgain
  exact ⟨s, i, hi, Or.inr ⟨not_false, hv⟩⟩

/-- **The market rule is rejected in favour of the fair-exit rule where the gain can be shared (every chooser)**:
`mr_not_justified` under the local premise. -/
theorem mr_not_justified_of_sharesGain {lM lX : C.Law} {deal : C.State → ι → Deal}
    (hp : ∀ s, ∀ i ∈ I, (deal s i).Proper)
    (hM : Contract.Alloc C G lM I base (fun s i => (deal s i).gain)
      fun s i => MRGo (deal s i).α (deal s i).vI (deal s i).bI (deal s i).vB (deal s i).bB)
    (hX : Contract.Alloc C G lX I base (fun s i => (deal s i).gain)
      fun s i => FXGo (deal s i).α (deal s i).vI (deal s i).bI (deal s i).vB (deal s i).bB)
    (hout : ∀ s b, b ∉ G → C.welfare lM s b ≤ C.welfare lX s b)
    (hloot : ∃ s, ∃ i ∈ I, MRGo (deal s i).α (deal s i).vI (deal s i).bI (deal s i).vB (deal s i).bB ∧
      (deal s i).gain < 0)
    (hS : Contract.SharesGain C G lM lX) : ¬ C.Justified lM := by
  refine Contract.Alloc.not_justified_of_corrects_sharesGain hM hX hout (fun s i hi hm hx => ?_)
    (fun s i hi hx hm => ?_) ?_ hS
  · obtain ⟨-, h1, -, -⟩ := hp s i hi
    have : ¬ EffGo (deal s i).vI (deal s i).bI (deal s i).vB (deal s i).bB := fun he =>
      hx ((fx_iff h1).2 ⟨hm, he⟩)
    rw [Deal.effGo_iff] at this
    linarith
  · obtain ⟨-, h1, -, -⟩ := hp s i hi
    exact absurd ((fx_iff h1).1 hx).1 hm
  · obtain ⟨s, i, hi, hm, hg⟩ := hloot
    obtain ⟨-, h1, -, -⟩ := hp s i hi
    refine ⟨s, i, hi, Or.inl ⟨hm, fun hx => ?_, hg⟩⟩
    have := (Deal.effGo_iff _).1 (fx_efficient h1 hx)
    linarith

/-- **The equal-opportunity rule is rejected in favour of the fair-exit rule where the gain can be shared (every
chooser)**: `eor_not_justified` under the local premise. -/
theorem eor_not_justified_of_sharesGain {lE lX : C.Law} {deal : C.State → ι → Deal}
    (hp : ∀ s, ∀ i ∈ I, (deal s i).Proper)
    (hE : Contract.Alloc C G lE I base (fun s i => (deal s i).gain)
      fun s i => EORGo (deal s i).α (deal s i).vI (deal s i).bI (deal s i).vB (deal s i).bB)
    (hX : Contract.Alloc C G lX I base (fun s i => (deal s i).gain)
      fun s i => FXGo (deal s i).α (deal s i).vI (deal s i).bI (deal s i).vB (deal s i).bB)
    (hout : ∀ s b, b ∉ G → C.welfare lE s b ≤ C.welfare lX s b)
    (hblock : ∃ s, ∃ i ∈ I, FXGo (deal s i).α (deal s i).vI (deal s i).bI (deal s i).vB (deal s i).bB ∧
      ¬ EORGo (deal s i).α (deal s i).vI (deal s i).bI (deal s i).vB (deal s i).bB ∧ 0 < (deal s i).gain)
    (hS : Contract.SharesGain C G lE lX) : ¬ C.Justified lE := by
  refine Contract.Alloc.not_justified_of_corrects_sharesGain hE hX hout (fun s i hi he hx => ?_)
    (fun s i hi hx _ => ?_) ?_ hS
  · obtain ⟨h0, h1, hbI, hbB⟩ := hp s i hi
    exact absurd (eor_fx h0 h1 hbI hbB he) hx
  · obtain ⟨-, h1, -, -⟩ := hp s i hi
    exact (Deal.effGo_iff _).1 (fx_efficient h1 hx)
  · obtain ⟨s, i, hi, hx, he, hg⟩ := hblock
    exact ⟨s, i, hi, Or.inr ⟨hx, he, hg⟩⟩

end Lex.Securities

namespace Lex.Resources

variable {W : World} {C : Contract W}

/-- **Zonal pricing is rejected where nodal pricing's gain can be shared (every chooser)**: `zonal_not_justified`
under the local premise. -/
theorem zonal_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {κ : C.State → ℝ}
    {lZ lN : C.Law} {Lz e : ℝ} (hS : Contract.SharesGain C G lZ lN)
    (hZ : ∀ s, Contract.total C G lZ s = κ s + -Lz) (hNt : ∀ s, Contract.total C G lN s = κ s + -e)
    (hout : ∀ s b, b ∉ G → C.welfare lZ s b ≤ C.welfare lN s b) (he : e < Lz) : ¬ C.Justified lZ :=
  hS.not_justified_of_surplus hZ hNt hout (by linarith)

/-- **A transfer rule that loses surplus is rejected where the better rule's gain can be shared (every chooser)**:
`transferRule_not_justified` under the local premise. -/
theorem transferRule_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {κ : C.State → ℝ}
    {lX lH : C.Law} {gX gH : ℝ} (hS : Contract.SharesGain C G lX lH)
    (hX : ∀ s, Contract.total C G lX s = κ s + gX) (hHt : ∀ s, Contract.total C G lH s = κ s + gH)
    (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lH s b) (hg : gX < gH) : ¬ C.Justified lX :=
  hS.not_justified_of_surplus hX hHt hout hg

end Lex.Resources

namespace Lex.QuickWins

variable {W : World} {C : Contract W}

/-- **One verifier is rejected where a second's saving can be shared (every chooser)**:
`one_verifier_not_justified` under the local premise. -/
theorem one_verifier_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {l1 l2 : C.Law}
    {κ : C.State → ℝ} {π H c p e j : ℝ} (hS : Contract.SharesGain C G l1 l2)
    (hout : ∀ s x, x ∉ G → C.welfare l1 s x ≤ C.welfare l2 s x)
    (h1 : ∀ s, Contract.total C G l1 s = κ s + -(π * missChance p e * H))
    (h2 : ∀ s, Contract.total C G l2 s = κ s + (-c - π * missChance p j * H))
    (hc : c < π * ((1 - p) * (e - j)) * H) : ¬ C.Justified l1 := by
  refine hS.not_justified_of_total hout h1 h2 ?_
  have key : π * missChance p e * H - π * missChance p j * H = π * ((1 - p) * (e - j)) * H := by
    unfold missChance
    ring
  linarith

/-- **Cover for intentional acts is rejected where the saving can be shared (every chooser)**: `cover_not_justified`
under the local premise. -/
theorem cover_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {lI lX : C.Law}
    {κ : C.State → ℝ} {g μ h : ℝ} (hS : Contract.SharesGain C G lI lX)
    (hout : ∀ s x, x ∉ G → C.welfare lI s x ≤ C.welfare lX s x)
    (hI : ∀ s, Contract.total C G lI s = κ s + (if 0 < keeps g μ h 1 then g - h else 0))
    (hX : ∀ s, Contract.total C G lX s = κ s + (if 0 < keeps g μ h 0 then g - h else 0))
    (hdet : g + μ ≤ h) (hpos : 0 < g + μ) (hlt : g < h) : ¬ C.Justified lI := by
  have e1 : (if 0 < keeps g μ h 1 then g - h else 0) = g - h := ite_eq_left (insured_acts h hpos)
  have e0 : (if 0 < keeps g μ h 0 then g - h else 0) = 0 :=
    ite_eq_right (not_lt.2 ((deterred_iff g μ h 0).2 (by linarith)))
  refine hS.not_justified_of_total hout (κ := κ) (x := g - h) (y := 0) (fun s => ?_) (fun s => ?_) (by linarith)
  · rw [hI, e1]
  · rw [hX, e0]

end Lex.QuickWins

namespace Lex.Litigation

variable {W : World} {C : Contract W}

/-- **A fee rule that brings suits against their social value is rejected where the gain can be shared (every
chooser)**: `suit_fee_not_justified` under the local premise. -/
theorem suit_fee_not_justified_of_sharesGain {ι : Type*} {G : Finset W.Being} {I : Finset ι} {w : ι → ℝ}
    {κ : C.State → ℝ} {J Δ cp cd cs : ι → ℝ} {τ : ℝ} {l l' : C.Law} [Nonempty C.State]
    (h : Contract.Selects C G I w (fun i => socialValue (Δ i) (cp i) (cd i) (cs i)) κ l (suesWith J cp τ))
    (h' : Contract.Selects C G I w (fun i => socialValue (Δ i) (cp i) (cd i) (cs i)) κ l'
      (Selection.best fun i => socialValue (Δ i) (cp i) (cd i) (cs i)))
    (hw : ∀ i ∈ I, 0 ≤ w i) (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b) {i₀ : ι} (hi : i₀ ∈ I)
    (hw₀ : 0 < w i₀)
    (hm : Selection.Mismatch (fun i => socialValue (Δ i) (cp i) (cd i) (cs i)) (suesWith J cp τ) i₀)
    (hS : Contract.SharesGain C G l l') : ¬ C.Justified l :=
  h.not_justified_of_sharesGain h' hw hout hi hw₀ hm hS

/-- **A limitation period that bars claims against their value is rejected where the gain can be shared (every
chooser)**: `limitation_not_justified` under the local premise. -/
theorem limitation_not_justified_of_sharesGain {G : Finset W.Being} {N : ℕ} {w D : ℕ → ℝ} {κ : C.State → ℝ}
    {lX lP : C.Law} {d : ℕ → Bool} [Nonempty C.State] (hX : Contract.Selects C G (Finset.range N) w D κ lX d)
    (hP : Contract.Selects C G (Finset.range N) w D κ lP (Selection.best D))
    (hw : ∀ i ∈ Finset.range N, 0 ≤ w i) (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lP s b)
    {t₀ : ℕ} (ht : t₀ < N) (hw₀ : 0 < w t₀) (hm : Selection.Mismatch D d t₀)
    (hS : Contract.SharesGain C G lX lP) : ¬ C.Justified lX :=
  hX.not_justified_of_sharesGain hP hw hout (Finset.mem_range.2 ht) hw₀ hm hS

end Lex.Litigation

namespace Lex.Lineages

variable {W : World} {C : Contract W}

open Classical in
/-- **Ownership of a being is beaten by a contract where the pair can share the gain (every chooser)**:
`ownership_beaten_by_contract` under the local premise. -/
theorem ownership_beaten_by_contract_of_sharesGain {o b : W.Being} {lO lK : C.Law}
    (hS : Contract.SharesGain C {o, b} lO lK)
    (hout : ∀ s c, c ∉ ({o, b} : Finset W.Being) → C.welfare lO s c ≤ C.welfare lK s c)
    (hgt : ∃ s, Contract.total C {o, b} lO s < Contract.total C {o, b} lK s) : ¬ C.Justified lO :=
  hS.not_justified hout hgt

end Lex.Lineages

namespace Lex.Intermediaries

variable {W : World} {C : Contract W}

/-- **Strict liability of hosts is rejected where immunity's gain can be shared (every chooser)**:
`strict_not_justified` under the local premise. -/
theorem strict_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lS lI : C.Law} {x n α q v H : ℝ} (hS : Contract.SharesGain C G lS lI)
    (hSS : Contract.Surplus C G k0 lS (x + n * strictW α q v H))
    (hIS : Contract.Surplus C G k0 lI (x + n * immW q v H))
    (hout : ∀ s b, b ∉ G → C.welfare lS s b ≤ C.welfare lI s b) (hn : 0 < n)
    (h1 : α * ((1 - q) * v) < q * H) (h2 : q * H < (1 - q) * v) : ¬ C.Justified lS :=
  hS.not_justified_of_per_item hSS hIS hout hn (collateral_censorship h1 h2)

/-- **A ban on priority is rejected where priority's saving can be shared (every chooser)**:
`priority_ban_not_justified` under the local premise. -/
theorem priority_ban_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lBan lP : C.Law} {x n c₁ c₂ e : ℝ} (hS : Contract.SharesGain C G lBan lP)
    (hBan : Contract.Surplus C G k0 lBan (x - n * fifoCost c₁ c₂))
    (hPS : Contract.Surplus C G k0 lP (x - (n * prioCost c₁ c₂ + e)))
    (hout : ∀ s b, b ∉ G → C.welfare lBan s b ≤ C.welfare lP s b) (hlt : e < n * ((c₁ - c₂) / 2)) :
    ¬ C.Justified lBan := by
  refine hS.not_justified_of_loss hBan hPS hout ?_
  have := priority_saves c₁ c₂
  have e2 : n * fifoCost c₁ c₂ = n * prioCost c₁ c₂ + n * ((c₁ - c₂) / 2) := by rw [← this]; ring
  linarith

/-- **Notice and takedown is rejected where immunity's gain can be shared (every chooser)**: `nt_not_justified`
under the local premise. -/
theorem nt_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lI lN : C.Law} {x n q v H ν φ κ c : ℝ} (hS : Contract.SharesGain C G lN lI)
    (hNS : Contract.Surplus C G k0 lN (x + n * ntW q v H ν φ κ c))
    (hIS : Contract.Surplus C G k0 lI (x + n * immW q v H))
    (hout : ∀ s b, b ∉ G → C.welfare lN s b ≤ C.welfare lI s b) (hn : 0 < n)
    (hlt : q * H * ν < (1 - q) * v * φ * (1 - κ) + c) : ¬ C.Justified lN := by
  refine hS.not_justified_of_per_item hNS hIS hout hn ?_
  have h := nt_sub_imm q v H ν φ κ c
  linarith

/-- **Immunity is rejected where notice and takedown's gain can be shared (every chooser)**:
`immunity_not_justified` under the local premise. -/
theorem immunity_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lI lN : C.Law} {x n q v H ν φ κ c : ℝ} (hS : Contract.SharesGain C G lI lN)
    (hI : Contract.Surplus C G k0 lI (x + n * immW q v H))
    (hNS : Contract.Surplus C G k0 lN (x + n * ntW q v H ν φ κ c))
    (hout : ∀ s b, b ∉ G → C.welfare lI s b ≤ C.welfare lN s b) (hn : 0 < n)
    (hlt : (1 - q) * v * φ * (1 - κ) + c < q * H * ν) : ¬ C.Justified lI :=
  hS.not_justified_of_per_item hI hNS hout hn ((nt_beats_immunity_iff _ _ _ _ _ _ _).2 hlt)

/-- **Must-carry is rejected where the saving can be shared (every chooser)**: `mustcarry_not_justified` under the
local premise. -/
theorem mustcarry_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lMC lF : C.Law} {x u L : ℝ} (hS : Contract.SharesGain C G lMC lF)
    (hMC : Contract.Surplus C G k0 lMC (x - u)) (hFS : Contract.Surplus C G k0 lF (x - L))
    (hout : ∀ s b, b ∉ G → C.welfare lMC s b ≤ C.welfare lF s b) (hlt : L < u) : ¬ C.Justified lMC :=
  hS.not_justified_of_loss hMC hFS hout hlt

/-- **Free moderation is rejected where must-carry's saving can be shared (every chooser)**:
`moderation_not_justified` under the local premise. -/
theorem moderation_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lF lMC : C.Law} {x u L : ℝ} (hS : Contract.SharesGain C G lF lMC)
    (hFS : Contract.Surplus C G k0 lF (x - L)) (hMC : Contract.Surplus C G k0 lMC (x - u))
    (hout : ∀ s b, b ∉ G → C.welfare lF s b ≤ C.welfare lMC s b) (hlt : u < L) : ¬ C.Justified lF :=
  hS.not_justified_of_loss hFS hMC hout hlt

/-- **A lottery is rejected where an auction's gain can be shared (every chooser)**: `lottery_not_justified` under
the local premise. -/
theorem lottery_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lL lA : C.Law} {x mean vmax e : ℝ} (hS : Contract.SharesGain C G lL lA)
    (hLS : Contract.Surplus C G k0 lL (x + mean)) (hAS : Contract.Surplus C G k0 lA (x + (vmax - e)))
    (hout : ∀ s b, b ∉ G → C.welfare lL s b ≤ C.welfare lA s b) (hlt : e < vmax - mean) : ¬ C.Justified lL :=
  hS.not_justified_of_surplus hLS hAS hout (by linarith)

end Lex.Intermediaries

namespace Lex.Insolvency

variable {W : World} {C : Contract W}

/-- **A valuation that wastes is rejected where the saving can be shared (every chooser)**:
`valuation_not_justified` under the local premise. -/
theorem valuation_not_justified_of_sharesGain {G : Finset W.Being} {lV lM : C.Law} (h : Contract.Waste C G lV lM)
    (hS : Contract.SharesGain C G lV lM) : ¬ C.Justified lV :=
  hS.not_justified_of_waste h

end Lex.Insolvency

namespace Lex.Immigration

variable {W : World} {C : Contract W}

/-- **Free entry is rejected where a charge at the external cost's gain can be shared (every chooser)**:
`free_entry_not_justified` under the local premise. -/
theorem free_entry_not_justified_of_sharesGain [Nonempty C.State] {ι : Type*} {G : Finset W.Being}
    {k0 : C.State → ℝ} {lF lC : C.Law} {N : Finset ι} {v e : ι → ℝ} (hS : Contract.SharesGain C G lF lC)
    (hF : Contract.Surplus C G k0 lF (admitSurplus N v e)) (hC : Contract.Surplus C G k0 lC (chargeSurplus N v e))
    (hout : ∀ s b, b ∉ G → C.welfare lF s b ≤ C.welfare lC s b) {i : ι} (hi : i ∈ N) (hv : v i < e i) :
    ¬ C.Justified lF :=
  hS.not_justified_of_surplus hF hC hout (admit_lt_charge_of_admitted subset_rfl hi hv)

end Lex.Immigration

namespace Lex.IPII

variable {W : World} {C : Contract W}

/-- **A term other than the world-optimal one is rejected where the gain can be shared (every chooser)**:
`term_not_justified` under the local premise. -/
theorem term_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {lX lH : C.Law}
    {κ : C.State → ℝ} {a c X : ℝ} (hS : Contract.SharesGain C G lX lH)
    (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lH s b)
    (hlX : ∀ s, Contract.total C G lX s = κ s + worldWelfare a c X)
    (hlH' : ∀ s, Contract.total C G lH s = κ s + worldWelfare a c (a - c)) (hne : X ≠ a - c) :
    ¬ C.Justified lX := by
  have h := world_term_unique a c X
  exact hS.not_justified_of_total hout hlX hlH' (lt_of_le_of_ne h.1 fun he => hne (h.2.1 he))

/-- **A rule that loses a worthwhile pair of inventions is rejected where the gain can be shared (every chooser)**:
`lost_pair_not_justified` under the local premise. -/
theorem lost_pair_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {lL lB : C.Law}
    {κ : C.State → ℝ} {v₁ v₂ c₁ c₂ : ℝ} (hS : Contract.SharesGain C G lL lB)
    (hout : ∀ s b, b ∉ G → C.welfare lL s b ≤ C.welfare lB s b) (hL : ∀ s, Contract.total C G lL s = κ s + 0)
    (hB : ∀ s, Contract.total C G lB s = κ s + (v₁ + v₂ - c₁ - c₂)) (hw : c₁ + c₂ < v₁ + v₂) :
    ¬ C.Justified lL :=
  hS.not_justified_of_total hout hL hB (by linarith)

/-- **Injunctions on standard-essential patents are rejected where FRAND's gain can be shared (every chooser)**:
`frand_not_justified` under the local premise. -/
theorem frand_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {lI lF : C.Law}
    {κ : C.State → ℝ} {V K : ℝ} (hS : Contract.SharesGain C G lI lF)
    (hout : ∀ s b, b ∉ G → C.welfare lI s b ≤ C.welfare lF s b)
    (hI : ∀ s, Contract.total C G lI s = κ s + 0) (hF : ∀ s, Contract.total C G lF s = κ s + (V - K))
    (hK : K < V) : ¬ C.Justified lI :=
  hS.not_justified_of_total hout hI hF (by linarith)

end Lex.IPII

namespace Lex.Health

variable {W : World} {C : Contract W}

/-- **Approval is rejected where liability deters at lower cost and the saving can be shared (every chooser)**:
`approval_rejected_of_deters` under the local premise. -/
theorem approval_rejected_of_deters_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {lL lA : C.Law}
    {κ : C.State → ℝ} {c p₁ h k r e lag : ℝ} (hS : Contract.SharesGain C G lA lL)
    (hout : ∀ s b, b ∉ G → C.welfare lA s b ≤ C.welfare lL s b)
    (hL : ∀ s, Contract.total C G lL s = κ s - (c + p₁ * (h + k)))
    (hAp : ∀ s, Contract.total C G lA s = κ s - costApprove c p₁ h r e lag)
    (hk : p₁ * k < r + e + lag) : ¬ C.Justified lA := by
  refine hS.costlier_not_justified hout hAp hL ?_
  simp only [costApprove, CostBenefit.costReg]
  linarith

end Lex.Health

namespace Lex.Family

variable {W : World} {C : Contract W}

/-- **Unilateral divorce rules that invite holdout are rejected where the spouses can share the gain (every
chooser)**: `DivorceRules.not_justified` under the local premise. -/
theorem DivorceRules.not_justified_of_sharesGain [DecidableEq W.Being] {x y : W.Being} {lM lU : C.Law}
    (h : DivorceRules C x y lM lU) (hxy : x ≠ y) (hS : Contract.SharesGain C {x, y} lM lU) : ¬ C.Justified lM :=
  hS.not_justified_of_pairTotal hxy h.rest (h.holdout.imp fun _ hs => hs.2)

end Lex.Family

namespace Lex.EqualityII

variable {W : World} {C : Contract W}

/-- **Leaving a group stuck is rejected where a temporary measure's gain can be shared (every chooser)**:
`stuck_not_justified` under the local premise. -/
theorem stuck_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lN lM : C.Law} {x0 Sbad Sgood K : ℝ} (hS : Contract.SharesGain C G lN lM)
    (hN : Contract.Surplus C G k0 lN (x0 + Sbad)) (hMs : Contract.Surplus C G k0 lM (x0 + Sgood - K))
    (hout : ∀ s b, b ∉ G → C.welfare lN s b ≤ C.welfare lM s b) (hK : K < Sgood - Sbad) : ¬ C.Justified lN :=
  hS.not_justified_of_surplus hN hMs hout (by linarith)

/-- **A proxy category is rejected where the individual test's gain can be shared (every chooser)**:
`proxyCategory_not_justified` under the local premise. -/
theorem proxyCategory_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lP lK : C.Law} {ι κ : Type*} {I : Finset ι} {θ : ι → ℝ} {x0 : ℝ} (g : ι → κ) (D : κ → Bool)
    (hS : Contract.SharesGain C G lP lK)
    (hP : Contract.Surplus C G k0 lP (x0 + Lex.matchSurplus I θ 0 (fun i => D (g i))))
    (hKs : Contract.Surplus C G k0 lK (x0 + Lex.matchSurplus I θ 0 (fun i => decide (0 ≤ θ i))))
    (hout : ∀ s b, b ∉ G → C.welfare lP s b ≤ C.welfare lK s b) {i₀ : ι} (hi₀ : i₀ ∈ I)
    (herr : (D (g i₀) = true ∧ θ i₀ < 0) ∨ (D (g i₀) = false ∧ 0 < θ i₀)) : ¬ C.Justified lP :=
  groupTarget_not_justified_of_sharesGain g D hS hP hKs hout hi₀ herr

/-- **A proxy by group is rejected where the individual signal's gain can be shared (every chooser)**:
`proxyByGroup_not_justified` under the local premise. -/
theorem proxyByGroup_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lZ lI : C.Law} {ι κ : Type*} {I : Finset ι} {θ : ι → ℝ} {c x0 : ℝ} {d : ι → Bool} (g : ι → κ)
    (D : κ → Bool) (hdg : ∀ i, d i = D (g i)) (hS : Contract.SharesGain C G lZ lI)
    (hZ : Contract.Surplus C G k0 lZ (x0 + Lex.matchSurplus I θ c d))
    (hI : Contract.Surplus C G k0 lI (x0 + Lex.matchSurplus I θ c (fun i => decide (c ≤ θ i))))
    (hout : ∀ s b, b ∉ G → C.welfare lZ s b ≤ C.welfare lI s b) {i₀ : ι} (hi₀ : i₀ ∈ I)
    (herr : (d i₀ = true ∧ θ i₀ < c) ∨ (d i₀ = false ∧ c < θ i₀)) : ¬ C.Justified lZ := by
  have hd : d = fun i => D (g i) := funext hdg
  subst hd
  exact groupTarget_not_justified_of_sharesGain g D hS hZ hI hout hi₀ herr

end Lex.EqualityII

namespace Lex.Employment

variable {W : World} {C : Contract W}

/-- **A ban on unions facing a monopsony is rejected where the gain can be shared (every chooser)**:
`unionBan_not_justified` under the local premise. -/
theorem unionBan_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lB lU : C.Law} {a b p w Lw LM : ℝ} (hS : Contract.SharesGain C G lB lU)
    (hB : Contract.Surplus C G k0 lB ((p - a) * LM - b * LM ^ 2 / 2))
    (hU : Contract.Surplus C G k0 lU ((p - a) * Lw - b * Lw ^ 2 / 2))
    (hout : ∀ s x, x ∉ G → C.welfare lB s x ≤ C.welfare lU s x) (hb : 0 < b) (hwp : w ≤ p)
    (hwM : a + p < 2 * w) (hLw : b * Lw = w - a) (hLM : 2 * b * LM = p - a) : ¬ C.Justified lB :=
  monopsony_not_justified_of_sharesGain hS hB hU hout hb hwp hwM hLw hLM

/-- **A uniform safety standard is rejected where disclosure's gain can be shared (every chooser)**:
`standard_not_justified` under the local premise. -/
theorem standard_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lS lD : C.Law} {X ι : Type*} {E : Finset ι} {cs π : ι → X → ℝ} {H x0 : ℝ} {xbar : X} {xo : ι → X}
    (hS : Contract.SharesGain C G lS lD)
    (hSs : Contract.Surplus C G k0 lS (x0 - ∑ i ∈ E, (cs i xbar + π i xbar * H)))
    (hDs : Contract.Surplus C G k0 lD (x0 - ∑ i ∈ E, (cs i (xo i) + π i (xo i) * H)))
    (hout : ∀ s b, b ∉ G → C.welfare lS s b ≤ C.welfare lD s b)
    (heff : ∑ i ∈ E, (cs i (xo i) + π i (xo i) * H) < ∑ i ∈ E, (cs i xbar + π i xbar * H)) :
    ¬ C.Justified lS :=
  hS.not_justified_of_surplus hSs hDs hout (by linarith)

/-- **Job protection that does not pay is rejected where at-will employment's gain can be shared (every chooser)**:
`protection_not_justified` under the local premise. -/
theorem protection_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lA lP : C.Law} {β g k D x0 : ℝ} (hS : Contract.SharesGain C G lP lA)
    (hA : Contract.Surplus C G k0 lA (x0 + gainAt β g k 0))
    (hP : Contract.Surplus C G k0 lP (x0 + (gainAt β g k ((1 - β) * g) - D)))
    (hout : ∀ s b, b ∉ G → C.welfare lP s b ≤ C.welfare lA s b) (hβ1 : β ≤ 1) (hg : 0 ≤ g) (hD : 0 < D)
    (hno : k ≤ β * g ∨ g < k) : ¬ C.Justified lP :=
  hS.not_justified_of_surplus hP hA hout (by
    have := protection_worse hβ1 hg hD hno
    linarith)

/-- **No repayment of training costs is rejected where the gain can be shared (every chooser)**:
`noRepayment_not_justified` under the local premise. -/
theorem noRepayment_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lN lR : C.Law} {a t x0 : ℝ} (hS : Contract.SharesGain C G lN lR) (hN : Contract.Surplus C G k0 lN x0)
    (hR : Contract.Surplus C G k0 lR (x0 + (a - t))) (hout : ∀ s b, b ∉ G → C.welfare lN s b ≤ C.welfare lR s b)
    (hat : t < a) : ¬ C.Justified lN :=
  hS.not_justified_of_surplus hN hR hout (by linarith)

/-- **At-will employment is rejected where job protection's gain can be shared (every chooser)**:
`atWill_not_justified` under the local premise. -/
theorem atWill_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lA lP : C.Law} {β g k D x0 : ℝ} (hS : Contract.SharesGain C G lA lP)
    (hA : Contract.Surplus C G k0 lA (x0 + gainAt β g k 0))
    (hP : Contract.Surplus C G k0 lP (x0 + (gainAt β g k ((1 - β) * g) - D)))
    (hout : ∀ s b, b ∉ G → C.welfare lA s b ≤ C.welfare lP s b) (hβ1 : β ≤ 1) (hg : 0 ≤ g) (hD : 0 ≤ D)
    (hheld : β * g < k) (hgain : D < g - k) : ¬ C.Justified lA :=
  hS.not_justified_of_surplus hA hP hout (by
    have := (protection_better_iff hβ1 hg hD).2 ⟨hheld, hgain⟩
    linarith)

end Lex.Employment

namespace Lex.Cyberspace

variable {W : World} {C : Contract W}

/-- **A standard beats liability where liability's care is inefficient and the saving can be shared (every
chooser)**: `standard_beats_liability` under the local premise. -/
theorem standard_beats_liability_of_sharesGain {X : Type*} [Nonempty C.State] {c π : X → ℝ} {H : ℝ} {xA xs : X}
    {G : Finset W.Being} {lL lS : C.Law} {κ : C.State → ℝ}
    (h : Contract.SocialCost C G lL lS κ (Torts.socialCost c π H xA) (Torts.socialCost c π H xs))
    (hS : Contract.SharesGain C G lL lS) (hs : Torts.EfficientCare c π H xs)
    (hne : ¬ Torts.EfficientCare c π H xA) : ¬ C.Justified lL := by
  refine h.not_justified_of_sharesGain hS ?_
  obtain ⟨y, hy⟩ := not_forall.1 hne
  exact lt_of_le_of_lt (hs y) (not_le.1 hy)

/-- **A digital services tax is rejected where the saving can be shared (every chooser)**: `dst_not_justified` under
the local premise. -/
theorem dst_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {lD lP : C.Law}
    {κ : C.State → ℝ} {σ : ℝ} (h : Contract.SocialCost C G lD lP κ σ 0) (hS : Contract.SharesGain C G lD lP)
    (hσ : 0 < σ) : ¬ C.Justified lD :=
  h.not_justified_of_sharesGain hS hσ

end Lex.Cyberspace

namespace Lex.CorporationsIII

variable {W : World} {C : Contract W} {G : Finset W.Being} {lX lE : C.Law} {ι : Type*} {I : Finset ι}
  {base : C.State → ℝ} {v : C.State → ι → ℝ} {go ok : C.State → ι → Prop}

/-- **A cap on pay is rejected where the sorting test's gain can be shared (every chooser)**:
`payCap_not_justified` under the local premise. -/
theorem payCap_not_justified_of_sharesGain (hSo : Contract.Sorting v ok) (hX : Contract.Alloc C G lX I base v go)
    (hE : Contract.Alloc C G lE I base v ok) (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (herr : ∃ s, ∃ i ∈ I, ok s i ∧ ¬ go s i ∧ 0 < v s i) (hS : Contract.SharesGain C G lX lE) :
    ¬ C.Justified lX := by
  obtain ⟨s, i, hi, h⟩ := herr
  exact hSo.not_justified_of_sharesGain hX hE hout ⟨s, i, hi, Or.inr h⟩ hS

/-- **A ban on freeze-outs is rejected where the sorting test's gain can be shared (every chooser)**:
`freezeoutBan_not_justified` under the local premise. -/
theorem freezeoutBan_not_justified_of_sharesGain (hSo : Contract.Sorting v ok)
    (hX : Contract.Alloc C G lX I base v fun _ _ => False) (hE : Contract.Alloc C G lE I base v ok)
    (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b) (herr : ∃ s, ∃ i ∈ I, ok s i ∧ 0 < v s i)
    (hS : Contract.SharesGain C G lX lE) : ¬ C.Justified lX :=
  hSo.none_not_justified_of_sharesGain hX hE hout herr hS

/-- **A rule that always leaves the decision to the board is rejected where the sorting test's gain can be shared
(every chooser)**: `boardAlways_not_justified` under the local premise. -/
theorem boardAlways_not_justified_of_sharesGain (hSo : Contract.Sorting v ok)
    (hX : Contract.Alloc C G lX I base v go) (hE : Contract.Alloc C G lE I base v ok)
    (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (herr : ∃ s, ∃ i ∈ I, ok s i ∧ ¬ go s i ∧ 0 < v s i) (hS : Contract.SharesGain C G lX lE) :
    ¬ C.Justified lX := by
  obtain ⟨s, i, hi, h⟩ := herr
  exact hSo.not_justified_of_sharesGain hX hE hout ⟨s, i, hi, Or.inr h⟩ hS

/-- **A rule that lets any holder decide is rejected where the sorting test's gain can be shared (every chooser)**:
`anyHolder_not_justified` under the local premise. -/
theorem anyHolder_not_justified_of_sharesGain (hSo : Contract.Sorting v ok)
    (hX : Contract.Alloc C G lX I base v go) (hE : Contract.Alloc C G lE I base v ok)
    (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (herr : ∃ s, ∃ i ∈ I, go s i ∧ ¬ ok s i ∧ v s i < 0) (hS : Contract.SharesGain C G lX lE) :
    ¬ C.Justified lX := by
  obtain ⟨s, i, hi, h⟩ := herr
  exact hSo.not_justified_of_sharesGain hX hE hout ⟨s, i, hi, Or.inl h⟩ hS

end Lex.CorporationsIII

namespace Lex.CorporationsII

variable {W : World} {C : Contract W} {G : Finset W.Being} {lX lE : C.Law} {ι : Type*} {I : Finset ι}
  {base : C.State → ℝ} {v : C.State → ι → ℝ}

/-- **A non-profit mandate is rejected where the sorting test's gain can be shared (every chooser)**:
`nonprofitMandate_not_justified` under the local premise. -/
theorem nonprofitMandate_not_justified_of_sharesGain {unver : C.State → ι → Prop} (hSo : Contract.Sorting v unver)
    (hX : Contract.Alloc C G lX I base v fun _ _ => True) (hE : Contract.Alloc C G lE I base v unver)
    (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (herr : ∃ s, ∃ i ∈ I, ¬ unver s i ∧ v s i < 0) (hS : Contract.SharesGain C G lX lE) : ¬ C.Justified lX :=
  hSo.all_not_justified_of_sharesGain hX hE hout herr hS

/-- **A non-profit ban is rejected where the sorting test's gain can be shared (every chooser)**:
`nonprofitBan_not_justified` under the local premise. -/
theorem nonprofitBan_not_justified_of_sharesGain {unver : C.State → ι → Prop} (hSo : Contract.Sorting v unver)
    (hX : Contract.Alloc C G lX I base v fun _ _ => False) (hE : Contract.Alloc C G lE I base v unver)
    (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (herr : ∃ s, ∃ i ∈ I, unver s i ∧ 0 < v s i) (hS : Contract.SharesGain C G lX lE) : ¬ C.Justified lX :=
  hSo.none_not_justified_of_sharesGain hX hE hout herr hS

/-- **Investor-only ownership is rejected where the sorting test's gain can be shared (every chooser)**:
`investorOnly_not_justified` under the local premise. -/
theorem investorOnly_not_justified_of_sharesGain {cheaper : C.State → ι → Prop} (hSo : Contract.Sorting v cheaper)
    (hX : Contract.Alloc C G lX I base v fun _ _ => False) (hE : Contract.Alloc C G lE I base v cheaper)
    (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (herr : ∃ s, ∃ i ∈ I, cheaper s i ∧ 0 < v s i) (hS : Contract.SharesGain C G lX lE) : ¬ C.Justified lX :=
  hSo.none_not_justified_of_sharesGain hX hE hout herr hS

/-- **A codetermination mandate is rejected where the sorting test's gain can be shared (every chooser)**:
`codeterminationMandate_not_justified` under the local premise. -/
theorem codeterminationMandate_not_justified_of_sharesGain {passes : C.State → ι → Prop}
    (hSo : Contract.Sorting v passes) (hX : Contract.Alloc C G lX I base v fun _ _ => True)
    (hE : Contract.Alloc C G lE I base v passes) (hout : ∀ s b, b ∉ G → C.welfare lX s b ≤ C.welfare lE s b)
    (herr : ∃ s, ∃ i ∈ I, ¬ passes s i ∧ v s i < 0) (hS : Contract.SharesGain C G lX lE) : ¬ C.Justified lX :=
  hSo.all_not_justified_of_sharesGain hX hE hout herr hS

/-- **A capital rule stricter than solvency is rejected where the sorting test's gain can be shared (every
chooser)**: `capitalRule_not_justified` under the local premise. -/
theorem capitalRule_not_justified_of_sharesGain {lK lS : C.Law} {d : C.State → ι → ℝ} {slack : C.State → ℝ}
    {K : ℝ} (hSo : Contract.Sorting v fun s i => d s i ≤ slack s)
    (hX : Contract.Alloc C G lK I base v fun s i => d s i ≤ slack s - K)
    (hE : Contract.Alloc C G lS I base v fun s i => d s i ≤ slack s)
    (hout : ∀ s b, b ∉ G → C.welfare lK s b ≤ C.welfare lS s b)
    (herr : ∃ s, ∃ i ∈ I, slack s - K < d s i ∧ d s i ≤ slack s ∧ 0 < v s i)
    (hS : Contract.SharesGain C G lK lS) : ¬ C.Justified lK := by
  obtain ⟨s, i, hi, h1, h2, h3⟩ := herr
  exact hSo.not_justified_of_sharesGain hX hE hout ⟨s, i, hi, Or.inr ⟨h2, not_le.2 h1, h3⟩⟩ hS

end Lex.CorporationsII

namespace Lex.CommercialFinance

variable {W : World} {C : Contract W}

/-- **An up-tier exchange that destroys value is rejected where the saving can be shared (every chooser)**:
`uptier_not_justified` under the local premise. -/
theorem uptier_not_justified_of_sharesGain {G : Finset W.Being} {lD lA : C.Law} {κ : C.State → ℝ}
    (h : Contract.Costlier C G lD lA κ) (hS : Contract.SharesGain C G lD lA) : ¬ C.Justified lD :=
  h.not_justified_of_sharesGain hS

end Lex.CommercialFinance

namespace Lex.Associations

variable {W : World} {C : Contract W}

/-- **A veto by stake is rejected where the gain can be shared (every chooser)**: `vetoByStake_not_justified` under
the local premise. -/
theorem vetoByStake_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lV lC : C.Law} {E k x0 : ℝ} (hS : Contract.SharesGain C G lV lC)
    (hV : Contract.Surplus C G k0 lV x0) (hC : Contract.Surplus C G k0 lC (x0 + (E - k)))
    (hout : ∀ s b, b ∉ G → C.welfare lV s b ≤ C.welfare lC s b) (hk : k < E) : ¬ C.Justified lV :=
  hS.not_justified_of_surplus hV hC hout (by linarith)

/-- **Non-uniform terms are rejected where uniform terms' gain can be shared (every chooser)**:
`nonuniform_not_justified` under the local premise. -/
theorem nonuniform_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lQ lC : C.Law} {Δ x0 : ℝ} (hS : Contract.SharesGain C G lQ lC)
    (hQ : Contract.Surplus C G k0 lQ (x0 + Δ)) (hC : Contract.Surplus C G k0 lC x0)
    (hout : ∀ s b, b ∉ G → C.welfare lQ s b ≤ C.welfare lC s b) (hΔ : Δ < 0) : ¬ C.Justified lQ :=
  hS.not_justified_of_surplus hQ hC hout (by linarith)

/-- **Expulsion without review is rejected where review's gain can be shared (every chooser)**:
`noReview_not_justified` under the local premise. -/
theorem noReview_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lD lR : C.Law} {q r L e h x0 : ℝ} (hS : Contract.SharesGain C G lD lR)
    (hD : Contract.Surplus C G k0 lD (x0 - Courts.noReview q L e))
    (hR : Contract.Surplus C G k0 lR (x0 - Courts.withReview q r L e h))
    (hout : ∀ s b, b ∉ G → C.welfare lD s b ≤ C.welfare lR s b) (hlt : h < q * r * min L e) :
    ¬ C.Justified lD :=
  hS.not_justified_of_surplus hD hR hout (by linarith [(Courts.review_worth_iff q r L e h).2 hlt])

end Lex.Associations

namespace Lex.Antitrust

variable {W : World} {C : Contract W}

/-- **A subsidy race is rejected where discipline's gain can be shared (every chooser)**:
`subsidy_race_not_justified` under the local premise. -/
theorem subsidy_race_not_justified_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lRace lDisc : C.Law} {x B lam : ℝ} (hS : Contract.SharesGain C G lRace lDisc)
    (hR : Contract.Surplus C G k0 lRace (x + B / (1 + lam))) (hDs : Contract.Surplus C G k0 lDisc (x + B))
    (hout : ∀ s b, b ∉ G → C.welfare lRace s b ≤ C.welfare lDisc s b) (hlam : 0 < lam) (hB : 0 < B) :
    ¬ C.Justified lRace :=
  hS.not_justified_of_surplus hR hDs hout (by
    have : B / (1 + lam) < B := div_lt_self hB (by linarith)
    linarith)

/-- **A fine on cartels is required where its gain can be shared (every chooser)**: `cartel_fine_required` under the
local premise. -/
theorem cartel_fine_required_of_sharesGain [Nonempty C.State] {G : Finset W.Being} {k0 : C.State → ℝ}
    {lVoid lFine : C.Law} {a b c QM QE E : ℝ} (hS : Contract.SharesGain C G lVoid lFine)
    (hV : Contract.Surplus C G k0 lVoid ((a - c) * QM - b * QM ^ 2 / 2))
    (hF : Contract.Surplus C G k0 lFine ((a - c) * QE - b * QE ^ 2 / 2 - E))
    (hout : ∀ s x, x ∉ G → C.welfare lVoid s x ≤ C.welfare lFine s x) (hb : 0 < b) (hac : c < a)
    (hQM : 2 * b * QM = a - c) (hQE : b * QE = a - c) (hE : E < (a - c) ^ 2 / (8 * b)) :
    ¬ C.Justified lVoid := by
  obtain ⟨-, -, -, h4, h5, -⟩ := MarketFailures.linear_monopoly hb hac hQM hQE
  exact hS.not_justified_of_surplus hV hF hout (by linarith)

end Lex.Antitrust
