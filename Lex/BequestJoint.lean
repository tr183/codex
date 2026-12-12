/-
Lex.BequestJoint: one altruistic bequest economy for the whole range of Article X8(2)–(3). Imports only core-v8
modules and Lex.BenchmarkGapsII: `Lex.BenchmarkGapsII` (with `Lex.Tax` and `Lex.Worlds`) and `Lex.Lineages`.

**The economy.** Families `i : ι`, each a giver and its heir. Giver `i` has the responsive capacity `k i ≥ 0` (it bears
the cost `b²/(2 k i)` of leaving the bequest `b`) and leaves besides the non-responsive part `A i ≥ 0`. Every giver
values its heir's welfare at the weight `β > 0` (altruism, the adopted model of the giver's motive). The responsive
part is taxed at `τ` (negative: a subsidy), the non-responsive part at `σ` (`σ = 1` under X8(1); `σ = τ` where one
rate applies to the whole estate). The revenue, positive or negative, is paid out (or raised) in equal shares among the
heirs (`grant`): the subsidy is financed within the heirs' generation, as Article X8(2) says. The heir's welfare is
what it keeps of both parts plus the grant (`heirW`); the giver's is `β` times its heir's welfare less its cost
(`giverW`). Every giver's best bequest is `bq β k τ = β (1 − τ) k`, whatever the grant (`giver_choice`); with one rate
on the whole estate the heir's welfare is Lex.Tax's `heirE` with the bequest `β k` (`heirW_single`).

**Given transfers (the lower end is the point).** The heirs' welfares add up to the estates (`budget`), so the
economy's total welfare is the families' `BenchmarkGapsII.famTot` behind the veil plus a constant, whatever the
estates and the rate on the non-responsive part (`total_eq`): the total is highest at `−1/β` and strictly lower at
every other rate (`total_lt`). Given transfers, every rate on the responsive part other than `−1/β` is rejected,
for every chooser, with unequal estates, a non-responsive part and the revenue paid out (`rate_not_justified`), and so
is every single rate on whole estates other than `−1/β` (the same theorem with `σ = τ`).

**Without transfers (the upper end).** For the separate rate, with `kmin ≥ 0` a lower bound of the responsive
capacities, every rate in `(tauU kmin k̄, 1]` is beaten, for every heir and every giver strictly, by `tauU kmin k̄ =
(k̄ − kmin)/(2 k̄ − kmin)` (`above_tauU`; every chooser, by Pareto: `above_tauU_not_justified`). `tauU` is at most `1/2`,
equal to `1/2` exactly when `kmin = 0` (`tauU_le_half`, `tauU_zero`): so rates above `1/2` are never justified
(`responsive_rate_le_half`), and Lex.Tax's bound carries over to the altruistic economy. The bound is exact: if some
family has the capacity `kmin` and some family at least the mean, no rate at or below `tauU` is Pareto-dominated by
another rate (`undominated`, `not_paretoBetter`). Where no family has a responsive part of zero, the Pareto upper end
lies strictly below `1/2` (`tauU_lt_half`): `1/2` stays a valid bound but is no longer the end. For one rate on whole
estates the bound is Lex.Tax's `tauMax` with the untaxed responsive bequest `β k̄` in place of `k̄`
(`single_laffer`, `single_above_tauMax_not_justified`), which is how Article X8(2) defines `k̄`.

**Without transfers (the lower end).** Pareto gives none: every rate at or below `tauU`, `−1/β` and all rates below it
included, is undominated (`undominated`). `−1/β` is the utilitarian's rate (`total_lt`). Where the families are alike
and the giver is no better off than its heir at `−1/β`, every chooser weakly prefers `−1/β` to every lower rate, the
utilitarian strictly (`poorer_givers`). Where heirs are poorer than their givers, a cautious chooser justifies a
rate below `−1/β`: in a model built from the economy (`β = k = 1`, the rates `−1` and `−2`), both rates are justified
(`SplitModel.split`; G3 holds). So the joint range is: given transfers, `{−1/β}`; without transfers, the rates up to
`tauU ≤ 1/2` are those Pareto leaves, the choosers choose among them, and `−1/β` is the lower end for the utilitarian
and, where givers are no better off than heirs, for every chooser, but not for every chooser in general.

**The annual rate (Article X8(6)(c)).** The annualization of `Lineages.annualRate_equiv` holds for every rate below
one (`annualRate_equiv_lt_one`); for a negative rate the annual rate is a subsidy no larger in size than the rate
(`annualRate_neg`). The arithmetic is no obstacle to an annual subsidy; whether to pay it is a choice the mathematics
does not make. In the economy a rate moves the total only through the response of a giver (`famTot_no_response`): a
base with no responsive part gains nothing from a subsidy.

Premises: AL (altruism of weight `β > 0`, counted behind the veil with the heir in its own right), HF (the subsidy
financed within the heirs' generation, the revenue paid out equally), the cost `b²/(2k)`; the core's transfers premise
for `rate_not_justified`; for `above_tauU_not_justified` the law family changes nothing outside the families.
-/

import Lex.BenchmarkGapsII
import Lex.Lineages

open Finset

namespace Lex.BequestJoint

open BenchmarkGapsII (bq famTot tauStar)

/-! ## The economy -/

section Economy

/-- **The grant**: each heir's equal share of the revenue, `σ Ā + τ b̄`, with `b̄ = β (1 − τ) k̄` the mean responsive
bequest. Negative when the subsidy costs more than the tax on the non-responsive part raises. -/
noncomputable def grant (Ab kb β σ τ : ℝ) : ℝ := σ * Ab + τ * bq β kb τ

/-- **The heir's welfare**: what it keeps of the non-responsive part `A` and of its giver's bequest, and the grant. -/
noncomputable def heirW (A k Ab kb β σ τ : ℝ) : ℝ := (1 - σ) * A + (1 - τ) * bq β k τ + grant Ab kb β σ τ

/-- **The giver's welfare**: its altruism `β` toward its heir's welfare, less the cost of the bequest. -/
noncomputable def giverW (A k Ab kb β σ τ : ℝ) : ℝ := β * heirW A k Ab kb β σ τ - bq β k τ ^ 2 / (2 * k)

/-- **The giver's choice** (clean, I1): a giver that values its heir's welfare at `β` and takes the grant as given
leaves `bq β k τ`: no other bequest `b` gives it more. -/
theorem giver_choice {A k Ab kb β σ τ : ℝ} (hk : 0 < k) (b : ℝ) :
    β * ((1 - σ) * A + (1 - τ) * b + grant Ab kb β σ τ) - b ^ 2 / (2 * k) ≤ giverW A k Ab kb β σ τ := by
  have h := BenchmarkGapsII.altruist_best (β := β) (τ := τ) hk b
  unfold giverW heirW
  linarith

/-- The cost of the best bequest is `β² (1 − τ)² k / 2` (also when `k = 0`). -/
theorem cost_eq {β k τ : ℝ} (hk : 0 ≤ k) : bq β k τ ^ 2 / (2 * k) = β ^ 2 * (1 - τ) ^ 2 * k / 2 := by
  rcases hk.eq_or_lt with rfl | hk
  · simp [bq]
  · unfold bq; field_simp

/-- The heir's welfare in closed form. -/
theorem heirW_eq (A k Ab kb β σ τ : ℝ) :
    heirW A k Ab kb β σ τ = (1 - σ) * A + σ * Ab + β * ((1 - τ) ^ 2 * k + τ * (1 - τ) * kb) := by
  unfold heirW grant bq; ring

/-- The giver's welfare in closed form. -/
theorem giverW_eq {A k Ab kb β σ τ : ℝ} (hk : 0 ≤ k) :
    giverW A k Ab kb β σ τ =
      β * ((1 - σ) * A + σ * Ab) + β ^ 2 * ((1 - τ) ^ 2 * k / 2 + τ * (1 - τ) * kb) := by
  unfold giverW; rw [cost_eq hk, heirW_eq]; ring

/-- **One rate on the whole estate is Lex.Tax's heir** (clean): with `σ = τ` the heir's welfare is `Tax.heirE` with
the untaxed responsive bequests `β k` and `β k̄`. -/
theorem heirW_single (A k Ab kb β τ : ℝ) : heirW A k Ab kb β τ τ = Tax.heirE A (β * k) Ab (β * kb) τ := by
  unfold heirW grant bq Tax.heirE; ring

variable {ι : Type*} [Fintype ι]

/-- **The budget** (clean, HF): with the grant computed from the means, the heirs' welfares add up to the estates,
whatever the rates. -/
theorem budget [Nonempty ι] (A k : ι → ℝ) (β σ τ : ℝ) :
    ∑ i, heirW (A i) (k i) (MarketFailures.avg A) (MarketFailures.avg k) β σ τ = ∑ i, (A i + bq β (k i) τ) := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hp : ∀ i, heirW (A i) (k i) (MarketFailures.avg A) (MarketFailures.avg k) β σ τ =
      (1 - σ) * A i + (β * (1 - τ) ^ 2) * k i +
        (σ * MarketFailures.avg A + τ * (β * (1 - τ) * MarketFailures.avg k)) := fun i => by
    unfold heirW grant bq; ring
  have hq : ∀ i, A i + bq β (k i) τ = A i + (β * (1 - τ)) * k i := fun i => by unfold bq; ring
  simp_rw [hp, hq]
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  unfold MarketFailures.avg
  field_simp
  ring

/-- **The total is the families' welfare behind the veil** (clean): the heirs and givers together have the families'
`famTot` (the heir counted in its own right, the giver's altruism counted) plus `(1 + β)` times the non-responsive
parts. The rate on the non-responsive part does not enter. -/
theorem total_eq [Nonempty ι] (A k : ι → ℝ) (β σ τ : ℝ) :
    ∑ i, (heirW (A i) (k i) (MarketFailures.avg A) (MarketFailures.avg k) β σ τ +
      giverW (A i) (k i) (MarketFailures.avg A) (MarketFailures.avg k) β σ τ) =
      ∑ i, famTot 1 1 β (k i) τ + (1 + β) * ∑ i, A i := by
  have hp : ∀ i, heirW (A i) (k i) (MarketFailures.avg A) (MarketFailures.avg k) β σ τ +
      giverW (A i) (k i) (MarketFailures.avg A) (MarketFailures.avg k) β σ τ =
      (1 + β) * heirW (A i) (k i) (MarketFailures.avg A) (MarketFailures.avg k) β σ τ -
        bq β (k i) τ ^ 2 / (2 * k i) := fun i => by unfold giverW; ring
  simp_rw [hp]
  rw [sum_sub_distrib, ← mul_sum, budget]
  simp only [famTot]
  rw [sum_add_distrib, sum_sub_distrib, mul_add, ← mul_sum]
  ring

/-- With no responsive part (`k = 0`) the rate changes nothing in the family's welfare (clean): a rate moves the total
only through a giver's response. -/
theorem famTot_no_response (η ω β τ : ℝ) : famTot η ω β 0 τ = 0 := by simp [famTot, bq]

/-- The family's welfare is at most its value at the best rate, also with no responsive part (clean). -/
theorem fam_le {η ω β k τ : ℝ} (hk : 0 ≤ k) (hβ : β ≠ 0) : famTot η ω β k τ ≤ famTot η ω β k (tauStar η ω β) := by
  rcases hk.eq_or_lt with rfl | hk
  · simp [famTot_no_response]
  · by_cases h : τ = tauStar η ω β
    · rw [h]
    · exact (BenchmarkGapsII.fam_lt hk hβ h).le

/-- **The utilitarian's rate is `−1/β`** (clean; every economy with some responsive part): every other rate on the
responsive part, whatever the rates on the non-responsive part, gives the heirs and givers together strictly less. -/
theorem total_lt [Nonempty ι] {A k : ι → ℝ} (hk : ∀ i, 0 ≤ k i) (hk1 : ∃ i, 0 < k i) {β : ℝ} (hβ : 0 < β)
    (σ σ' : ℝ) {τ : ℝ} (hτ : τ ≠ -1 / β) :
    ∑ i, (heirW (A i) (k i) (MarketFailures.avg A) (MarketFailures.avg k) β σ τ +
      giverW (A i) (k i) (MarketFailures.avg A) (MarketFailures.avg k) β σ τ) <
    ∑ i, (heirW (A i) (k i) (MarketFailures.avg A) (MarketFailures.avg k) β σ' (-1 / β) +
      giverW (A i) (k i) (MarketFailures.avg A) (MarketFailures.avg k) β σ' (-1 / β)) := by
  rw [total_eq, total_eq]
  have hs : tauStar 1 1 β = -1 / β := (BenchmarkGapsII.tauStar_veil hβ).1
  have : ∑ i, famTot 1 1 β (k i) τ < ∑ i, famTot 1 1 β (k i) (-1 / β) := by
    obtain ⟨i0, hi0⟩ := hk1
    refine Finset.sum_lt_sum (fun i _ => hs ▸ fam_le (hk i) hβ.ne') ⟨i0, mem_univ _, ?_⟩
    rw [← hs]
    exact BenchmarkGapsII.fam_lt hi0 hβ.ne' (hs ▸ hτ)
  linarith

end Economy

/-! ## Given transfers: the rate is `−1/β` -/

section Transfers

variable {W : World} {C : Contract W} {ι : Type*} [Fintype ι]

/-- **(X8(2), (3)) Given transfers, every rate on the responsive part but `−1/β` is rejected (every chooser)**, in the
altruistic economy with unequal estates, a non-responsive part and the revenue paid out. The laws `inhL τ` tax the
responsive part at `τ` and the non-responsive part at `σ τ` (any rule: `σ τ = 1` for separate rates, `σ τ = τ` for one
rate on the whole estate); the group `G` of givers and heirs has, beside `κ s`, the families' welfare; the law at
`−1/β` is feasible and the laws differ for no one outside `G`. Some family has a responsive part. -/
theorem rate_not_justified [Nonempty C.State] [Nonempty ι] {A k : ι → ℝ} (hk : ∀ i, 0 ≤ k i)
    (hk1 : ∃ i, 0 < k i) {β : ℝ} (hβ : 0 < β) {σ : ℝ → ℝ} {G : Finset W.Being} {inhL : ℝ → C.Law}
    {κ : C.State → ℝ} (hT : Contract.Transfers C G) (hf : inhL (-1 / β) ∈ C.feasible)
    (hout : ∀ τ τ' s b, b ∉ G → C.welfare (inhL τ) s b = C.welfare (inhL τ') s b)
    (htot : ∀ τ s, Contract.total C G (inhL τ) s = κ s +
      ∑ i, (heirW (A i) (k i) (MarketFailures.avg A) (MarketFailures.avg k) β (σ τ) τ +
        giverW (A i) (k i) (MarketFailures.avg A) (MarketFailures.avg k) β (σ τ) τ))
    {τ : ℝ} (hτ : τ ≠ -1 / β) : ¬ C.Justified (inhL τ) :=
  Contract.Transfers.not_justified_of_total hT hf (fun s b hb => (hout _ _ s b hb).le) (htot τ) (htot _)
    (total_lt hk hk1 hβ (σ τ) (σ (-1 / β)) hτ)

end Transfers

/-! ## Without transfers: the upper end -/

section Upper

/-- **The Pareto upper end of the separate rate**: `(k̄ − kmin)/(2 k̄ − kmin)`, with `kmin` the smallest responsive
capacity in the base. -/
noncomputable def tauU (kmin kb : ℝ) : ℝ := (kb - kmin) / (2 * kb - kmin)

theorem one_sub_tauU {kmin kb : ℝ} (hD : 0 < 2 * kb - kmin) : (1 - tauU kmin kb) * (2 * kb - kmin) = kb := by
  unfold tauU
  rw [sub_mul, div_mul_cancel₀ _ hD.ne']
  ring

/-- With a family that leaves no responsive part (`kmin = 0`) the Pareto upper end is `1/2`. -/
theorem tauU_zero {kb : ℝ} (hk : 0 < kb) : tauU 0 kb = 1 / 2 := by
  unfold tauU; field_simp; ring

/-- The Pareto upper end is never above `1/2`, and it is `0` where every family has the mean capacity. -/
theorem tauU_le_half {kmin kb : ℝ} (h0 : 0 ≤ kmin) (hD : 0 < 2 * kb - kmin) : tauU kmin kb ≤ 1 / 2 ∧ tauU kb kb = 0 := by
  unfold tauU
  refine ⟨?_, by simp⟩
  rw [div_le_iff₀ hD]; linarith

/-- Where every family has a responsive part, the Pareto upper end lies strictly below `1/2`. -/
theorem tauU_lt_half {kmin kb : ℝ} (h0 : 0 < kmin) (hD : 0 < 2 * kb - kmin) : tauU kmin kb < 1 / 2 := by
  unfold tauU
  rw [div_lt_iff₀ hD]; linarith

/-- The heir's welfare between two rates (clean). -/
theorem heirW_sub (A k Ab kb β σ τ τ' : ℝ) :
    heirW A k Ab kb β σ τ' - heirW A k Ab kb β σ τ =
      β * ((1 - τ') - (1 - τ)) * (kb + ((1 - τ') + (1 - τ)) * (k - kb)) := by
  rw [heirW_eq, heirW_eq]; ring

/-- The giver's welfare between two rates (clean). -/
theorem giverW_sub {A k Ab kb β σ : ℝ} (hk : 0 ≤ k) (τ τ' : ℝ) :
    giverW A k Ab kb β σ τ' - giverW A k Ab kb β σ τ =
      β ^ 2 * ((1 - τ') - (1 - τ)) * (kb + ((1 - τ') + (1 - τ)) * (k / 2 - kb)) := by
  rw [giverW_eq hk, giverW_eq hk]; ring

/-- **(X8(3)) Above the Pareto end every heir and every giver is strictly worse off** (clean, no transfers). With
`kmin ≥ 0` a lower bound of the family's capacity `k`, `kmin < 2 k̄`, and a rate `τ` in `(tauU kmin k̄, 1]` on the
responsive part, the heir and the giver are both strictly better off at `tauU kmin k̄`, whatever the non-responsive part
and its rate. -/
theorem above_tauU {A k Ab kb β σ kmin τ : ℝ} (hβ : 0 < β) (h0 : 0 ≤ kmin) (hkm : kmin ≤ k)
    (hD : 0 < 2 * kb - kmin) (h1 : tauU kmin kb < τ) (h2 : τ ≤ 1) :
    heirW A k Ab kb β σ τ < heirW A k Ab kb β σ (tauU kmin kb) ∧
      giverW A k Ab kb β σ τ < giverW A k Ab kb β σ (tauU kmin kb) := by
  have hu := one_sub_tauU hD
  set u := tauU kmin kb
  have hk : 0 ≤ k := h0.trans hkm
  have hgap : 0 < (1 - u) - (1 - τ) := by linarith
  have hs : 0 ≤ (1 - u) + (1 - τ) := by linarith
  -- the bracket: `(xu − x)·D/2 + (xu + x)(k − kmin) + (xu + x)·kmin/2`, positive
  have hbr : 0 < kb + ((1 - u) + (1 - τ)) * (k / 2 - kb) := by
    have e : kb + ((1 - u) + (1 - τ)) * (k / 2 - kb) =
        ((1 - u) - (1 - τ)) * (2 * kb - kmin) / 2 + ((1 - u) + (1 - τ)) * (k - kmin) / 2 := by
      linear_combination (-1 : ℝ) * hu
    rw [e]
    have := mul_pos hgap hD
    have := mul_nonneg hs (sub_nonneg.2 hkm)
    linarith
  have hbr' : 0 < kb + ((1 - u) + (1 - τ)) * (k - kb) := by
    have := mul_nonneg hs hk
    nlinarith
  constructor
  · have e := heirW_sub A k Ab kb β σ τ u
    have : 0 < β * ((1 - u) - (1 - τ)) * (kb + ((1 - u) + (1 - τ)) * (k - kb)) :=
      mul_pos (mul_pos hβ hgap) hbr'
    linarith
  · have e := giverW_sub (A := A) (Ab := Ab) (kb := kb) (β := β) (σ := σ) hk τ u
    have : 0 < β ^ 2 * ((1 - u) - (1 - τ)) * (kb + ((1 - u) + (1 - τ)) * (k / 2 - kb)) :=
      mul_pos (mul_pos (by positivity) hgap) hbr
    linarith

/-- **The Pareto upper end is exact** (clean, no transfers). Let the giver of one family have the capacity `k0`
(`0 ≤ k0 < 2 k̄`) and the heir of another a capacity `k1 ≥ k̄`. At every rate `τ ≤ tauU k0 k̄` (with `τ ≤ 1`), every
other rate `τ' ≤ 1` leaves that giver or that heir strictly worse off: lower rates the giver, higher rates the heir.
So Pareto rejects no rate at or below `tauU`, `−1/β` and every lower rate included: in the altruistic economy Pareto
gives no lower end. -/
theorem undominated {A0 A1 k0 k1 Ab kb β σ τ τ' : ℝ} (hβ : 0 < β) (hk0 : 0 ≤ k0) (hD : 0 < 2 * kb - k0)
    (hkb : 0 < kb) (hk1 : kb ≤ k1) (hτu : τ ≤ tauU k0 kb) (hτ' : τ' ≤ 1) (hne : τ' ≠ τ) :
    giverW A0 k0 Ab kb β σ τ' < giverW A0 k0 Ab kb β σ τ ∨
      heirW A1 k1 Ab kb β σ τ' < heirW A1 k1 Ab kb β σ τ := by
  have hu := one_sub_tauU hD
  set u := tauU k0 kb
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · left
    have e := giverW_sub (A := A0) (Ab := Ab) (kb := kb) (β := β) (σ := σ) hk0 τ τ'
    -- `1 − τ' > 1 − τ ≥ 1 − u`, so the bracket is negative
    have hbr : kb + ((1 - τ') + (1 - τ)) * (k0 / 2 - kb) < 0 := by
      have e2 : kb + ((1 - τ') + (1 - τ)) * (k0 / 2 - kb) =
          -(((1 - τ') - (1 - u)) + ((1 - τ) - (1 - u))) * (2 * kb - k0) / 2 := by
        linear_combination (-1 : ℝ) * hu
      rw [e2]
      have : 0 < (((1 - τ') - (1 - u)) + ((1 - τ) - (1 - u))) * (2 * kb - k0) :=
        mul_pos (by linarith) hD
      linarith
    have : 0 < β ^ 2 * ((1 - τ') - (1 - τ)) * -(kb + ((1 - τ') + (1 - τ)) * (k0 / 2 - kb)) :=
      mul_pos (mul_pos (by positivity) (by linarith)) (by linarith)
    nlinarith
  · right
    have e := heirW_sub A1 k1 Ab kb β σ τ τ'
    have hbr : 0 < kb + ((1 - τ') + (1 - τ)) * (k1 - kb) := by
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ (1 - τ') + (1 - τ)) (sub_nonneg.2 hk1)
      linarith
    have : 0 < β * ((1 - τ) - (1 - τ')) * (kb + ((1 - τ') + (1 - τ)) * (k1 - kb)) :=
      mul_pos (mul_pos hβ (by linarith)) hbr
    nlinarith

/-- **One rate on whole estates: the bound is `tauMax` over the untaxed bequests** (clean, no transfers). With one
rate `τ` on the whole estate, above `tauMax Ā (β k̄)` (and up to `1`) every heir and every giver is strictly better
off at `tauMax`: Lex.Tax's bound with the mean untaxed responsive bequest `β k̄` as `k̄`. -/
theorem single_laffer {A k Ab kb β τ : ℝ} (hβ : 0 < β) (hkb : 0 < kb) (hA : 0 ≤ A) (hk : 0 ≤ k)
    (h1 : Tax.tauMax Ab (β * kb) < τ) (h2 : τ ≤ 1) :
    heirW A k Ab kb β τ τ < heirW A k Ab kb β (Tax.tauMax Ab (β * kb)) (Tax.tauMax Ab (β * kb)) ∧
      giverW A k Ab kb β τ τ < giverW A k Ab kb β (Tax.tauMax Ab (β * kb)) (Tax.tauMax Ab (β * kb)) := by
  have hbk : 0 < β * kb := mul_pos hβ hkb
  set m := Tax.tauMax Ab (β * kb) with hm
  have hbk' : β * kb ≠ 0 := hbk.ne'
  have hm2 : 2 * (β * kb) * m = Ab + β * kb := by rw [hm, Tax.tauMax]; field_simp
  constructor
  · rw [heirW_single, heirW_single]
    exact (Tax.inheritance_laffer hbk hA (mul_nonneg hβ.le hk) h1 h2).1
  · have e : giverW A k Ab kb β m m - giverW A k Ab kb β τ τ =
        β * ((1 - m) - (1 - τ)) * (A + β * ((1 - m) + (1 - τ)) * k / 2 + β * kb * ((1 - m) - (1 - τ))) := by
      rw [giverW_eq hk, giverW_eq hk]
      linear_combination β * ((1 - m) - (1 - τ)) * hm2
    have hgap : 0 < (1 - m) - (1 - τ) := by linarith
    have : 0 ≤ β * ((1 - m) + (1 - τ)) * k / 2 := by
      have : 0 ≤ (1 - m) + (1 - τ) := by linarith
      positivity
    have : 0 < A + β * ((1 - m) + (1 - τ)) * k / 2 + β * kb * ((1 - m) - (1 - τ)) := by
      have := mul_pos hbk hgap
      linarith
    have := mul_pos (mul_pos hβ hgap) this
    linarith

variable {W : World} {C : Contract W} {ι : Type*}

/-- **(X8(3)) The veil rejects separate rates above the Pareto end (every chooser, by Pareto; no transfers).** The
laws `inhL τ` give each being of `G` (the heir or the giver of family `(pos b).2`, as `(pos b).1` says) its welfare in
the economy on top of what else it has (`base`), and leave everyone else alike; `kmin ≥ 0` is a lower bound of the
capacities and `kmin < 2 k̄`. Then for `tauU kmin k̄ < τ ≤ 1`, `inhL τ` is not justified when `inhL (tauU kmin k̄)` is
feasible. -/
theorem above_tauU_not_justified [Nonempty C.State] {G : Finset W.Being} {inhL : ℝ → C.Law}
    {pos : W.Being → Bool × ι} {base : W.Being → ℝ} {A k : ι → ℝ} {Ab kb β σ kmin : ℝ}
    (hin : ∀ τ s b, b ∈ G → C.welfare (inhL τ) s b = base b +
      if (pos b).1 then heirW (A (pos b).2) (k (pos b).2) Ab kb β σ τ
      else giverW (A (pos b).2) (k (pos b).2) Ab kb β σ τ)
    (hout : ∀ τ τ' s b, b ∉ G → C.welfare (inhL τ) s b = C.welfare (inhL τ') s b)
    (hβ : 0 < β) (h0 : 0 ≤ kmin) (hkm : ∀ i, kmin ≤ k i) (hD : 0 < 2 * kb - kmin) (hG : G.Nonempty)
    (hfeas : inhL (tauU kmin kb) ∈ C.feasible) {τ : ℝ} (h1 : tauU kmin kb < τ) (h2 : τ ≤ 1) :
    ¬ C.Justified (inhL τ) := by
  intro h
  obtain ⟨b0, hb0⟩ := hG
  obtain ⟨s0⟩ := ‹Nonempty C.State›
  have hlt : ∀ s b, b ∈ G → C.welfare (inhL τ) s b < C.welfare (inhL (tauU kmin kb)) s b := by
    intro s b hb
    have key := above_tauU (A := A (pos b).2) (Ab := Ab) (σ := σ) hβ h0 (hkm (pos b).2) hD h1 h2
    rw [hin _ s b hb, hin _ s b hb]
    split_ifs
    · linarith [key.1]
    · linarith [key.2]
  refine h.efficient ⟨_, hfeas, fun s b => ?_, s0, b0, hlt s0 b0 hb0⟩
  by_cases hb : b ∈ G
  · exact (hlt s b hb).le
  · exact (hout _ _ s b hb).le

/-- **(X8(3)) Lex.Tax's bound carries over: the separate rate is at most `1/2` (every chooser, no transfers).** The
case `kmin = 0` of `above_tauU_not_justified`: in the altruistic economy, every justified rate up to `1` on the
responsive part is at most `1/2` when the rate `1/2` is feasible. -/
theorem responsive_rate_le_half [Nonempty C.State] {G : Finset W.Being} {inhL : ℝ → C.Law}
    {pos : W.Being → Bool × ι} {base : W.Being → ℝ} {A k : ι → ℝ} {Ab kb β σ : ℝ}
    (hin : ∀ τ s b, b ∈ G → C.welfare (inhL τ) s b = base b +
      if (pos b).1 then heirW (A (pos b).2) (k (pos b).2) Ab kb β σ τ
      else giverW (A (pos b).2) (k (pos b).2) Ab kb β σ τ)
    (hout : ∀ τ τ' s b, b ∉ G → C.welfare (inhL τ) s b = C.welfare (inhL τ') s b)
    (hβ : 0 < β) (hk : ∀ i, 0 ≤ k i) (hkb : 0 < kb) (hG : G.Nonempty)
    (hfeas : inhL (1 / 2) ∈ C.feasible) {τ : ℝ} (hτ : τ ≤ 1) (h : C.Justified (inhL τ)) : τ ≤ 1 / 2 := by
  by_contra hlt
  push Not at hlt
  have hz := tauU_zero hkb
  exact above_tauU_not_justified (kmin := 0) hin hout hβ le_rfl hk (by linarith) hG (hz ▸ hfeas)
    (hz ▸ hlt) hτ h

/-- **(X8(2)) One rate on whole estates above `tauMax Ā (β k̄)` is rejected (every chooser, by Pareto; no
transfers).** As `above_tauU_not_justified`, with one rate on the whole estate. -/
theorem single_above_tauMax_not_justified [Nonempty C.State] {G : Finset W.Being} {inhL : ℝ → C.Law}
    {pos : W.Being → Bool × ι} {base : W.Being → ℝ} {A k : ι → ℝ} {Ab kb β : ℝ}
    (hin : ∀ τ s b, b ∈ G → C.welfare (inhL τ) s b = base b +
      if (pos b).1 then heirW (A (pos b).2) (k (pos b).2) Ab kb β τ τ
      else giverW (A (pos b).2) (k (pos b).2) Ab kb β τ τ)
    (hout : ∀ τ τ' s b, b ∉ G → C.welfare (inhL τ) s b = C.welfare (inhL τ') s b)
    (hβ : 0 < β) (hA : ∀ i, 0 ≤ A i) (hk : ∀ i, 0 ≤ k i) (hkb : 0 < kb) (hG : G.Nonempty)
    (hfeas : inhL (Tax.tauMax Ab (β * kb)) ∈ C.feasible) {τ : ℝ} (h1 : Tax.tauMax Ab (β * kb) < τ)
    (h2 : τ ≤ 1) : ¬ C.Justified (inhL τ) := by
  intro h
  obtain ⟨b0, hb0⟩ := hG
  obtain ⟨s0⟩ := ‹Nonempty C.State›
  have hlt : ∀ s b, b ∈ G → C.welfare (inhL τ) s b < C.welfare (inhL (Tax.tauMax Ab (β * kb))) s b := by
    intro s b hb
    have key := single_laffer (A := A (pos b).2) (k := k (pos b).2) hβ hkb (hA _) (hk _) h1 h2
    rw [hin _ s b hb, hin _ s b hb]
    split_ifs
    · linarith [key.1]
    · linarith [key.2]
  refine h.efficient ⟨_, hfeas, fun s b => ?_, s0, b0, hlt s0 b0 hb0⟩
  by_cases hb : b ∈ G
  · exact (hlt s b hb).le
  · exact (hout _ _ s b hb).le

/-- **Pareto leaves every rate at or below the Pareto end (the veil's every-chooser argument stops there).** In the
law family of `above_tauU_not_justified`, if `G` holds the giver of a family of capacity `k i0 = k0` and the heir of a
family of capacity `k i1 ≥ k̄`, no rate `τ' ≤ 1` is Pareto-better than a rate `τ ≤ tauU k0 k̄`. -/
theorem not_paretoBetter {G : Finset W.Being} {inhL : ℝ → C.Law}
    {pos : W.Being → Bool × ι} {base : W.Being → ℝ} {A k : ι → ℝ} {Ab kb β σ : ℝ}
    (hin : ∀ τ s b, b ∈ G → C.welfare (inhL τ) s b = base b +
      if (pos b).1 then heirW (A (pos b).2) (k (pos b).2) Ab kb β σ τ
      else giverW (A (pos b).2) (k (pos b).2) Ab kb β σ τ)
    (hβ : 0 < β) (hkb : 0 < kb) {b0 b1 : W.Being} (hb0 : b0 ∈ G) (hb1 : b1 ∈ G) (hp0 : (pos b0).1 = false)
    (hp1 : (pos b1).1 = true) (hk0 : 0 ≤ k (pos b0).2) (hD : 0 < 2 * kb - k (pos b0).2) (hk1 : kb ≤ k (pos b1).2)
    (s : C.State) {τ τ' : ℝ} (hτu : τ ≤ tauU (k (pos b0).2) kb) (hτ' : τ' ≤ 1) (hne : τ' ≠ τ) :
    ¬ C.ParetoBetter (inhL τ') (inhL τ) := by
  rintro ⟨hle, -⟩
  have h0 := hle s b0
  have h1 := hle s b1
  rw [hin _ s b0 hb0, hin _ s b0 hb0, hp0] at h0
  rw [hin _ s b1 hb1, hin _ s b1 hb1, hp1] at h1
  simp only [Bool.false_eq_true, ↓reduceIte] at h0 h1
  rcases undominated (A0 := A (pos b0).2) (A1 := A (pos b1).2) (Ab := Ab) (σ := σ) hβ hk0 hD hkb hk1 hτu hτ' hne
    with h | h <;> linarith

end Upper

/-! ## Without transfers: the lower end -/

section Lower

/-- **Where givers are no better off than heirs, every chooser takes `−1/β` over any lower rate** (clean; families
alike: `A = Ā`, `k = k̄ > 0`). If at `−1/β` the giver (with its other welfare `cg`) is no better off than its heir
(with `ch`), then for every rate `τ < −1/β` every chooser weakly prefers `−1/β` (over the giver and the heir), the
utilitarian strictly: the giver gains more than the heir loses, and the giver is the worse off. -/
theorem poorer_givers {φ : ℝ → ℝ} (hφ : Chooser φ) {A k β σ σ' cg ch τ : ℝ} (hβ : 0 < β) (hk : 0 < k)
    (hτ : τ < -1 / β) (hpoor : cg + giverW A k A k β σ' (-1 / β) ≤ ch + heirW A k A k β σ' (-1 / β)) :
    φ (cg + giverW A k A k β σ τ) + φ (ch + heirW A k A k β σ τ) ≤
      φ (cg + giverW A k A k β σ' (-1 / β)) + φ (ch + heirW A k A k β σ' (-1 / β)) ∧
    cg + giverW A k A k β σ τ + (ch + heirW A k A k β σ τ) <
      cg + giverW A k A k β σ' (-1 / β) + (ch + heirW A k A k β σ' (-1 / β)) := by
  set t := -1 / β with ht
  have hbt : β * t = -1 := by rw [ht]; field_simp
  -- the heir's loss and the giver's gain
  have hH : ∀ s r, heirW A k A k β s r = A + β * (1 - r) * k := fun s r => by rw [heirW_eq]; ring
  have hGv : ∀ s r, giverW A k A k β s r = β * A + β ^ 2 * (1 - r) * k - β ^ 2 * (1 - r) ^ 2 * k / 2 :=
    fun s r => by rw [giverW_eq hk.le]; ring
  set d := β * k * (t - τ) with hd
  set g := giverW A k A k β σ' t - giverW A k A k β σ τ with hg
  have hdpos : 0 < d := mul_pos (mul_pos hβ hk) (by linarith)
  have hdh : heirW A k A k β σ τ - heirW A k A k β σ' t = d := by rw [hH, hH, hd]; ring
  -- g − d = β² k (t − τ)²/2 > 0
  have hgd : g - d = β ^ 2 * k * (t - τ) ^ 2 / 2 := by
    rw [hg, hd, hGv, hGv]
    linear_combination (β * k * (τ - t)) * hbt
  have hgd' : d < g := by
    have : 0 < β ^ 2 * k * (t - τ) ^ 2 / 2 := by
      have : 0 < t - τ := by linarith
      positivity
    linarith
  have ex : cg + giverW A k A k β σ' t = (cg + giverW A k A k β σ τ) + g := by rw [hg]; ring
  have ey : ch + heirW A k A k β σ' t = (ch + heirW A k A k β σ τ) - d := by linarith
  rw [ex, ey] at hpoor ⊢
  refine ⟨?_, by linarith⟩
  have hgl := Contract.gain_loss hφ (x := cg + giverW A k A k β σ τ) (g := g) (y := ch + heirW A k A k β σ τ)
    (d := d) (by linarith) hdpos.le (by linarith) (by linarith)
  have hm : 0 ≤ φ (ch + heirW A k A k β σ τ) - φ (ch + heirW A k A k β σ τ - d) := sub_nonneg.2 (hφ.1 (by linarith))
  have h3 := mul_le_mul_of_nonneg_left hgd'.le hm
  have h4 := le_of_mul_le_mul_right (h3.trans hgl) hdpos
  linarith

end Lower

/-! ### A model: the choosers split below `−1/β` where heirs are poorer -/

namespace SplitModel

open Worlds.Tab3

/-- The economy's values at `β = k = 1`, one family alike (`A = 0`), any rate on the non-responsive part: at the rate
`−1` (`= −1/β`) the heir has `2` and the giver `0`; at the lower rate `−2` the heir has `3` and the giver `−3/2`. -/
theorem economy_values (σ : ℝ) :
    heirW 0 1 0 1 1 σ (-1) = 2 ∧ giverW 0 1 0 1 1 σ (-1) = 0 ∧
      heirW 0 1 0 1 1 σ (-2) = 3 ∧ giverW 0 1 0 1 1 σ (-2) = -3 / 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [heirW, giverW, grant, bq]

/-- The table: person 0 the giver (other welfare `−2`), person 1 the heir (other welfare `−10`: heirs poorer than
givers), person 2 unaffected. `false` is the rate `−1/β = −1`, `true` the lower rate `−2`. -/
noncomputable def wS (l : Bool) (_s b : Fin 3) : ℝ := if l then ![-2 + -3 / 2, -10 + 3, 0] b else ![-2 + 0, -10 + 2, 0] b

theorem wS_nonpos (l : Bool) (s b : Fin 3) : wS l s b ≤ 0 := by
  unfold wS; cases l <;> fin_cases b <;> norm_num

/-- **Without transfers, a rate below `−1/β` can be justified.** In the three-person model of the economy, the
utilitarian strictly prefers `−1/β`, the cautious chooser `min (·, −7)` (for whom the poorer heir counts most) strictly
prefers the lower rate `−2`: both rates are justified, and `−1/β` is no lower bound for every chooser. G3 holds. -/
theorem split :
    (mk3 Bool wS wS_nonpos).Justified false ∧ (mk3 Bool wS wS_nonpos).Justified true ∧
      BadMinority (mk3 Bool wS wS_nonpos) := by
  refine ⟨justified_bool (l := false) chooser_id ?_, justified_bool (l := true) (chooser_min (-7)) ?_,
    badMinority_mk3⟩
  · simp [wS, Fin.sum_univ_three]; norm_num
  · simp [wS, Fin.sum_univ_three, min_def]; norm_num

end SplitModel

/-! ## The annual rate for negative rates (Article X8(6)(c)) -/

section Annual

/-- **The annualization holds for every rate below one** (clean): compounded over `G ≥ 1` years, the annual rate
`Lineages.annualRate τ G` takes (or, for `τ < 0`, adds) the share `τ`: `(1 − t)^G = 1 − τ`. -/
theorem annualRate_equiv_lt_one {τ : ℝ} (hτ1 : τ < 1) {G : ℕ} (hG : 0 < G) :
    (1 - Lineages.annualRate τ G) ^ G = 1 - τ := by
  have h0 : (0 : ℝ) < 1 - τ := by linarith
  have hG' : (G : ℝ) ≠ 0 := by exact_mod_cast hG.ne'
  unfold Lineages.annualRate
  rw [sub_sub_cancel, ← Real.rpow_natCast, ← Real.rpow_mul h0.le, one_div_mul_cancel hG', Real.rpow_one]

/-- **(X8(6)(c)) A negative rate annualizes to an annual subsidy** (clean): for `τ < 0` and `G ≥ 1`, the annual rate is
negative, no larger in size than `τ` (`τ ≤ t < 0`), and compounds to `τ` over `G` years. The arithmetic of (6)(a)
carries over; not paying the annual subsidy is a choice, not a consequence of the arithmetic. -/
theorem annualRate_neg {τ : ℝ} (hτ : τ < 0) {G : ℕ} (hG : 0 < G) :
    (1 - Lineages.annualRate τ G) ^ G = 1 - τ ∧ τ ≤ Lineages.annualRate τ G ∧ Lineages.annualRate τ G < 0 := by
  have h1 : (1 : ℝ) < 1 - τ := by linarith
  have hG1 : (1 : ℝ) ≤ G := by exact_mod_cast hG
  refine ⟨annualRate_equiv_lt_one (by linarith) hG, ?_, ?_⟩
  · unfold Lineages.annualRate
    have : (1 - τ) ^ (1 / (G : ℝ)) ≤ (1 - τ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h1.le ((div_le_one (by linarith)).2 hG1)
    rw [Real.rpow_one] at this
    linarith
  · unfold Lineages.annualRate
    have : 1 < (1 - τ) ^ (1 / (G : ℝ)) := Real.one_lt_rpow h1 (by positivity)
    linarith

end Annual

end Lex.BequestJoint
