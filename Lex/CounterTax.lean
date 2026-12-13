/-
Lex.CounterTax: counterexamples to the reach of three tax rules (Chapter 6). Each section keeps the premises the
article names and shows the rule as worded failing.

"Clean" means a model without the veil.

1. The order of the bases (Article X2(1)). In `Lex.Tax`'s own worked economy (a harm charged at `h`, a rent `R`,
   effort taxed at `t`), add a uniform levy of `L` on each of `n` beings. Its base (one per being) does not respond, so
   it changes no choice (`Tax.inelastic_same_choice` with a constant base). Every revenue above `h(β − h) + R` is then
   raised at the first-best surplus (`levy_reaches_first_best`), and every mix that taxes effort or charges off the
   harm, raising the same revenue, has strictly less surplus (`levy_beats_responsive`). So "only then from bases that
   respond, which raise revenue at a loss" holds only on a menu without a uniform levy; `Tax.distortion_needed` is
   stated on that menu.
2. "A base that responds less raises more" (Article X2(2)). With quadratic burdens `r²/(2k)` (Lex.TaxBases) the
   parameter `k` is the base's size over its responsiveness, `k = S/e` for a base of size `S` whose quantity falls by
   `S·e` per unit of rate. A small base that responds less raises less than a large base that responds more
   (`less_responsive_raises_less`): base A with `S = 1`, `e = 1`; base B with `S = 4`, `e = 2`. The least burden
   raises `R/3` from A and `2R/3` from B, and every split with A raising at least B's share costs strictly more.
3. A rent tax on the rent realized (Article X4(1), at the full rate of its Range). `Tax.inelastic_no_distortion`
   needs a base the holder's choice cannot move (hB: `B x = B y`). Where the tax falls on the rent the holder actually
   realizes (`B = π`), a rate below one leaves the best use unchanged (`realized_below_one`), but the full rate leaves
   the holder indifferent among all uses, and a use that wastes the whole rent is a best choice
   (`realized_full_rate_waste`). The full rate is neutral only on a rent assessed independently of the use made.
-/
import Lex.Tax

namespace Lex.CounterTax

/-! ## 1. A uniform levy beats the order "rents, then responsive bases" -/

/-- **A uniform levy changes no choice** (clean): its base, one unit per being, is the same whatever the being does,
so the untaxed best choice stays a best choice at every levy (`Tax.inelastic_same_choice`). -/
theorem levy_same_choice {X : Type*} {π : X → ℝ} {x₀ : X} (h0 : ∀ x, π x ≤ π x₀) (L : ℝ) :
    ∀ x, π x - L * (fun _ : X => (1 : ℝ)) x ≤ π x₀ - L * (fun _ : X => (1 : ℝ)) x₀ :=
  Tax.inelastic_same_choice (B := fun _ => (1 : ℝ)) (fun _ _ => rfl) h0 L

/-- **Every revenue is reached at the first-best surplus with a uniform levy** (clean). With `n > 0` beings and a
levy `L = (Rev − h(β − h) − R)/n` each, the charge `h`, the whole rent and no effort tax raise exactly `Rev`; the
levy, a transfer that changes no choice, leaves the surplus at `Tax.surplus β h R x h 1 0`. -/
theorem levy_reaches_first_best (β h R x Rev : ℝ) {n : ℝ} (hn : 0 < n) :
    Tax.revenue β R x h 1 0 + n * ((Rev - (h * (β - h) + R)) / n) = Rev := by
  unfold Tax.revenue
  field_simp
  ring

/-- **The levy beats every mix that taxes a responsive base** (clean). In `Tax`'s economy with `x > 0`, any mix
`(tp, τ, t)` that taxes effort (`t ≠ 0`) or charges off the harm (`tp ≠ h`) has strictly less surplus than the
first-best mix with the levy of `levy_reaches_first_best`, which raises any revenue `Rev`, in particular one above
`h(β − h) + R`. So beyond the charges and the rents, revenue is not raised "from bases that respond, at a loss" where
a uniform levy is feasible. -/
theorem levy_beats_responsive {β h R x Rev tp τ t n : ℝ} (hx : 0 < x) (hn : 0 < n) (hdist : tp ≠ h ∨ t ≠ 0) :
    Tax.revenue β R x h 1 0 + n * ((Rev - (h * (β - h) + R)) / n) = Rev ∧
      Tax.surplus β h R x tp τ t < Tax.surplus β h R x h 1 0 :=
  ⟨levy_reaches_first_best β h R x Rev hn, (Tax.priority β h R x hx tp τ t).2.1 hdist⟩

/-- The case the article's order addresses: revenue above what the charges and the rents raise. Every mix of the
three bases that raises it loses surplus (`Tax.distortion_needed`), and the levy raises it with none. -/
theorem levy_where_distortion_needed {β h R x Rev tp τ t n : ℝ} (hx : 0 < x) (hn : 0 < n) (hR : 0 ≤ R)
    (hτ : τ ≤ 1) (hRev : h * (β - h) + R < Rev) (hraise : Rev ≤ Tax.revenue β R x tp τ t) :
    Tax.surplus β h R x tp τ t < Tax.surplus β h R x h 1 0 ∧
      Tax.revenue β R x h 1 0 + n * ((Rev - (h * (β - h) + R)) / n) = Rev ∧
      0 < (Rev - (h * (β - h) + R)) / n :=
  ⟨Tax.distortion_needed hx hR hτ hRev hraise, levy_reaches_first_best β h R x Rev hn,
    div_pos (by linarith) hn⟩

/-! ## 2. A base that responds less can raise less -/

/-- The burden of raising `rA` and `rB` from two bases with quadratic burdens `r²/(2k)`, `k = S/e`: base A with
`S = 1, e = 1` (`k = 1`), base B with `S = 4, e = 2` (`k = 2`). B responds more, in elasticity (2 > 1) and in its
absolute response `S·e` (8 > 1). -/
noncomputable def burdenAB (rA rB : ℝ) : ℝ := rA ^ 2 / (2 * 1) + rB ^ 2 / (2 * 2)

/-- **The least burden raises less from the base that responds less** (clean). For every total `R > 0`: raising
`R/3` from A and `2R/3` from B costs `R²/6`, the least of all splits (`TaxBases.quad_burden_ge` in this case), and
every split in which A, the base that responds less, raises at least as much as B costs strictly more. -/
theorem less_responsive_raises_less {R : ℝ} (hR : 0 < R) :
    burdenAB (R / 3) (2 * R / 3) = R ^ 2 / 6 ∧
      (∀ rA rB, rA + rB = R → R ^ 2 / 6 ≤ burdenAB rA rB) ∧
      (∀ rA rB, rA + rB = R → rB ≤ rA → R ^ 2 / 6 < burdenAB rA rB) ∧
      R / 3 < 2 * R / 3 := by
  refine ⟨by unfold burdenAB; ring, fun rA rB h => ?_, fun rA rB h hle => ?_, by linarith⟩
  · have hB : rB = R - rA := by linarith
    subst hB
    unfold burdenAB
    nlinarith [sq_nonneg (rA - R / 3)]
  · have hB : rB = R - rA := by linarith
    subst hB
    have hA : R / 2 ≤ rA := by linarith
    unfold burdenAB
    nlinarith [sq_nonneg (rA - R / 3), mul_pos hR hR]

/-! ## 3. A full tax on the rent realized leaves the use undetermined -/

/-- Two uses of a site: the best (`true`), which yields a rent of 10, and a wasteful one (`false`), which yields 0. -/
def siteRent : Bool → ℝ := fun u => if u then 10 else 0

/-- **Below the full rate, a tax on the rent realized keeps the best use** (clean): at `τ < 1` the holder's net
`(1 − τ)·π` is strictly highest at the best use. -/
theorem realized_below_one {τ : ℝ} (hτ : τ < 1) : siteRent false - τ * siteRent false < siteRent true - τ * siteRent true := by
  simp only [siteRent]
  norm_num
  linarith

/-- **At the full rate, the waste of the whole rent is a best choice** (clean). Taxing the rent realized
(`B = π`, so hB of `Tax.inelastic_no_distortion` fails: `B true ≠ B false`) at τ = 1 gives the holder 0 at every use,
so the wasteful use is a best response, and it loses the whole rent: `π false < π true`. -/
theorem realized_full_rate_waste :
    (∀ u, siteRent u - 1 * siteRent u ≤ siteRent false - 1 * siteRent false) ∧
      siteRent false < siteRent true ∧ siteRent true ≠ siteRent false := by
  refine ⟨fun u => by cases u <;> simp [siteRent], by simp [siteRent], by simp [siteRent]⟩

/-- **The same tax on the rent assessed at the best use keeps the best use at the full rate** (clean): with the base
fixed at the best use's rent, whatever use is made (`Tax.inelastic_same_choice`), the best use stays best at τ = 1. -/
theorem assessed_full_rate_keeps :
    ∀ u, siteRent u - 1 * (fun _ : Bool => siteRent true) u ≤
      siteRent true - 1 * (fun _ : Bool => siteRent true) true :=
  Tax.inelastic_same_choice (B := fun _ : Bool => siteRent true) (fun _ _ => rfl)
    (fun u => by cases u <;> simp [siteRent]) 1

end Lex.CounterTax
