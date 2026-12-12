/-
Lex.IP: intellectual property (civil law).

Premises used: the veil (later generations included), G (good and bad actors, indistinguishable ex ante), I
(self-interest: "creators create when the expected return covers the cost"), and Lex's results that information is
non-rival (a copy costs nothing and diminishes the work for no one) and that markets need correcting where they fail
(public goods). A creation is a `Work` (value `V`, own return `u`, cost `C`, monopoly profit `π` and deadweight loss
`d` of a perpetual right, all present values); a term is its protection fraction `x = 1 - e^{-rT}` in `[0, 1]`.

**What is derived.** "Every chooser" means every increasing concave chooser (Rawls and Harsanyi at once).
- (a) The trade-off (Nordhaus 1969).
  - Economics: free riding (`Work.free_riding`, `Work.public_good`); the least sufficient term `x* = (C - u)⁺/π` is the
    optimal term (`Work.surplus_le_least`) and the unique one (`Work.surplus_lt_least`); both `T = 0` and `T = ∞` are
    rejected (`Work.zero_rejected`, `Work.perpetual_rejected`, `Work.least_interior`); in years,
    `T* = (1/r) log(π/(π - (C - u)))` (`Work.termOf_least`). Many works under one term: an optimal term exists, it is
    a break-even term (`Work.exists_optimal`), and it is finite and positive under natural conditions
    (`Work.optimal_interior`). Unknown costs (utilitarian, expected surplus): `x* = V/(π + 2d)`, interior iff
    `0 < V < π + 2d` (`smooth_optimal`, `smooth_optimal_unique`, `smooth_interior`).
  - Veil: from I1, a self-interested creator does not create when its return falls short of its cost
    (`Creator.abstains`, `Creator.free_riding`). Every term too short to induce creation, `T = 0` among them, is
    rejected by every chooser with no transfers needed (`OneWork.insufficient_not_justified`: the least sufficient term
    exactly compensates the creator). With transfers (`Shareable`), the veil picks the policy with the largest total
    (`PolicyFamily.justified_max`), hence the least sufficient term (`PolicyFamily.justified_least`,
    `OneWork.justified_least`, `OneWork.perpetual_not_justified`) and, for many works, a finite positive term
    (`PolicyFamily.justified_interior`). Every chooser. Without transfers: the utilitarian chooser ranks terms by
    surplus (`OneWork.utilitarian_lt`, utilitarian only), so no longer term is ever superior to the least sufficient
    one (`OneWork.not_superior_least`).
- (b) Prizes and public funding. A prize on delivery beats the right exactly when `ex · π < d · (1 - q)`
  (`Work.prize_better_iff`, `Work.right_better_iff`): `ex` the excess burden of public funds, `q` the chance the funder
  is bad (G2). Paying on delivery beats paying in advance (`Work.prize_minus_grant`). A funder who cannot tell works
  apart loses to the right, which uses the market's decentralized information about value
  (`Work.right_beats_uniform_prize`). Veil: `PolicyFamily.justified_unique`; Model 4 (`Models.m4_instrument`).
- (c) Later generations. Hold-up of follow-on creation is a deadweight loss borne by later generations
  (`smooth_blocking`); counting them shortens the optimal term (`argmax_le`, `smooth_blocking_shortens`), and the veil,
  which counts them, does so (`PolicyFamily.justified_later_shortens`, every chooser with transfers; Model 2: term
  `1/4` instead of the present generation's `1/2`, `Models.m2_justified_term`, `Models.m2_present_optimum`).
- (d) Protection by need, whoever the creator is. No exclusive right where creation would happen anyway
  (`Work.anyway_no_right`, `PolicyFamily.justified_anyway`); a creation that costs almost nothing needs almost no
  protection (`Work.least_le_cost`); protection by need beats every other rule (`Work.need_rule_unique`); every
  optimal rule, and every justified law, gives works with the same data the same term (`Work.optimal_rule_kind_blind`,
  `PolicyFamily.justified_kind_blind`); a rule by kind is beaten (`Work.kind_rule_beaten`). Model 3: an AI and an
  individual swap terms when they swap needs (`Models.m3_ai_anyway`, `Models.m3_swapped`).
- (e) Non-rival uses. An exception for a use that takes no sale leaves the incentive intact and helps the user
  (`Work.exception_made_iff`, `Work.exception_creatorGain`, `Work.exception_usersGain`); forbidding such a use is
  rejected by every chooser (`HarmlessUse.not_justified`) and breaks the derived P7 (`HarmlessUse.not_exAnteFreedom`).
  A substitutive exception undoes creation at the least term (`Work.substitutive_kills`) and pays exactly when
  `d δ < g π` (`Work.exception_better_iff`).

**Premises introduced.** `Work.Made` (I as worded above; its strict cases derived from I1 by `Creator`); `Shareable`
(lump-sum transfers can share a gain; now `Contract.Shareable` in the core, where it follows from the one transfers
premise `Contract.Transfers` by `shareable_of_transfers`; needed: `Models.n1_not_shareable`; consistent:
`Models.m1_shareable`);
`PolicyFamily` (laws apply policies, transfers create no surplus; consistent: `Models.m1_family`, `Models.n1_family`);
`Creator` (consistent: `Models.m1_creator`); `OneWork` (consistent: `Models.m1_onework`, `Models.n1_onework`,
`Models.n2_onework`; its users' condition is needed: `Models.n2_zero_justified`); `HarmlessUse` (consistent:
`Models.m5_harmless`). Every model is a `Contract` over a four-being world (an individual and an AI who create, a user,
a later individual), built by `Models.polC`, so every axiom of `Lex.Axioms` holds in it.

**Not derivable, with the suggested priority rules.**
1. Without transfers the veil leaves the term between the least sufficient one and longer ones open: in Model N1 both
   the least term and the perpetual term are justified (`Models.n1_least_justified`, `Models.n1_perpetual_justified`),
   because a maximin-type chooser may want the creator's rent when the creator is worst off. Suggested: a tie-break
   below the veil, the least sufficient term (the utilitarian choice, `OneWork.not_superior_least`). Reason: a longer
   term transfers to the creator at a deadweight cost; the safety net redistributes more cheaply.
2. The choice between prize and right turns on measured quantities (`ex`, `q`, `d/π`, the funder's information): the
   condition is derived, the numbers are the legislature's.
3. When the follow-on needs the work, the sign of (c) depends on `π + 2d < 2qV` (`smooth_followon_shortens_iff`).
4. When a work's need cannot be observed, the law needs a proxy; kind cannot be one (P1 among the alike). Which proxy
   (evidence of investment, the creation process) is not derived here.
-/
import Lex.Axioms

open Finset Filter

namespace Lex.IP

open Contract (Shareable exists_selfish superiorP_of_le not_superior_of_lt)

/-! ## 1. One creation: the incentive and the deadweight loss (Nordhaus 1969)

A creation is described by five numbers, all present values. A term of protection is measured by its **protection
fraction** `x ∈ [0, 1]`: the share of the work's discounted life during which the exclusive right runs. In continuous
time with interest rate `r`, a term of `T` years has `x = 1 - e^{-rT}` (`protFrac`, §2): `x = 0` is no protection and
`x = 1` is perpetual protection (`T = ∞`). Copying is free (information is non-rival), so without the right the price
falls to the cost of a copy, zero: the creator earns only its own return `own`. -/

/-- **A creation** (one work), in present values. -/
structure Work where
  /-- `V`: what the work is worth to its users (and to later creators who build on it) with free access. -/
  val : ℝ
  /-- `u`: what the work returns to its creator without any exclusive right (own use, lead time, reputation). -/
  own : ℝ
  /-- `C`: the cost of creating it. -/
  cost : ℝ
  /-- `π`: the monopoly profit a perpetual exclusive right would bring (paid by the users). -/
  prof : ℝ
  /-- `d`: the deadweight loss a perpetual exclusive right would cause (uses priced out, follow-on held up). -/
  dwl : ℝ

namespace Work

variable (w : Work)

/-- **Premise I for a creator** (people mostly follow their self-interest; here "creators create
when the expected return covers the cost"). Under a term with protection fraction `x`, the work is made when its own
return plus the monopoly profit over the term covers the cost. (`Lex.IP.Creator` derives the strict cases from the
axiom I1 in every state in which the creator is self-interested; a tie is resolved, as the word "covers" says, toward
creating.) -/
def Made (x : ℝ) : Prop := w.cost ≤ w.own + w.prof * x

noncomputable instance decMade (w : Work) (x : ℝ) : Decidable (w.Made x) :=
  inferInstanceAs (Decidable (w.cost ≤ _))

/-- What the creator gains under the term `x`: its own return and the monopoly profit over the term, less the cost,
if it creates; nothing if it does not. -/
noncomputable def creatorGain (x : ℝ) : ℝ := if w.Made x then w.own + w.prof * x - w.cost else 0

/-- What one group of users gains from the work under the term `x`: its value `v`, less the monopoly payments `p` and
the deadweight loss `e` it bears over the term, if the work is made. -/
noncomputable def share (v p e x : ℝ) : ℝ := if w.Made x then v - (p + e) * x else 0

/-- What all users gain under the term `x`. -/
noncomputable def usersGain (x : ℝ) : ℝ := w.share w.val w.prof w.dwl x

/-- **The surplus** of the work under the term `x`: its value and own return, less its cost and the deadweight loss
over the term, if it is made. The monopoly profit is a transfer from users to the creator and cancels. -/
noncomputable def surplus (x : ℝ) : ℝ := if w.Made x then w.val + w.own - w.cost - w.dwl * x else 0

/-- **The least sufficient term**: the smallest protection fraction under which the work is made,
`max 0 ((C - u)/π)`. It supplies exactly the incentive the creator needs, `(C - u)⁺`, and no more. -/
noncomputable def least : ℝ := max 0 ((w.cost - w.own) / w.prof)

/-- The surplus is the creator's gain plus the users' gain. -/
theorem surplus_eq (x : ℝ) : w.surplus x = w.creatorGain x + w.usersGain x := by
  unfold surplus creatorGain usersGain share
  split_ifs <;> ring

/-- When two groups of beings share the users' side (their values, payments and deadweight losses add up to the
work's), the creator's gain and theirs add up to the surplus. -/
theorem creatorGain_add_shares {v₁ v₂ p₁ p₂ e₁ e₂ : ℝ} (hv : v₁ + v₂ = w.val) (hp : p₁ + p₂ = w.prof)
    (he : e₁ + e₂ = w.dwl) (x : ℝ) :
    w.creatorGain x + w.share v₁ p₁ e₁ x + w.share v₂ p₂ e₂ x = w.surplus x := by
  unfold surplus creatorGain share
  split_ifs
  · rw [← hv, ← hp, ← he]; ring
  · ring

variable {w}

/-- When the work is made, its surplus is its value and own return less its cost and the deadweight loss over the
term. -/
theorem surplus_of_made {x : ℝ} (h : w.Made x) : w.surplus x = w.val + w.own - w.cost - w.dwl * x := ite_eq_left h
/-- When the work is not made, its surplus is zero. -/
theorem surplus_of_not_made {x : ℝ} (h : ¬ w.Made x) : w.surplus x = 0 := ite_eq_right h
/-- When the work is made, the creator gains its own return and the profit over the term, less the cost. -/
theorem creatorGain_of_made {x : ℝ} (h : w.Made x) : w.creatorGain x = w.own + w.prof * x - w.cost := ite_eq_left h
/-- When the work is not made, the creator gains nothing. -/
theorem creatorGain_of_not_made {x : ℝ} (h : ¬ w.Made x) : w.creatorGain x = 0 := ite_eq_right h
/-- When the work is made, a group of users gains its value less its payments and deadweight loss over the term. -/
theorem share_of_made {v p e x : ℝ} (h : w.Made x) : w.share v p e x = v - (p + e) * x := ite_eq_left h
/-- When the work is not made, the users gain nothing. -/
theorem share_of_not_made {v p e x : ℝ} (h : ¬ w.Made x) : w.share v p e x = 0 := ite_eq_right h

/-- The work is made exactly when the term reaches its break-even protection `(C - u)/π`. -/
theorem made_iff (hπ : 0 < w.prof) {x : ℝ} : w.Made x ↔ (w.cost - w.own) / w.prof ≤ x := by
  rw [div_le_iff₀ hπ]
  unfold Made
  constructor <;> intro h <;> linarith

/-- The work is made exactly when the term reaches its break-even protection, given as a number. -/
theorem made_iff_num {a : ℝ} (hπ : 0 < w.prof) (ha : (w.cost - w.own) / w.prof = a) {x : ℝ} :
    w.Made x ↔ a ≤ x := by
  rw [made_iff hπ, ha]

/-- A longer term never undoes creation. -/
theorem made_mono (hπ : 0 ≤ w.prof) {x y : ℝ} (hxy : x ≤ y) (h : w.Made x) : w.Made y := by
  unfold Made at *
  nlinarith [mul_le_mul_of_nonneg_left hxy hπ]

/-- The least sufficient term is not negative. -/
theorem least_nonneg : 0 ≤ w.least := le_max_left _ _

/-- For a nonnegative term, the work is made exactly when the term is at least the least sufficient term. -/
theorem made_iff_least (hπ : 0 < w.prof) {x : ℝ} (hx : 0 ≤ x) : w.Made x ↔ w.least ≤ x := by
  rw [made_iff hπ, least, max_le_iff]
  exact ⟨fun h => ⟨hx, h⟩, fun h => h.2⟩

/-- Under the least sufficient term the work is made. -/
theorem least_made (hπ : 0 < w.prof) : w.Made w.least := (made_iff_least hπ least_nonneg).2 le_rfl

/-- When the own return does not cover the cost, the least sufficient term is `(C - u)/π`. -/
theorem least_eq (hπ : 0 < w.prof) (h : w.own ≤ w.cost) : w.least = (w.cost - w.own) / w.prof :=
  max_eq_right (div_nonneg (sub_nonneg.2 h) hπ.le)

/-- A creator whose own return covers its cost needs no protection: its least sufficient term is zero. -/
theorem least_eq_zero (hπ : 0 < w.prof) (h : w.cost ≤ w.own) : w.least = 0 :=
  max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) hπ.le)

/-- When the perpetual profit covers the net cost, the least sufficient term is at most perpetuity. -/
theorem least_le_one (hπ : 0 < w.prof) (h : w.cost - w.own ≤ w.prof) : w.least ≤ 1 :=
  max_le zero_le_one ((div_le_one₀ hπ).2 h)

/-- When the perpetual profit exceeds the net cost, the least sufficient term is finite (below perpetuity). -/
theorem least_lt_one (hπ : 0 < w.prof) (h : w.cost - w.own < w.prof) : w.least < 1 :=
  max_lt zero_lt_one ((div_lt_one₀ hπ).2 h)

/-- When the own return does not cover the cost, the least sufficient term is positive. -/
theorem least_pos (hπ : 0 < w.prof) (h : w.own < w.cost) : 0 < w.least :=
  lt_max_of_lt_right (div_pos (sub_pos.2 h) hπ)

/-- **Protection proportional to need.** The least sufficient term is at most the cost over the profit rate: a
creation that costs almost nothing needs almost no protection. -/
theorem least_le_cost (hπ : 0 < w.prof) (hown : 0 ≤ w.own) (hc : 0 ≤ w.cost) : w.least ≤ w.cost / w.prof :=
  max_le (div_nonneg hc hπ.le) ((div_le_div_iff_of_pos_right hπ).2 (by linarith))

/-- **The creator is exactly compensated** under the least sufficient term: its gain is zero, as it is when it does
not create. -/
theorem creatorGain_least (hπ : 0 < w.prof) (h : w.own ≤ w.cost) : w.creatorGain w.least = 0 := by
  rw [creatorGain_of_made (least_made hπ), least_eq hπ h]
  have : w.prof * ((w.cost - w.own) / w.prof) = w.cost - w.own := by
    rw [mul_comm]; exact div_mul_cancel₀ _ hπ.ne'
  linarith

/-- **(a) Free riding: no protection, no creation.** If its own return does not cover its cost, a creator offered no
exclusive right does not create (copying is free, so its return is its own return alone). Nothing is gained by anyone,
and the users' gain is zero. -/
theorem free_riding (h : w.own < w.cost) :
    ¬ w.Made 0 ∧ w.surplus 0 = 0 ∧ w.creatorGain 0 = 0 ∧ w.usersGain 0 = 0 := by
  have hm : ¬ w.Made 0 := by unfold Made; intro h'; linarith
  exact ⟨hm, surplus_of_not_made hm, creatorGain_of_not_made hm, share_of_not_made hm⟩

/-- **(a) A public good.** A creation worth more than its cost (net of the creator's own return) is not made without
protection when its own return does not cover its cost: the market alone fails. -/
theorem public_good (h : w.own < w.cost) (hv : w.cost < w.val + w.own) :
    ¬ w.Made 0 ∧ 0 < w.val + w.own - w.cost :=
  ⟨(free_riding h).1, by linarith⟩

/-- **(a) The least sufficient term is optimal** (Nordhaus, one work): no term gives a larger surplus, provided the
work is worth making under it. A longer term only adds deadweight loss; a shorter one loses the work. -/
theorem surplus_le_least (hπ : 0 < w.prof) (hd : 0 ≤ w.dwl)
    (hv : 0 ≤ w.val + w.own - w.cost - w.dwl * w.least) {x : ℝ} (hx : 0 ≤ x) :
    w.surplus x ≤ w.surplus w.least := by
  rw [surplus_of_made (least_made hπ)]
  by_cases hm : w.Made x
  · rw [surplus_of_made hm]
    have h1 := (made_iff_least hπ hx).1 hm
    nlinarith [mul_le_mul_of_nonneg_left h1 hd]
  · rw [surplus_of_not_made hm]
    exact hv

/-- **(a) The least sufficient term is the unique optimum** when the right causes some deadweight loss and the work is
worth more than its cost and the deadweight loss of that term. -/
theorem surplus_lt_least (hπ : 0 < w.prof) (hd : 0 < w.dwl)
    (hv : 0 < w.val + w.own - w.cost - w.dwl * w.least) {x : ℝ} (hx : 0 ≤ x) (hne : x ≠ w.least) :
    w.surplus x < w.surplus w.least := by
  rw [surplus_of_made (least_made hπ)]
  by_cases hm : w.Made x
  · rw [surplus_of_made hm]
    have h1 := (made_iff_least hπ hx).1 hm
    have h2 : w.least < x := lt_of_le_of_ne h1 (Ne.symm hne)
    nlinarith [mul_lt_mul_of_pos_left h2 hd]
  · rw [surplus_of_not_made hm]
    exact hv

/-- **(a) No protection is rejected** (`T = 0`): when the creator's own return does not cover its cost and the work
is worth its cost and the deadweight loss of the least sufficient term, that term gives a strictly larger
surplus. -/
theorem zero_rejected (hπ : 0 < w.prof) (h : w.own < w.cost)
    (hv : 0 < w.val + w.own - w.cost - w.dwl * w.least) : w.surplus 0 < w.surplus w.least := by
  rw [(free_riding h).2.1, surplus_of_made (least_made hπ)]
  exact hv

/-- **(a) Perpetual protection is rejected** (`T = ∞`): when the right causes some deadweight loss and a finite term
suffices (`C - u < π`), the least sufficient term gives a strictly larger surplus. -/
theorem perpetual_rejected (hπ : 0 < w.prof) (hd : 0 < w.dwl) (hlt : w.cost - w.own < w.prof)
    (hv : 0 < w.val + w.own - w.cost - w.dwl * w.least) : w.surplus 1 < w.surplus w.least :=
  surplus_lt_least hπ hd hv zero_le_one (least_lt_one hπ hlt).ne'

/-- **(a) The optimal term is interior**: positive when the creator's own return does not cover its cost, and
finite (below perpetuity) when a finite term suffices. -/
theorem least_interior (hπ : 0 < w.prof) (h0 : w.own < w.cost) (h1 : w.cost - w.own < w.prof) :
    0 < w.least ∧ w.least < 1 :=
  ⟨least_pos hπ h0, least_lt_one hπ h1⟩

/-! ## 2. The term in years -/

/-- The protection fraction of a term of `T` years at interest rate `r`: `1 - e^{-rT}`. -/
noncomputable def protFrac (r T : ℝ) : ℝ := 1 - Real.exp (-(r * T))

/-- The term in years that gives the protection fraction `x`: `-log(1 - x)/r`. -/
noncomputable def termOf (r x : ℝ) : ℝ := -Real.log (1 - x) / r

/-- `termOf` gives the term with the required protection fraction. -/
theorem protFrac_termOf {r x : ℝ} (hr : 0 < r) (hx : x < 1) : protFrac r (termOf r x) = x := by
  unfold protFrac termOf
  have e : r * (-Real.log (1 - x) / r) = -Real.log (1 - x) := by field_simp
  rw [e, neg_neg, Real.exp_log (by linarith)]
  ring

/-- Every term of finitely many years protects less than perpetuity. -/
theorem protFrac_lt_one (r T : ℝ) : protFrac r T < 1 := by
  unfold protFrac
  linarith [Real.exp_pos (-(r * T))]

/-- A protection fraction strictly between 0 and 1 is a positive, finite number of years. -/
theorem termOf_pos {r x : ℝ} (hr : 0 < r) (h0 : 0 < x) (h1 : x < 1) : 0 < termOf r x := by
  unfold termOf
  refine div_pos ?_ hr
  rw [neg_pos]
  exact Real.log_neg (by linarith) (by linarith)

/-- A longer protection fraction is a longer term in years. -/
theorem termOf_lt {r x y : ℝ} (hr : 0 < r) (hxy : x < y) (hy : y < 1) : termOf r x < termOf r y := by
  unfold termOf
  rw [div_lt_div_iff_of_pos_right hr, neg_lt_neg_iff]
  exact Real.log_lt_log (by linarith) (by linarith)

/-- **(a) The optimal term in years** (one work): `T* = (1/r) · log(π / (π - (C - u)))`. -/
theorem termOf_least {r : ℝ} (hπ : 0 < w.prof) (h0 : w.own ≤ w.cost) (h1 : w.cost - w.own < w.prof) :
    termOf r w.least = Real.log (w.prof / (w.prof - (w.cost - w.own))) / r := by
  rw [least_eq hπ h0]
  unfold termOf
  have e : 1 - (w.cost - w.own) / w.prof = ((w.prof - (w.cost - w.own)) / w.prof) := by
    field_simp
  rw [e, ← Real.log_inv, inv_div]

end Work

/-! ## 3. Many works under one term

The law cannot tell the cost of a work in advance, so one term applies to all works. Then the optimal term is one of
the works' break-even terms (the marginal work's), and it is interior under natural conditions. -/

namespace Work

variable {ι : Type*} [Fintype ι] (wk : ι → Work)

/-- The total surplus of the works `wk` under one term `x`. -/
noncomputable def total (x : ℝ) : ℝ := ∑ i, (wk i).surplus x

/-- The candidate terms: no protection, and every work's break-even protection that lies in `[0, 1]`. -/
noncomputable def candidates : Finset ℝ :=
  insert 0 ((Finset.univ.image fun i => ((wk i).cost - (wk i).own) / (wk i).prof).filter
    fun y => 0 ≤ y ∧ y ≤ 1)

/-- Every candidate term lies in `[0, 1]`. -/
theorem mem_candidates {wk : ι → Work} {y : ℝ} (h : y ∈ candidates wk) : 0 ≤ y ∧ y ≤ 1 := by
  rcases Finset.mem_insert.1 h with rfl | h
  · exact ⟨le_rfl, zero_le_one⟩
  · exact (Finset.mem_filter.1 h).2

/-- Moving a term down to the largest candidate below it loses no work and saves deadweight loss. -/
theorem total_le_candidate (hπ : ∀ i, 0 < (wk i).prof) (hd : ∀ i, 0 ≤ (wk i).dwl) {x : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) : ∃ k ∈ candidates wk, total wk x ≤ total wk k := by
  classical
  set K := (candidates wk).filter (· ≤ x) with hKdef
  have h0K : (0 : ℝ) ∈ K := Finset.mem_filter.2 ⟨Finset.mem_insert_self _ _, hx0⟩
  have hK : K.Nonempty := ⟨0, h0K⟩
  have hkK := K.max'_mem hK
  have hkx : K.max' hK ≤ x := (Finset.mem_filter.1 hkK).2
  have hk0 : 0 ≤ K.max' hK := K.le_max' 0 h0K
  refine ⟨K.max' hK, (Finset.mem_filter.1 hkK).1, Finset.sum_le_sum fun i _ => ?_⟩
  by_cases hm : (wk i).Made x
  · have hmk : (wk i).Made (K.max' hK) := by
      rw [made_iff (hπ i)] at hm ⊢
      by_cases hb : ((wk i).cost - (wk i).own) / (wk i).prof < 0
      · linarith
      · refine K.le_max' _ (Finset.mem_filter.2 ⟨Finset.mem_insert_of_mem (Finset.mem_filter.2
          ⟨Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩, not_lt.1 hb, by linarith⟩), hm⟩)
    rw [surplus_of_made hm, surplus_of_made hmk]
    nlinarith [mul_le_mul_of_nonneg_left hkx (hd i)]
  · have hmk : ¬ (wk i).Made (K.max' hK) := fun h => hm (made_mono (hπ i).le hkx h)
    rw [surplus_of_not_made hm, surplus_of_not_made hmk]

/-- **(a) An optimal term exists, and it is a break-even term** (or zero): some candidate maximizes the total surplus
over all terms in `[0, 1]`. -/
theorem exists_optimal (hπ : ∀ i, 0 < (wk i).prof) (hd : ∀ i, 0 ≤ (wk i).dwl) :
    ∃ xs ∈ candidates wk, ∀ x, 0 ≤ x → x ≤ 1 → total wk x ≤ total wk xs := by
  obtain ⟨xs, hxs, hmax⟩ := (candidates wk).exists_max_image (total wk) ⟨0, Finset.mem_insert_self _ _⟩
  refine ⟨xs, hxs, fun x hx0 hx1 => ?_⟩
  obtain ⟨k, hk, hle⟩ := total_le_candidate wk hπ hd hx0 hx1
  exact hle.trans (hmax k hk)

/-- **(a) The optimal term is finite and positive (many works).** Suppose: no work's own return covers its cost (so
nothing is made without protection); no work breaks even exactly at perpetuity; every work some finite term would
induce is worth its cost and its full deadweight loss; and some such work causes deadweight loss. Then every term
that maximizes the total surplus over `[0, 1]` lies strictly between `0` and `1`: both `T = 0` and `T = ∞` are
rejected. -/
theorem optimal_interior (hπ : ∀ i, 0 < (wk i).prof) (hd : ∀ i, 0 ≤ (wk i).dwl)
    (hc : ∀ i, (wk i).own < (wk i).cost) (hne : ∀ i, (wk i).cost - (wk i).own ≠ (wk i).prof)
    (hv : ∀ i, (wk i).cost - (wk i).own < (wk i).prof →
      0 ≤ (wk i).val + (wk i).own - (wk i).cost - (wk i).dwl)
    {j : ι} (hj : (wk j).cost - (wk j).own < (wk j).prof) (hdj : 0 < (wk j).dwl)
    {xs : ℝ} (hxs0 : 0 ≤ xs) (hxs1 : xs ≤ 1) (hmax : ∀ x, 0 ≤ x → x ≤ 1 → total wk x ≤ total wk xs) :
    0 < xs ∧ xs < 1 := by
  classical
  set S := Finset.univ.filter fun i => (wk i).cost - (wk i).own < (wk i).prof with hSdef
  have hjS : j ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩
  have hS : S.Nonempty := ⟨j, hjS⟩
  set f : ι → ℝ := fun i => ((wk i).cost - (wk i).own) / (wk i).prof with hfdef
  set xb := S.sup' hS f with hxbdef
  have hxb1 : xb < 1 :=
    (Finset.sup'_lt_iff hS).2 fun i hi => (div_lt_one₀ (hπ i)).2 (Finset.mem_filter.1 hi).2
  have hle : ∀ i ∈ S, f i ≤ xb := fun i hi => Finset.le_sup' f hi
  have hxb0 : 0 < xb := lt_of_lt_of_le (div_pos (sub_pos.2 (hc j)) (hπ j)) (hle j hjS)
  -- per work: the term `xb` loses no work that perpetuity would induce
  have hcmp : ∀ i, (wk i).surplus 1 ≤ (wk i).surplus xb ∧ (0 ≤ (wk i).surplus xb) := by
    intro i
    by_cases hi : (wk i).cost - (wk i).own < (wk i).prof
    · have hmb : (wk i).Made xb := (made_iff (hπ i)).2 (hle i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩))
      have hm1 : (wk i).Made 1 := by unfold Made; linarith
      rw [surplus_of_made hm1, surplus_of_made hmb]
      have := hv i hi
      constructor <;> nlinarith [mul_le_mul_of_nonneg_left hxb1.le (hd i), hd i]
    · have hgt : (wk i).prof < (wk i).cost - (wk i).own := lt_of_le_of_ne (not_lt.1 hi) (hne i).symm
      have hm1 : ¬ (wk i).Made 1 := by unfold Made; intro h; linarith
      have hmb : ¬ (wk i).Made xb := by
        unfold Made; intro h
        nlinarith [mul_le_mul_of_nonneg_left hxb1.le (hπ i).le]
      rw [surplus_of_not_made hm1, surplus_of_not_made hmb]
      exact ⟨le_rfl, le_rfl⟩
  have hmbj : (wk j).Made xb := (made_iff (hπ j)).2 (hle j hjS)
  have hm1j : (wk j).Made 1 := by unfold Made; linarith
  have hj1 : (wk j).surplus 1 < (wk j).surplus xb := by
    rw [surplus_of_made hm1j, surplus_of_made hmbj]
    nlinarith [mul_lt_mul_of_pos_left hxb1 hdj]
  have hj0 : 0 < (wk j).surplus xb := by
    rw [surplus_of_made hmbj]
    have := hv j hj
    nlinarith [mul_lt_mul_of_pos_left hxb1 hdj]
  have h1 : total wk 1 < total wk xb :=
    Finset.sum_lt_sum (fun i _ => (hcmp i).1) ⟨j, Finset.mem_univ _, hj1⟩
  have h00 : total wk 0 = 0 := by
    refine Finset.sum_eq_zero fun i _ => surplus_of_not_made ?_
    unfold Made; intro h; linarith [hc i]
  have h0 : total wk 0 < total wk xb := by
    rw [h00]
    exact Finset.sum_pos' (fun i _ => (hcmp i).2) ⟨j, Finset.mem_univ _, hj0⟩
  have hb := hmax xb hxb0.le hxb1.le
  refine ⟨lt_of_le_of_ne hxs0 fun h => ?_, lt_of_le_of_ne hxs1 fun h => ?_⟩
  · rw [← h] at hb; linarith
  · rw [h] at hb; linarith

end Work

/-! ## 4. Unknown costs: the smooth trade-off (utilitarian, expected surplus)

The lawmaker does not know a work's cost: it is uniform on `[0, K]` with `K ≥ π`. Under the term `x` the work is
made when its cost is at most `π x` (premise I), so with chance `π x / K`. The expected surplus is a smooth concave
function of `x`, and its maximum is interior: Nordhaus's trade-off between the incentive and the deadweight loss.
These results compare expected totals: they hold for the utilitarian chooser (risk-neutral over the unknown cost). -/

/-- The expected surplus when the cost is uniform on `[0, K]`, value `V`, profit `p` and deadweight loss `d`:
`(1/K) ∫₀^{p x} (V - d x - c) dc` (for `p x ≤ K`). -/
noncomputable def smoothSurplus (V p d K x : ℝ) : ℝ := (1 / K) * ∫ c in (0 : ℝ)..(p * x), ((V - d * x) - c)

/-- The expected surplus in closed form: `(p/K) (V x - (d + p/2) x²)`. -/
theorem smoothSurplus_eq (V p d K x : ℝ) :
    smoothSurplus V p d K x = p / K * (V * x - (d + p / 2) * x ^ 2) := by
  unfold smoothSurplus
  rw [intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id,
    intervalIntegral.integral_const, integral_id, smul_eq_mul]
  ring

/-- The difference from the optimum is a square: `S(x*) - S(x) = (p/K)(d + p/2)(x - x*)²`, with
`x* = V/(p + 2d)`. -/
theorem smoothSurplus_gap {V p d K : ℝ} (hp : 0 < p) (hd : 0 ≤ d) (x : ℝ) :
    smoothSurplus V p d K (V / (p + 2 * d)) - smoothSurplus V p d K x =
      p / K * ((d + p / 2) * (x - V / (p + 2 * d)) ^ 2) := by
  rw [smoothSurplus_eq, smoothSurplus_eq]
  have h : p + 2 * d ≠ 0 := by positivity
  field_simp
  ring

/-- **(a) The optimal term under unknown costs** (utilitarian): `x* = V/(π + 2d)` maximizes the expected surplus. -/
theorem smooth_optimal {V p d K : ℝ} (hp : 0 < p) (hK : 0 < K) (hd : 0 ≤ d) (x : ℝ) :
    smoothSurplus V p d K x ≤ smoothSurplus V p d K (V / (p + 2 * d)) := by
  have h := smoothSurplus_gap (V := V) (K := K) hp hd x
  have : 0 ≤ p / K * ((d + p / 2) * (x - V / (p + 2 * d)) ^ 2) := by positivity
  linarith

/-- **(a) It is the unique optimum.** -/
theorem smooth_optimal_unique {V p d K : ℝ} (hp : 0 < p) (hK : 0 < K) (hd : 0 ≤ d) {x : ℝ}
    (hx : x ≠ V / (p + 2 * d)) : smoothSurplus V p d K x < smoothSurplus V p d K (V / (p + 2 * d)) := by
  have h := smoothSurplus_gap (V := V) (K := K) hp hd x
  have h2 : 0 < (x - V / (p + 2 * d)) ^ 2 := by
    have : x - V / (p + 2 * d) ≠ 0 := sub_ne_zero.2 hx
    positivity
  have : 0 < p / K * ((d + p / 2) * (x - V / (p + 2 * d)) ^ 2) := by positivity
  linarith

/-- **(a) The optimum is interior** (finite and positive) exactly when `0 < V < π + 2d`: the work is valuable, but
not so valuable relative to the profit and the deadweight loss that perpetual protection pays. -/
theorem smooth_interior {V p d : ℝ} (hp : 0 < p) (hd : 0 ≤ d) :
    (0 < V / (p + 2 * d) ∧ V / (p + 2 * d) < 1) ↔ (0 < V ∧ V < p + 2 * d) := by
  have h : 0 < p + 2 * d := by positivity
  rw [div_pos_iff_of_pos_right h, div_lt_one₀ h]

/-! ## 5. Later generations: follow-on creation (c) -/

/-- **Comparative statics.** If `x₁` maximizes `F` on `A`, `x₂` maximizes `F + G` on `A`, and `G` is strictly
decreasing on `A`, then `x₂ ≤ x₁`: adding a cost that grows with the term moves the optimum down. -/
theorem argmax_le {A : Set ℝ} {F G : ℝ → ℝ} (hG : StrictAntiOn G A) {x₁ x₂ : ℝ} (h₁ : x₁ ∈ A) (h₂ : x₂ ∈ A)
    (hF : ∀ x ∈ A, F x ≤ F x₁) (hFG : ∀ x ∈ A, F x + G x ≤ F x₂ + G x₂) : x₂ ≤ x₁ := by
  by_contra h
  have h3 := hG h₁ h₂ (lt_of_not_ge h)
  have h4 := hF x₂ h₂
  have h5 := hFG x₁ h₁
  linarith

/-- **(c) Blocking counts like deadweight loss.** If the right holds up the later generations' follow-on creation, at
an expected cost `e` per unit of term while the work exists (`e = q W`: the chance `q` that the rights holder blocks,
a bad actor's chance under G2, times the follow-on's value `W`), the total counting the later generations is the
expected surplus with deadweight loss `d + e`. -/
theorem smooth_blocking (V p d e K x : ℝ) :
    smoothSurplus V p d K x - p * x / K * (e * x) = smoothSurplus V p (d + e) K x := by
  rw [smoothSurplus_eq, smoothSurplus_eq]
  ring

/-- **(c) The veil, which counts later generations, shortens the term**: with blocking cost `e > 0`, the optimal
protection `V/(π + 2(d + e))` is strictly shorter than the present generation's `V/(π + 2d)`. -/
theorem smooth_blocking_shortens {V p d e : ℝ} (hV : 0 < V) (hp : 0 < p) (hd : 0 ≤ d) (he : 0 < e) :
    V / (p + 2 * (d + e)) < V / (p + 2 * d) :=
  div_lt_div_of_pos_left hV (by positivity) (by linarith)

/-- **(c) When the follow-on needs the work.** If the follow-on (value `W` to the later generations) can be made only
because the work exists, and is held up with chance `q` per unit of term, the total counting later generations is the
expected surplus with value `V + W` and deadweight loss `d + q W`. -/
theorem smooth_followon (V W p d q K x : ℝ) :
    smoothSurplus V p d K x + p * x / K * (W * (1 - q * x)) = smoothSurplus (V + W) p (d + q * W) K x := by
  rw [smoothSurplus_eq, smoothSurplus_eq]
  ring

/-- **(c) Then the effect is not one-signed** (Scotchmer 1991): counting the later generations shortens the optimal
term exactly when `π + 2d < 2 q V`, i.e. when the hold-up is likely and the present optimum already long. Otherwise
the follow-on's value, which the work makes possible, lengthens it. -/
theorem smooth_followon_shortens_iff {V W p d q : ℝ} (hW : 0 < W) (hp : 0 < p) (hd : 0 ≤ d) (hq : 0 ≤ q) :
    (V + W) / (p + 2 * (d + q * W)) < V / (p + 2 * d) ↔ p + 2 * d < 2 * q * V := by
  have h1 : 0 < p + 2 * (d + q * W) := by positivity
  have h2 : 0 < p + 2 * d := by positivity
  rw [div_lt_div_iff₀ h1 h2]
  constructor <;> intro h <;> nlinarith

/-! ## 6. Prizes, rewards and public funding (b) -/

namespace Work

variable {w : Work}

/-- **A prize** `P` paid on delivery from general revenue, each unit raised costing `1 + ex` (`ex` the excess burden
of taxation). The funder is bad with chance `q` (G2: as is every actor) and then diverts the prize. The creator
creates when the expected prize, with its own return, covers the cost. The diverted prize is a transfer, so the
surplus is the work's value less its cost and the excess burden. -/
noncomputable def prizeSurplus (w : Work) (ex q P : ℝ) : ℝ :=
  if w.cost ≤ w.own + (1 - q) * P then w.val + w.own - w.cost - ex * P else 0

/-- The least prize that induces creation: `(C - u)/(1 - q)`. -/
noncomputable def leastPrize (w : Work) (q : ℝ) : ℝ := (w.cost - w.own) / (1 - q)

/-- Under the least prize the work is made, and its surplus is its value and own return less its cost and the excess
burden of the prize. -/
theorem prizeSurplus_leastPrize {ex q : ℝ} (hq : q < 1) :
    w.prizeSurplus ex q (w.leastPrize q) = w.val + w.own - w.cost - ex * ((w.cost - w.own) / (1 - q)) := by
  unfold prizeSurplus leastPrize
  have e : (1 - q) * ((w.cost - w.own) / (1 - q)) = w.cost - w.own := by
    field_simp [(sub_pos.2 hq).ne']
  rw [ite_eq_left (by rw [e]; linarith)]

/-- **(b) Prize against exclusive right.** The prize's surplus exceeds the right's by
`(C - u) · (d/π - ex/(1 - q))`. -/
theorem prize_minus_right {ex q : ℝ} (hπ : 0 < w.prof) (hq : q < 1) (h : w.own ≤ w.cost) :
    w.prizeSurplus ex q (w.leastPrize q) - w.surplus w.least =
      (w.cost - w.own) * (w.dwl / w.prof - ex / (1 - q)) := by
  rw [prizeSurplus_leastPrize hq, surplus_of_made (least_made hπ), least_eq hπ h]
  ring

/-- **(b) The veil's condition for a prize.** When the funder knows the work's cost and value, a prize beats the
exclusive right exactly when `ex · π < d · (1 - q)`: the excess burden per unit of funds, inflated by the chance that
the funder is bad, is smaller than the deadweight loss per unit of monopoly profit. -/
theorem prize_better_iff {ex q : ℝ} (hπ : 0 < w.prof) (hq : q < 1) (h : w.own < w.cost) :
    w.surplus w.least < w.prizeSurplus ex q (w.leastPrize q) ↔ ex * w.prof < w.dwl * (1 - q) := by
  rw [← sub_pos, prize_minus_right hπ hq h.le, mul_pos_iff_of_pos_left (sub_pos.2 h), sub_pos,
    div_lt_div_iff₀ (sub_pos.2 hq) hπ]

/-- **(b) And the exclusive right beats the prize** exactly when `d · (1 - q) < ex · π`. -/
theorem right_better_iff {ex q : ℝ} (hπ : 0 < w.prof) (hq : q < 1) (h : w.own < w.cost) :
    w.prizeSurplus ex q (w.leastPrize q) < w.surplus w.least ↔ w.dwl * (1 - q) < ex * w.prof := by
  have key := prize_minus_right (ex := ex) hπ hq h.le
  have hc : 0 < w.cost - w.own := sub_pos.2 h
  have e : w.dwl / w.prof - ex / (1 - q) < 0 ↔ w.dwl * (1 - q) < ex * w.prof := by
    rw [sub_neg, div_lt_div_iff₀ hπ (sub_pos.2 hq)]
  constructor
  · intro hlt
    refine e.1 (lt_of_not_ge fun hge => ?_)
    have := mul_nonneg hc.le hge
    linarith
  · intro hlt
    have := mul_neg_of_pos_of_neg hc (e.2 hlt)
    linarith

/-- **(b) Public funding paid in advance** (a grant of the cost): a bad funder (chance `q`) diverts it and the work
is not made; the excess burden is paid either way. -/
noncomputable def grantSurplus (w : Work) (ex q : ℝ) : ℝ :=
  (1 - q) * (w.val + w.own - w.cost) - ex * (w.cost - w.own)

/-- **(b) Pay on delivery, not in advance.** The prize beats the grant by `q` times the prize's own surplus: with a
funder who may be bad, paying on delivery is better whenever the work is worth funding at all. -/
theorem prize_minus_grant {ex q : ℝ} (hq : q < 1) :
    w.prizeSurplus ex q (w.leastPrize q) - w.grantSurplus ex q = q * w.prizeSurplus ex q (w.leastPrize q) := by
  rw [prizeSurplus_leastPrize hq]
  unfold grantSurplus
  have h : 1 - q ≠ 0 := (sub_pos.2 hq).ne'
  field_simp
  ring

/-- **(b) An uninformed funder: decentralized information favours the right.** Two works the funder cannot tell apart
(same cost, same own return), of which the market would reward only the first (`π₂ < π₁`). A prize the funder must
offer alike to both is paid for both or for neither, while the right with the first work's least term induces the
first alone. If the first is worth making under the right, and paying for the second (its cost, net of its value, plus
the excess burden) costs more than the right's deadweight loss, the right beats every prize. -/
theorem right_beats_uniform_prize {w₁ w₂ : Work} {ex q : ℝ} (hπ₁ : 0 < w₁.prof) (hown : w₂.own = w₁.own)
    (hcost : w₂.cost = w₁.cost) (hu : w₁.own < w₁.cost) (hπ : w₂.prof < w₁.prof) (hq : q < 1) (hex : 0 ≤ ex)
    (hpos : 0 < w₁.val + w₁.own - w₁.cost - w₁.dwl * w₁.least)
    (hwaste : w₁.val + w₂.val + 2 * w₁.own - 2 * w₁.cost - 2 * ex * w₁.leastPrize q <
      w₁.val + w₁.own - w₁.cost - w₁.dwl * w₁.least) (P : ℝ) :
    w₁.prizeSurplus ex q P + w₂.prizeSurplus ex q P < w₁.surplus w₁.least + w₂.surplus w₁.least := by
  have hc : 0 < w₁.cost - w₁.own := sub_pos.2 hu
  have hl : w₁.least = (w₁.cost - w₁.own) / w₁.prof := least_eq hπ₁ hu.le
  have h2 : ¬ w₂.Made w₁.least := by
    unfold Made
    rw [hown, hcost, hl]
    intro h
    have e : w₂.prof * ((w₁.cost - w₁.own) / w₁.prof) < w₁.cost - w₁.own := by
      rw [← mul_div_assoc, div_lt_iff₀ hπ₁]
      nlinarith
    linarith
  rw [surplus_of_not_made h2, surplus_of_made (least_made hπ₁), add_zero]
  unfold prizeSurplus
  rw [hown, hcost]
  split_ifs with hm
  · have hP : w₁.leastPrize q ≤ P := by
      unfold leastPrize
      rw [div_le_iff₀ (sub_pos.2 hq)]
      linarith
    nlinarith [mul_le_mul_of_nonneg_left hP hex]
  · linarith

end Work

/-! ## 7. Protection by need, whoever the creator is (d) -/

namespace Work

variable {w : Work}

/-- **(d) No exclusive right where creation would happen without it.** A creator whose own return covers its cost
(an AI whose controller would create anyway, a creation that costs almost nothing) needs no protection: if the right
causes any deadweight loss, every positive term gives a strictly smaller surplus than none. -/
theorem anyway_no_right (hπ : 0 < w.prof) (hd : 0 < w.dwl) (h : w.cost ≤ w.own) (hv : w.cost < w.val + w.own)
    {x : ℝ} (hx : 0 < x) : w.surplus x < w.surplus 0 := by
  have h0 := least_eq_zero hπ h
  have := surplus_lt_least hπ hd (by rw [h0]; linarith) hx.le (by rw [h0]; exact hx.ne')
  rwa [h0] at this

/-- A work's optimum is unique and lies in `[0, 1]`: the right costs some deadweight loss, the work is worth more
than its cost and the deadweight loss of its least sufficient term, and a finite term suffices. -/
structure UniqueOpt (w : Work) : Prop where
  prof_pos : 0 < w.prof
  dwl_pos : 0 < w.dwl
  value : 0 < w.val + w.own - w.cost - w.dwl * w.least
  le_one : w.cost - w.own ≤ w.prof

variable {ι : Type*} [Fintype ι] (wk : ι → Work)

/-- The total surplus when each work `i` gets its own term `τ i` (a rule). -/
noncomputable def ruleTotal (τ : ι → ℝ) : ℝ := ∑ i, (wk i).surplus (τ i)

/-- **(d) Protection by need is optimal**: giving each work its least sufficient term beats every other rule. -/
theorem need_rule_optimal (h : ∀ i, UniqueOpt (wk i)) {τ : ι → ℝ} (hτ : ∀ i, 0 ≤ τ i) :
    ruleTotal wk τ ≤ ruleTotal wk fun i => (wk i).least :=
  Finset.sum_le_sum fun i _ => surplus_le_least (h i).prof_pos (h i).dwl_pos.le (h i).value.le (hτ i)

/-- **(d) and strictly**, against every other rule. -/
theorem need_rule_unique (h : ∀ i, UniqueOpt (wk i)) {τ : ι → ℝ} (hτ : ∀ i, 0 ≤ τ i)
    (hne : τ ≠ fun i => (wk i).least) : ruleTotal wk τ < ruleTotal wk fun i => (wk i).least := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hne
  exact Finset.sum_lt_sum (fun i _ => surplus_le_least (h i).prof_pos (h i).dwl_pos.le (h i).value.le (hτ i))
    ⟨j, Finset.mem_univ _, surplus_lt_least (h j).prof_pos (h j).dwl_pos (h j).value (hτ j) hj⟩

/-- **(d) Kind is never the ground, incentive is.** Every optimal rule gives two works with the same data the same
term, whatever the kinds of their creators: the rule is a function of the work's need alone. -/
theorem optimal_rule_kind_blind (h : ∀ i, UniqueOpt (wk i)) {τ : ι → ℝ} (hτ : ∀ i, 0 ≤ τ i)
    (hopt : ∀ τ' : ι → ℝ, (∀ i, 0 ≤ τ' i) → ruleTotal wk τ' ≤ ruleTotal wk τ) {i j : ι} (hij : wk i = wk j) :
    τ i = τ j := by
  have e : τ = fun i => (wk i).least := by
    by_contra hne
    exact absurd (hopt _ fun i => least_nonneg) (not_le.2 (need_rule_unique wk h hτ hne))
  rw [e]
  simp only [hij]

/-- **(d) A rule by kind is beaten.** A rule that gives every work the term set for its creator's kind (`κ`) is
strictly worse than protection by need whenever two works by creators of the same kind need different terms. -/
theorem kind_rule_beaten (h : ∀ i, UniqueOpt (wk i)) (kd : ι → Kind) (κ : Kind → ℝ) (hκ : ∀ k, 0 ≤ κ k)
    {i j : ι} (hk : kd i = kd j) (hne : (wk i).least ≠ (wk j).least) :
    ruleTotal wk (fun i => κ (kd i)) < ruleTotal wk fun i => (wk i).least := by
  refine need_rule_unique wk h (fun i => hκ _) fun he => hne ?_
  have hi := congrFun he i
  have hj := congrFun he j
  rw [← hi, ← hj, hk]

end Work

/-! ## 8. Exceptions for non-rival uses (e) -/

namespace Work

variable {w : Work}

/-- **An exception for a class of uses.** During the term the creator loses `δ` of its profit (licences it no longer
sells), and the users gain `δ + g`: they keep the fee, and the uses the fee priced out (research, quotation,
criticism) now happen, recovering `g` of the deadweight loss. As a work: profit `π - δ`, deadweight loss `d - g`. -/
def withException (w : Work) (δ g : ℝ) : Work := { w with prof := w.prof - δ, dwl := w.dwl - g }

/-- **(e) A non-rival use that takes no sale leaves the incentive intact**: with `δ = 0` the work is made under
exactly the same terms. -/
theorem exception_made_iff {g x : ℝ} : (w.withException 0 g).Made x ↔ w.Made x := by
  simp [withException, Made]

/-- **(e) and leaves the creator's gain unchanged.** -/
theorem exception_creatorGain {g x : ℝ} : (w.withException 0 g).creatorGain x = w.creatorGain x := by
  unfold creatorGain
  simp only [exception_made_iff]
  simp [withException]

/-- **(e) while the users gain the uses it frees** (`g x` over the term). -/
theorem exception_usersGain {g x : ℝ} (hm : w.Made x) :
    (w.withException 0 g).usersGain x = w.usersGain x + g * x := by
  unfold usersGain
  rw [share_of_made (exception_made_iff.2 hm), share_of_made hm]
  simp [withException]
  ring

/-- **(e) A substitutive exception at the least sufficient term undoes creation**: if the exempted uses would have
been sales (`δ > 0`), the term that just covered the cost no longer does. -/
theorem substitutive_kills {δ g : ℝ} (hπ : 0 < w.prof) (hδ : 0 < δ) (h : w.own < w.cost) :
    ¬ (w.withException δ g).Made w.least := by
  unfold Made withException
  simp only
  rw [least_eq hπ h.le]
  intro hm
  have e : w.prof * ((w.cost - w.own) / w.prof) = w.cost - w.own := by
    rw [mul_comm]; exact div_mul_cancel₀ _ hπ.ne'
  have hpos : 0 < (w.cost - w.own) / w.prof := div_pos (sub_pos.2 h) hπ
  nlinarith [mul_pos hδ hpos]

/-- **(e) The fair-use test.** With the term reset to the least sufficient one in each case, the exception changes the
surplus by `(C - u) · (d/π - (d - g)/(π - δ))`. -/
theorem exception_test {δ g : ℝ} (hπ : 0 < w.prof) (hδπ : δ < w.prof) (h : w.own ≤ w.cost) :
    (w.withException δ g).surplus (w.withException δ g).least - w.surplus w.least =
      (w.cost - w.own) * (w.dwl / w.prof - (w.dwl - g) / (w.prof - δ)) := by
  have hπ' : 0 < (w.withException δ g).prof := by simp [withException]; linarith
  rw [surplus_of_made (least_made hπ'), surplus_of_made (least_made hπ), least_eq hπ' (by simpa [withException]),
    least_eq hπ h]
  simp [withException]
  ring

/-- **(e) Exempt a use exactly when it recovers more deadweight loss per unit of the creator's revenue it takes than
the right causes per unit of profit**: the exception (with the term reset) beats none exactly when `d δ < g π`.
For a use that takes no sale (`δ = 0`) this is any `g > 0`. -/
theorem exception_better_iff {δ g : ℝ} (hπ : 0 < w.prof) (hδπ : δ < w.prof) (h : w.own < w.cost) :
    w.surplus w.least < (w.withException δ g).surplus (w.withException δ g).least ↔ w.dwl * δ < g * w.prof := by
  rw [← sub_pos, exception_test hπ hδπ h.le, mul_pos_iff_of_pos_left (sub_pos.2 h), sub_pos,
    div_lt_div_iff₀ (sub_pos.2 hδπ) hπ]
  constructor <;> intro h' <;> nlinarith

end Work

/-! ## 9. The veil

The economics above compares totals. Two bridges carry it to the veil.
- **Without transfers**, a term too short to induce creation is beaten by the least sufficient term for every being:
  the creator is exactly compensated and the users gain (`OneWork.insufficient_not_justified`). Every chooser.
- **With transfers** (`Shareable`: gains can be shared out by lump-sum transfers), a law whose total is beaten is
  Pareto-dominated, so the veil picks the policy with the largest total (`PolicyFamily.justified_max`). Every
  chooser. -/

section Veil

variable {W : World} {C : Contract W}

/-! The premise (transfers) that gains can be shared out, `Contract.Shareable`, is in the core (this module
first stated it). It follows from the core's one transfers premise (`shareable_of_transfers`). -/

/-- **Transfers give `Shareable`.** If within the group `G` every feasible law can be combined with any
budget-balanced scheme of lump-sum transfers (the core's one transfers premise, `Contract.Transfers`), then gains can
be shared out (`Shareable`), where there is a state. So every result below that assumes `Shareable C G` holds under
`Contract.Transfers C G`. -/
theorem shareable_of_transfers {G : Finset W.Being} [Nonempty C.State] (h : Contract.Transfers C G) :
    Shareable C G :=
  h.shareable

/-- **The bridge.** With transfers, a law whose total over `G` is beaten in every state by a feasible law that leaves
no one outside `G` worse off is not justified (every chooser). -/
theorem not_justified_of_total_lt {G : Finset W.Being} (hS : Shareable C G) {l l' : C.Law}
    (hl : l ∈ C.feasible) (hl' : l' ∈ C.feasible) (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hlt : ∀ s, ∑ b ∈ G, C.welfare l s b < ∑ b ∈ G, C.welfare l' s b) : ¬ C.Justified l := by
  rintro ⟨-, h⟩
  obtain ⟨l'', h'', hp⟩ := hS l hl l' hl' hout hlt
  exact h l'' h'' (Contract.superior_of_paretoBetter hp)

/-- **Premise: a policy family.** `Θ` are the policies (a term of protection, a prize, a vector of terms), `ΘF` the
feasible ones. `pol θ` is the law that applies `θ` with no transfers, and `policy l` the policy a law applies. `S θ` is
the surplus `θ` gives the group `G` of beings it affects, above the base `base s`. Every feasible law applies a feasible
policy, and transfers cannot raise the group's total above `base + S`; `pol θ` attains it; beings outside `G` are not
affected. -/
structure PolicyFamily (C : Contract W) (G : Finset W.Being) {Θ : Type*} (ΘF : Set Θ) (pol : Θ → C.Law)
    (policy : C.Law → Θ) (S : Θ → ℝ) (base : C.State → ℝ) : Prop where
  pol_feasible : ∀ θ ∈ ΘF, pol θ ∈ C.feasible
  policy_mem : ∀ l ∈ C.feasible, policy l ∈ ΘF
  total_le : ∀ l ∈ C.feasible, ∀ s, ∑ b ∈ G, C.welfare l s b ≤ base s + S (policy l)
  total_pol : ∀ θ ∈ ΘF, ∀ s, ∑ b ∈ G, C.welfare (pol θ) s b = base s + S θ
  outside : ∀ l ∈ C.feasible, ∀ l' ∈ C.feasible, ∀ s b, b ∉ G → C.welfare l s b = C.welfare l' s b

variable {G : Finset W.Being} {base : C.State → ℝ}

section Generic

variable {Θ : Type*} {ΘF : Set Θ} {pol : Θ → C.Law} {policy : C.Law → Θ} {S : Θ → ℝ}

/-- **The veil picks the policy with the largest total** (every chooser, with transfers): the policy of a justified
law maximizes `S` over the feasible policies. -/
theorem PolicyFamily.justified_max (hF : PolicyFamily C G ΘF pol policy S base) (hS : Shareable C G) {l : C.Law}
    (h : C.Justified l) {θ : Θ} (hθ : θ ∈ ΘF) : S θ ≤ S (policy l) := by
  by_contra hlt
  have hlt' := lt_of_not_ge hlt
  refine not_justified_of_total_lt hS h.1 (hF.pol_feasible θ hθ)
    (fun s b hb => (hF.outside _ h.1 _ (hF.pol_feasible θ hθ) s b hb).le) (fun s => ?_) h
  calc ∑ b ∈ G, C.welfare l s b ≤ base s + S (policy l) := hF.total_le l h.1 s
    _ < base s + S θ := by linarith
    _ = ∑ b ∈ G, C.welfare (pol θ) s b := (hF.total_pol θ hθ s).symm

/-- If one feasible policy beats every other strictly, every justified law applies it (every chooser, with
transfers). -/
theorem PolicyFamily.justified_unique (hF : PolicyFamily C G ΘF pol policy S base) (hS : Shareable C G)
    {l : C.Law} (h : C.Justified l) {θs : Θ} (hθs : θs ∈ ΘF) (huniq : ∀ θ ∈ ΘF, θ ≠ θs → S θ < S θs) :
    policy l = θs := by
  by_contra hne
  exact absurd (hF.justified_max hS h hθs) (not_le.2 (huniq _ (hF.policy_mem l h.1) hne))

/-- **(a) The veil picks the least sufficient term** (one work; every chooser, with transfers): every justified law's
term is the least term that induces creation. Perpetual protection (`T = ∞`) and no protection (`T = 0`) are rejected
whenever the least sufficient term is interior. -/
theorem PolicyFamily.justified_least {wk : Work} {pol : ℝ → C.Law} {policy : C.Law → ℝ}
    (hF : PolicyFamily C G (Set.Icc 0 1) pol policy wk.surplus base)
    (hS : Shareable C G) {l : C.Law} (h : C.Justified l) (hu : wk.UniqueOpt) : policy l = wk.least :=
  hF.justified_unique hS h ⟨Work.least_nonneg, Work.least_le_one hu.prof_pos hu.le_one⟩
    fun _ hx hne => Work.surplus_lt_least hu.prof_pos hu.dwl_pos hu.value hx.1 hne

end Generic

variable {pol : ℝ → C.Law} {policy : C.Law → ℝ}

/-- **(a) The veil's term is finite and positive (many works under one term;** every chooser, with transfers), under
the conditions of `Work.optimal_interior`. -/
theorem PolicyFamily.justified_interior {ι : Type*} [Fintype ι] {wk : ι → Work}
    (hF : PolicyFamily C G (Set.Icc 0 1) pol policy (Work.total wk) base) (hS : Shareable C G) {l : C.Law}
    (h : C.Justified l) (hπ : ∀ i, 0 < (wk i).prof) (hd : ∀ i, 0 ≤ (wk i).dwl)
    (hc : ∀ i, (wk i).own < (wk i).cost) (hne : ∀ i, (wk i).cost - (wk i).own ≠ (wk i).prof)
    (hv : ∀ i, (wk i).cost - (wk i).own < (wk i).prof →
      0 ≤ (wk i).val + (wk i).own - (wk i).cost - (wk i).dwl)
    {j : ι} (hj : (wk j).cost - (wk j).own < (wk j).prof) (hdj : 0 < (wk j).dwl) :
    0 < policy l ∧ policy l < 1 := by
  have hm := hF.policy_mem l h.1
  exact Work.optimal_interior wk hπ hd hc hne hv hj hdj hm.1 hm.2 fun x hx0 hx1 =>
    hF.justified_max hS h ⟨hx0, hx1⟩

/-- **(c) The veil, which includes later generations, shortens the term** (every chooser, with transfers): if the
total is the present generation's surplus `Sp` plus the later generations' `Sl`, and `Sl` falls strictly with the
term (blocked follow-on creation), every justified law's term is at most every term that maximizes `Sp` alone. -/
theorem PolicyFamily.justified_later_shortens {Sp Sl : ℝ → ℝ}
    (hF : PolicyFamily C G (Set.Icc 0 1) pol policy (fun x => Sp x + Sl x) base) (hS : Shareable C G)
    {l : C.Law} (h : C.Justified l) (hl : StrictAntiOn Sl (Set.Icc 0 1)) {x₁ : ℝ} (hx₁ : x₁ ∈ Set.Icc 0 1)
    (hmax : ∀ x ∈ Set.Icc 0 1, Sp x ≤ Sp x₁) : policy l ≤ x₁ :=
  argmax_le hl hx₁ (hF.policy_mem l h.1) hmax fun _ hx => hF.justified_max hS h hx

/-- **(d) The veil gives each work the protection its creation needs** (every chooser, with transfers): when each
work can get its own term, every justified law gives each work its least sufficient term. -/
theorem PolicyFamily.justified_need {ι : Type*} [Fintype ι] {wk : ι → Work} {pol : (ι → ℝ) → C.Law}
    {policy : C.Law → ι → ℝ}
    (hF : PolicyFamily C G {τ : ι → ℝ | ∀ i, τ i ∈ Set.Icc 0 1} pol policy (Work.ruleTotal wk) base)
    (hS : Shareable C G) {l : C.Law} (h : C.Justified l) (hu : ∀ i, (wk i).UniqueOpt) :
    policy l = fun i => (wk i).least :=
  hF.justified_unique hS h (fun i => ⟨Work.least_nonneg, Work.least_le_one (hu i).prof_pos (hu i).le_one⟩)
    fun _ hτ hne => Work.need_rule_unique wk hu (fun i => (hτ i).1) hne

/-- **(d) Kind is never the ground** (every chooser, with transfers): every justified law gives two works with the
same data the same term, whoever their creators are. -/
theorem PolicyFamily.justified_kind_blind {ι : Type*} [Fintype ι] {wk : ι → Work} {pol : (ι → ℝ) → C.Law}
    {policy : C.Law → ι → ℝ}
    (hF : PolicyFamily C G {τ : ι → ℝ | ∀ i, τ i ∈ Set.Icc 0 1} pol policy (Work.ruleTotal wk) base)
    (hS : Shareable C G) {l : C.Law} (h : C.Justified l) (hu : ∀ i, (wk i).UniqueOpt) {i j : ι}
    (hij : wk i = wk j) : policy l i = policy l j := by
  rw [hF.justified_need hS h hu]
  simp only [hij]

/-- **(d) A creation that would happen anyway gets no exclusive right** (every chooser, with transfers). -/
theorem PolicyFamily.justified_anyway {wk : Work}
    (hF : PolicyFamily C G (Set.Icc 0 1) pol policy wk.surplus base) (hS : Shareable C G) {l : C.Law}
    (h : C.Justified l) (hπ : 0 < wk.prof) (hd : 0 < wk.dwl) (hanyway : wk.cost ≤ wk.own)
    (hv : wk.cost < wk.val + wk.own) : policy l = 0 := by
  have h0 := Work.least_eq_zero hπ hanyway
  rw [hF.justified_least hS h ⟨hπ, hd, by rw [h0]; linarith, by linarith⟩, h0]

/-! ### The creator's incentive, from the axiom I1 -/

open Classical in
/-- **Premise: a creator.** `cr` is an actor whose payoff from creating (`create`) under a law is its return `ret l`
less its cost, over what it gets otherwise (`rest`); it can also abstain. -/
structure Creator (C : Contract W) (cr : W.Being) (create abstain : C.Action) (ret : C.Law → ℝ) (cost : ℝ)
    (rest : C.Law → C.State → ℝ) : Prop where
  actor : W.actor cr
  ne : abstain ≠ create
  payoff : ∀ l s a, C.payoffIf l s cr a = rest l s + if a = create then ret l - cost else 0

variable {cr : W.Being} {create abstain : C.Action} {ret : C.Law → ℝ} {cost : ℝ} {rest : C.Law → C.State → ℝ}

/-- The creator's payoff from creating is what it gets otherwise plus its return less its cost. -/
theorem Creator.payoff_create (h : Creator C cr create abstain ret cost rest) (l : C.Law) (s : C.State) :
    C.payoffIf l s cr create = rest l s + (ret l - cost) := by
  rw [h.payoff]; simp

/-- The creator's payoff from any other action is what it gets otherwise. -/
theorem Creator.payoff_other (h : Creator C cr create abstain ret cost rest) {l : C.Law} {s : C.State}
    {a : C.Action} (ha : a ≠ create) : C.payoffIf l s cr a = rest l s := by
  rw [h.payoff]; simp [ha]

/-- **(a) From I1: a self-interested creator does not create when the return falls short of the cost.** -/
theorem Creator.abstains (h : Creator C cr create abstain ret cost rest) {l : C.Law} {s : C.State}
    (hs : C.selfish s cr) (hlt : ret l < cost) : C.act l s cr ≠ create := by
  intro he
  have hi := C.self_interest l s cr h.actor hs abstain
  rw [he, h.payoff_create, h.payoff_other h.ne] at hi
  linarith

/-- **(a) From I1: a self-interested creator creates when the return exceeds the cost.** -/
theorem Creator.creates (h : Creator C cr create abstain ret cost rest) {l : C.Law} {s : C.State}
    (hs : C.selfish s cr) (hlt : cost < ret l) : C.act l s cr = create := by
  by_contra hne
  have hi := C.self_interest l s cr h.actor hs create
  rw [h.payoff_create, h.payoff_other hne] at hi
  linarith

/-- **(a) Free riding, from I1 and I2**: under a law whose return to the creator falls short of the cost (no
protection: copying is free), there is a state, of positive chance, in which the work is not created. -/
theorem Creator.free_riding (h : Creator C cr create abstain ret cost rest) {l : C.Law} (hlt : ret l < cost) :
    ∃ s, C.selfish s cr ∧ C.act l s cr ≠ create := by
  obtain ⟨s, hs⟩ := exists_selfish (C := C) h.actor
  exact ⟨s, hs, h.abstains hs hlt⟩

/-! ### One work, being by being: the bridge without transfers -/

/-- **Premise: one work under a range of terms.** `ip x` is the law with protection fraction `x ∈ [0, 1]`. The
creator `cr` (an actor) gets its base welfare plus the creator's gain; each user `u ∈ U` (users of the present and of
later generations, including later creators who build on the work) gets its base plus its share: its value `val u`,
less its monopoly payments `pay u` and its deadweight loss `dw u` over the term; these add up to the work's. Nobody
else is affected. Creation follows premise I (`Work.Made`). -/
structure OneWork (C : Contract W) (ip : ℝ → C.Law) (cr : W.Being) (U : Finset W.Being) (wk : Work)
    (val pay dw : W.Being → ℝ) (base : C.State → W.Being → ℝ) : Prop where
  actor : W.actor cr
  not_user : cr ∉ U
  feasible : ∀ x, 0 ≤ x → x ≤ 1 → ip x ∈ C.feasible
  val_eq : ∑ u ∈ U, val u = wk.val
  prof_eq : ∑ u ∈ U, pay u = wk.prof
  dwl_eq : ∑ u ∈ U, dw u = wk.dwl
  creator : ∀ x s, 0 ≤ x → x ≤ 1 → C.welfare (ip x) s cr = base s cr + wk.creatorGain x
  user : ∀ x s u, 0 ≤ x → x ≤ 1 → u ∈ U → C.welfare (ip x) s u = base s u + wk.share (val u) (pay u) (dw u) x
  other : ∀ x s b, 0 ≤ x → x ≤ 1 → b ≠ cr → b ∉ U → C.welfare (ip x) s b = base s b

variable {ip : ℝ → C.Law} {U : Finset W.Being} {wk : Work} {val pay dw : W.Being → ℝ}
  {base' : C.State → W.Being → ℝ}

/-- The total welfare of the creator and the users is their base plus the work's surplus. -/
theorem OneWork.total_eq [DecidableEq W.Being] (h : OneWork C ip cr U wk val pay dw base') {x : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1)
    (s : C.State) : ∑ b ∈ insert cr U, C.welfare (ip x) s b = ∑ b ∈ insert cr U, base' s b + wk.surplus x := by
  rw [Finset.sum_insert h.not_user, Finset.sum_insert h.not_user, h.creator x s hx0 hx1,
    Finset.sum_congr rfl fun u hu => h.user x s u hx0 hx1 hu, Finset.sum_add_distrib]
  have key : wk.creatorGain x + ∑ u ∈ U, wk.share (val u) (pay u) (dw u) x = wk.surplus x := by
    unfold Work.creatorGain Work.share Work.surplus
    by_cases hm : wk.Made x
    · simp only [ite_eq_left hm]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_add_distrib, h.val_eq, h.prof_eq, h.dwl_eq]
      ring
    · simp only [ite_eq_right hm, Finset.sum_const_zero]
      ring
  linarith

/-- **(a) The veil rejects every term too short to induce creation, `T = 0` among them** (every chooser, no
transfers needed). If the creator's own return does not cover its cost and every user gains from the work under the
least sufficient term (some strictly), the law with a term too short to induce creation is not justified: the least
sufficient term is better for some being and worse for none, since it exactly compensates the creator. -/
theorem OneWork.insufficient_not_justified (h : OneWork C ip cr U wk val pay dw base') (hπ : 0 < wk.prof)
    (hown : wk.own ≤ wk.cost) (h1 : wk.cost - wk.own ≤ wk.prof)
    (hU : ∀ u ∈ U, 0 ≤ val u - (pay u + dw u) * wk.least)
    (hU' : ∃ u ∈ U, 0 < val u - (pay u + dw u) * wk.least)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hm : ¬ wk.Made x) : ¬ C.Justified (ip x) := by
  have hl0 : 0 ≤ wk.least := Work.least_nonneg
  have hl1 := Work.least_le_one hπ h1
  have hml := Work.least_made hπ
  refine fun hj => hj.2 (ip wk.least) (h.feasible _ hl0 hl1)
    (Contract.superior_of_paretoBetter ⟨fun s b => ?_, ?_⟩)
  · by_cases hb : b = cr
    · rw [hb, h.creator x s hx0 hx1, h.creator _ s hl0 hl1, Work.creatorGain_of_not_made hm,
        Work.creatorGain_least hπ hown]
    · by_cases hu : b ∈ U
      · rw [h.user x s b hx0 hx1 hu, h.user _ s b hl0 hl1 hu, Work.share_of_not_made hm,
          Work.share_of_made hml]
        linarith [hU b hu]
      · rw [h.other x s b hx0 hx1 hb hu, h.other _ s b hl0 hl1 hb hu]
  · obtain ⟨u, hu, hpos⟩ := hU'
    obtain ⟨s, -⟩ := (C.bad_possible cr h.actor).1
    refine ⟨s, u, ?_⟩
    rw [h.user x s u hx0 hx1 hu, h.user _ s u hl0 hl1 hu, Work.share_of_not_made hm, Work.share_of_made hml]
    linarith

/-- **(a) With transfers among the creator and the users, the veil picks the least sufficient term** among the laws
`ip x` (every chooser). -/
theorem OneWork.justified_least [DecidableEq W.Being] (h : OneWork C ip cr U wk val pay dw base')
    (hS : Shareable C (insert cr U))
    (hu : wk.UniqueOpt) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hj : C.Justified (ip x)) : x = wk.least := by
  have hl0 : 0 ≤ wk.least := Work.least_nonneg
  have hl1 := Work.least_le_one hu.prof_pos hu.le_one
  by_contra hne
  refine not_justified_of_total_lt hS (h.feasible x hx0 hx1) (h.feasible _ hl0 hl1) (fun s b hb => ?_)
    (fun s => ?_) hj
  · rw [Finset.mem_insert, not_or] at hb
    rw [h.other x s b hx0 hx1 hb.1 hb.2, h.other _ s b hl0 hl1 hb.1 hb.2]
  · rw [h.total_eq hx0 hx1, h.total_eq hl0 hl1]
    linarith [Work.surplus_lt_least hu.prof_pos hu.dwl_pos hu.value hx0 hne]

/-- **(a) Perpetual protection is rejected** (every chooser, with transfers among the creator and the users) when a
finite term suffices. -/
theorem OneWork.perpetual_not_justified [DecidableEq W.Being] (h : OneWork C ip cr U wk val pay dw base')
    (hS : Shareable C (insert cr U)) (hu : wk.UniqueOpt) (hlt : wk.cost - wk.own < wk.prof) :
    ¬ C.Justified (ip 1) := fun hj =>
  (Work.least_lt_one hu.prof_pos hlt).ne' (h.justified_least hS hu zero_le_one le_rfl hj)

/-- **(a) Without transfers, the utilitarian chooser ranks the terms by surplus** (utilitarian only). If the creator
and the users have the same chance behind the veil, then over every long enough horizon the utilitarian chooser
strictly prefers the term with the larger surplus. -/
theorem OneWork.utilitarian_lt [DecidableEq W.Being] (h : OneWork C ip cr U wk val pay dw base') {κ : ℝ}
    (hκ : ∀ b ∈ insert cr U, C.chance b = κ) {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hlt : wk.surplus x < wk.surplus y) : ∀ᶠ T in atTop, C.value T id (ip x) < C.value T id (ip y) := by
  refine (eventually_ge_atTop ((insert cr U).sup W.gen)).mono fun T hT => ?_
  have hsub : insert cr U ⊆ W.upto T := fun b hb => W.mem_upto.2 ((Finset.le_sup hb).trans hT)
  have hdiff : ∀ s, ∑ b ∈ W.upto T, C.prob s * C.chance b * (C.welfare (ip y) s b - C.welfare (ip x) s b) =
      C.prob s * κ * (wk.surplus y - wk.surplus x) := by
    intro s
    have h1 := Finset.sum_subset hsub
      (f := fun b => C.prob s * C.chance b * (C.welfare (ip y) s b - C.welfare (ip x) s b)) fun b _ hb => by
        rw [Finset.mem_insert, not_or] at hb
        rw [h.other y s b hy0 hy1 hb.1 hb.2, h.other x s b hx0 hx1 hb.1 hb.2, sub_self, mul_zero]
    have h2 : ∑ b ∈ insert cr U, C.prob s * C.chance b * (C.welfare (ip y) s b - C.welfare (ip x) s b) =
        ∑ b ∈ insert cr U, C.prob s * κ * (C.welfare (ip y) s b - C.welfare (ip x) s b) :=
      Finset.sum_congr rfl fun b hb => by rw [hκ b hb]
    rw [← h1, h2, ← Finset.mul_sum, Finset.sum_sub_distrib, h.total_eq hy0 hy1, h.total_eq hx0 hx1]
    ring
  have hκpos : 0 < κ := by rw [← hκ cr (Finset.mem_insert_self _ _)]; exact C.chance_pos cr
  have key : C.value T id (ip y) - C.value T id (ip x) =
      ∑ s ∈ C.states, C.prob s * κ * (wk.surplus y - wk.surplus x) := by
    unfold Contract.value
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_sub_distrib, ← hdiff s]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [id]
    ring
  have hpos : 0 < ∑ s ∈ C.states, C.prob s * κ * (wk.surplus y - wk.surplus x) := by
    obtain ⟨s₀, -⟩ := (C.bad_possible cr h.actor).1
    exact Finset.sum_pos (fun s _ => mul_pos (mul_pos (C.prob_pos s) hκpos) (sub_pos.2 hlt))
      ⟨s₀, C.mem_states s₀⟩
  linarith

/-- **(a) No term with a smaller surplus is ever superior to the least sufficient term** (every chooser, no transfers
needed, when the creator and the users have equal chances): the utilitarian chooser objects. Without transfers a
longer term may be justified too (`Models.n1_perpetual_justified`); it is never superior. -/
theorem OneWork.not_superior_least [DecidableEq W.Being] (h : OneWork C ip cr U wk val pay dw base') {κ : ℝ}
    (hκ : ∀ b ∈ insert cr U, C.chance b = κ) (hu : wk.UniqueOpt) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hne : x ≠ wk.least) : ¬ C.Superior (ip x) (ip wk.least) :=
  not_superior_of_lt chooser_id (h.utilitarian_lt hκ hx0 hx1 Work.least_nonneg
    (Work.least_le_one hu.prof_pos hu.le_one) (Work.surplus_lt_least hu.prof_pos hu.dwl_pos hu.value hx0 hne))

/-! ### Non-rival uses as a liberty (e) -/

/-- **Premise: a harmless use.** The law `l'` frees a use by `user` that the law `l` forbids. The use is non-rival
(it diminishes the work for nobody) and takes no sale, so the creator's return, hence (by I) its decision to create,
and every other being's welfare are unchanged; the user gains. -/
structure HarmlessUse (C : Contract W) (l l' : C.Law) (user : W.Being) : Prop where
  feasible : l' ∈ C.feasible
  others : ∀ s b, b ≠ user → C.welfare l' s b = C.welfare l s b
  gain_le : ∀ s, C.welfare l s user ≤ C.welfare l' s user
  gain : ∃ s, C.welfare l s user < C.welfare l' s user

/-- Freeing a harmless use is better for the user and worse for no one. -/
theorem HarmlessUse.paretoBetter {l l' : C.Law} {user : W.Being} (h : HarmlessUse C l l' user) :
    C.ParetoBetter l' l := by
  refine ⟨fun s b => ?_, ?_⟩
  · by_cases hb : b = user
    · rw [hb]; exact h.gain_le s
    · rw [h.others s b hb]
  · obtain ⟨s, hs⟩ := h.gain
    exact ⟨s, user, hs⟩

/-- **(e) Fair use is required** (every chooser, no transfers needed): a law that forbids a harmless use is not
justified. -/
theorem HarmlessUse.not_justified {l l' : C.Law} {user : W.Being} (h : HarmlessUse C l l' user) :
    ¬ C.Justified l :=
  fun hj => hj.2 l' h.feasible (Contract.superior_of_paretoBetter h.paretoBetter)

/-- **(e) Forbidding a harmless use breaks P7** (`ExAnteFreedom`, the derived form of freedom): if lifting
the curtailment of the use is harmless, the curtailment fails the ex ante weighing, whoever can judge their own
good. -/
theorem HarmlessUse.not_exAnteFreedom {compt : C.State → W.Being → Prop}
    {lift : C.Law → W.Being → W.Liberty → C.Law} {l : C.Law} {user : W.Being} {x : W.Liberty}
    (h : HarmlessUse C l (lift l user x) user) (hfree : ¬ C.free l user x) :
    ¬ C.ExAnteFreedom compt lift l := by
  intro hE
  refine hE user x hfree h.feasible (superiorP_of_le (fun s b => ?_) ?_)
  · simp only [Contract.judged]
    split_ifs
    · exact le_max_right _ _
    · exact h.paretoBetter.1 s b
  · obtain ⟨s, hs⟩ := h.gain
    refine ⟨s, user, ?_⟩
    simp only [Contract.judged]
    split_ifs
    · exact lt_of_lt_of_le hs (le_max_left _ _)
    · exact hs

end Veil

/-! ## 10. Models: every axiom of `Lex.Axioms` holds

A world of four beings, all actors on Earth: 0 an individual who creates, 1 an AI that creates (in cyberspace), 2 an
individual who uses the works, 3 an individual of the next generation, who builds on them. Two states, which differ in
who is bad. A law applies a policy (a term, an instrument, a vector of terms) and gives each being a welfare; with
transfers (`feasT`) any split of the policy's total is feasible, without them (`feas0`) only the policy's own. -/

namespace Models

open Work

/-- The four beings. -/
abbrev B4 := Fin 4

/-- Kinds: individuals, except being 1, an AI. -/
def kindM : B4 → Kind := ![.human, .ai, .human, .human]
/-- Substrates: the AI lives in cyberspace, the others in a body. -/
def substrateM : B4 → Substrate := ![.body, .cyber, .body, .body]
/-- Generations: being 3 belongs to the next one. -/
def genM : B4 → ℕ := ![0, 0, 0, 1]

/-- The models' world. -/
abbrev world : World where
  Being := B4
  Entity := Unit
  kind := kindM
  substrate := substrateM
  place _ := .earth
  gen := genM
  sentient _ := True
  party _ := True
  actor _ := True
  members _ := {0}
  Right := Unit
  capable _ _ := True
  Liberty := Unit
  Lineage := B4
  lineage b := b
  lives := fun b => by fin_cases b <;> simp [kindM, substrateM, Kind.Lives]
  entity_backed := fun _ => ⟨0, by simp⟩
  animal_sentient := fun _ _ => trivial
  animal_not_party := fun b h => by fin_cases b <;> simp_all [kindM]
  earth_now := fun _ _ => rfl
  finite_upto := fun _ => Set.toFinite _
  lineage_kind := fun b b' h => by rw [show b = b' from h]
  finite_lineage := fun _ => Set.toFinite _
  lineage_single := fun _ _ h _ => h

/-- In state 0 the creating individual and the user are bad; in state 1 the AI and the later individual. -/
def badM (s : Fin 2) (b : B4) : Prop := (s = 0 ∧ (b = 0 ∨ b = 2)) ∨ (s = 1 ∧ (b = 1 ∨ b = 3))

/-- Welfare vectors within the models' bounds. -/
abbrev Box := {w : B4 → ℝ // ∀ b, -100 ≤ w b ∧ w b ≤ 400}

/-- A creator's gain from creating, given its return and cost (the payoffs of `polC`). -/
noncomputable def gainOf {Θ : Type} (ret : Θ → ℝ) (cost : ℝ) (θ : Θ) : ℝ :=
  if cost ≤ ret θ then ret θ - cost else 0

/-- **A contract over the models' world for any policy type `Θ`.** A law is a policy and a welfare vector; `F` is the
feasible set. The actor `cr` creates (action `true`) when its return `ret` covers its cost, and its payoff is its
welfare with the gain from creating replaced by what the action brings: so I1 holds. `fr θ b` says whether `b` is free
to make the use the policy may restrict. Two equally likely states, which differ in who is bad (G1, G2); every actor is
self-interested (I2); resources and the environment are slack. Every axiom of `Lex.Axioms` holds. -/
noncomputable abbrev polC (Θ : Type) (F : Set (Θ × Box)) (cr : B4) (ret : Θ → ℝ) (cost : ℝ)
    (fr : Θ → B4 → Prop) : Contract world where
  Law := Θ × Box
  feasible := F
  State := Fin 2
  states := Finset.univ
  mem_states := Finset.mem_univ
  prob _ := 1
  prob_pos _ := one_pos
  bad := badM
  bad_actor := fun _ _ _ => trivial
  some_bad := fun s => by
    fin_cases s
    · exact ⟨0, Or.inl ⟨rfl, Or.inl rfl⟩⟩
    · exact ⟨1, Or.inr ⟨rfl, Or.inl rfl⟩⟩
  some_good := fun s => by
    fin_cases s
    · exact ⟨1, trivial, by unfold badM; decide⟩
    · exact ⟨0, trivial, by unfold badM; decide⟩
  bad_possible := fun b _ => by
    fin_cases b
    · exact ⟨⟨0, by unfold badM; decide⟩, ⟨1, by unfold badM; decide⟩⟩
    · exact ⟨⟨1, by unfold badM; decide⟩, ⟨0, by unfold badM; decide⟩⟩
    · exact ⟨⟨0, by unfold badM; decide⟩, ⟨1, by unfold badM; decide⟩⟩
    · exact ⟨⟨1, by unfold badM; decide⟩, ⟨0, by unfold badM; decide⟩⟩
  bad_chance_eq := fun b b' _ _ => by
    rw [Finset.sum_filter, Finset.sum_filter]
    fin_cases b <;> fin_cases b' <;> simp [badM]
  chance _ := 1
  chance_pos _ := one_pos
  standing _ := 1
  standing_split := fun L => by simp
  copies_equal := fun _ _ _ => rfl
  persons_equal := fun _ _ _ _ => rfl
  animal_lower := fun b _ h _ => by fin_cases b <;> simp [kindM] at h
  welfare l _ b := l.2.1 b
  suffering _ _ _ := 0
  share l _ b := l.2.1 b + 100
  good _ x _ := x - 100
  env _ _ _ _ := 0
  use _ _ _ _ := 2000
  regen _ x := x + 2000
  suffering_nonneg := fun _ _ _ => le_rfl
  suffering_sentient := fun _ _ _ _ => rfl
  consents _ _ _ := False
  consents_party := fun _ _ _ h => h.elim
  welfare_eq := fun _ _ _ => by ring
  good_mono_share := fun _ _ _ _ h => sub_le_sub_right h _
  good_mono_env := fun _ _ => monotone_const
  use_nonneg := fun _ _ _ _ => by norm_num
  env_nonneg := fun _ _ _ _ => le_rfl
  env_step := fun _ _ _ _ => by ring
  regen_mono := fun _ a b h => by show a + 2000 ≤ b + 2000; linarith
  share_nonneg := fun l _ b => by linarith [(l.2.2 b).1]
  budget := fun l _ _ _ g _ => by
    have h1 : ∑ b ∈ g, (l.2.1 b + 100) ≤ ∑ b ∈ g, (500 : ℝ) :=
      Finset.sum_le_sum fun b _ => by linarith [(l.2.2 b).2]
    have h2 : (g.card : ℝ) ≤ 4 := by
      have := Finset.card_le_univ g
      simp at this
      exact_mod_cast this
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    show ∑ b ∈ g, (l.2.1 b + 100) ≤ 2000
    nlinarith
  Action := Bool
  act l _ b := decide (b = cr ∧ cost ≤ ret l.1)
  payoffIf l _ b a := if b = cr then l.2.1 b - gainOf ret cost l.1 + (if a then ret l.1 - cost else 0) else l.2.1 b
  malice _ _ _ := 0
  malice_nonneg := fun _ _ _ => le_rfl
  malice_good := fun _ _ _ _ => rfl
  payoff_act := fun l _ b => by
    unfold gainOf
    by_cases hb : b = cr
    · subst hb
      by_cases hc : cost ≤ ret l.1 <;> simp [hc]
    · simp [hb]
  selfish _ _ := True
  self_interest := fun l _ b _ _ a => by
    unfold gainOf
    by_cases hb : b = cr
    · subst hb
      by_cases hc : cost ≤ ret l.1
      · cases a <;> simp [hc]
      · cases a
        · simp [hc]
        · simp [hc]; exact (not_le.1 hc).le
    · simp [hb]
  mostly_selfish := fun _ _ => by simp
  holds _ _ _ := True
  free l b _ := fr l.1 b
  Measure := Unit
  inForce _ _ := False
  without l _ := l
  without_feasible := fun _ _ _ h => h.elim
  Office := Unit
  Act := Unit
  coercive _ := False
  checks _ _ _ := True
  needs _ _ := Set.univ
  power _ _ _ _ := 0
  power_nonneg := fun _ _ _ _ => le_rfl
  power_total := fun _ _ _ _ => by simp
  Level := Unit
  Task := Unit
  smaller _ _ := False
  scope _ := Set.univ
  affected _ := Set.univ
  able _ _ := True
  assigned _ _ := ()
  smaller_scope := fun _ _ h => h.elim
  smaller_irrefl := fun _ h => h
  able_scope := fun _ _ _ => subset_rfl

/-! ### Generic facts about `polC` -/

variable {Θ : Type} {ΘF : Set Θ} {g : Θ → B4 → ℝ} {cr : B4} {ret : Θ → ℝ} {cost : ℝ} {fr : Θ → B4 → Prop}

/-- A welfare vector given by its four entries. -/
def v4 (a b c d : ℝ) : B4 → ℝ := ![a, b, c, d]

/-- The first entry of a welfare vector. -/
@[simp] theorem v4_0 (a b c d : ℝ) : v4 a b c d 0 = a := rfl
/-- The second entry of a welfare vector. -/
@[simp] theorem v4_1 (a b c d : ℝ) : v4 a b c d 1 = b := rfl
/-- The third entry of a welfare vector. -/
@[simp] theorem v4_2 (a b c d : ℝ) : v4 a b c d 2 = c := rfl
/-- The fourth entry of a welfare vector. -/
@[simp] theorem v4_3 (a b c d : ℝ) : v4 a b c d 3 = d := rfl

/-- The total of a welfare vector is the sum of its four entries. -/
theorem v4_sum (a b c d : ℝ) : ∑ i, v4 a b c d i = a + b + c + d := by
  rw [Fin.sum_univ_four]; rfl

/-- A welfare vector whose entries lie in `[lo, hi]` lies in `[lo, hi]` everywhere. -/
theorem v4_bounds {a b c d lo hi : ℝ} (ha : lo ≤ a ∧ a ≤ hi) (hb : lo ≤ b ∧ b ≤ hi) (hc : lo ≤ c ∧ c ≤ hi)
    (hd : lo ≤ d ∧ d ≤ hi) (i : B4) : lo ≤ v4 a b c d i ∧ v4 a b c d i ≤ hi := by
  fin_cases i
  exacts [ha, hb, hc, hd]

/-- The welfare a policy family gives stays within `[-60, 10]`. -/
def Bounded (g : Θ → B4 → ℝ) : Prop := ∀ θ b, -60 ≤ g θ b ∧ g θ b ≤ 10

/-- Feasible with transfers: the policy is feasible and the welfare vector adds up to no more than its total. -/
def feasT (ΘF : Set Θ) (g : Θ → B4 → ℝ) : Set (Θ × Box) := {l | l.1 ∈ ΘF ∧ ∑ b, l.2.1 b ≤ ∑ b, g l.1 b}

/-- Feasible without transfers: the policy is feasible and gives each being its own welfare. -/
def feas0 (ΘF : Set Θ) (g : Θ → B4 → ℝ) : Set (Θ × Box) := {l | l.1 ∈ ΘF ∧ ∀ b, l.2.1 b = g l.1 b}

/-- The law applying the policy `θ` with no transfers. -/
def ipL (hg : Bounded g) (θ : Θ) : Θ × Box :=
  (θ, ⟨g θ, fun b => ⟨by linarith [(hg θ b).1], by linarith [(hg θ b).2]⟩⟩)

/-- A bounded policy's total lies in `[-240, 40]`. -/
theorem sum_bounds (hg : Bounded g) (θ : Θ) : -240 ≤ ∑ b, g θ b ∧ ∑ b, g θ b ≤ 40 := by
  rw [Fin.sum_univ_four]
  have h0 := hg θ 0; have h1 := hg θ 1; have h2 := hg θ 2; have h3 := hg θ 3
  constructor <;> linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-- The law applying `θ` and splitting its total equally. -/
noncomputable def eqL (hg : Bounded g) (θ : Θ) : Θ × Box :=
  (θ, ⟨fun _ => (∑ b, g θ b) / 4, fun _ => by
    have := sum_bounds hg θ
    constructor <;> linarith [this.1, this.2]⟩)

/-- From the horizon `1` on, the veil covers all four beings. -/
theorem upto_univ {T : ℕ} (hT : 1 ≤ T) : world.upto T = Finset.univ := by
  refine Finset.eq_univ_of_forall fun b => (World.mem_upto world).2 ?_
  show genM b ≤ T
  fin_cases b
  · simp [genM]
  · simp [genM]
  · simp [genM]
  · simpa [genM] using hT

/-- The veil's value in a `polC` contract, from the horizon `1` on. -/
theorem value_polC {F : Set (Θ × Box)} {T : ℕ} (hT : 1 ≤ T) (φ : ℝ → ℝ) (l : Θ × Box) :
    (polC Θ F cr ret cost fr).value T φ l = 2 * ∑ b, φ (l.2.1 b) := by
  simp only [Contract.value, upto_univ hT]
  simp

/-- **The premise `Shareable` holds with transfers.** -/
theorem shareableT (hg : Bounded g) : Shareable (polC Θ (feasT ΘF g) cr ret cost fr) Finset.univ := by
  intro l hl l' hl' _ hlt
  have hΔ : ∑ b, l.2.1 b < ∑ b, l'.2.1 b := hlt 0
  have hs := sum_bounds hg l'.1
  have hl'2 : ∑ b, l'.2.1 b ≤ ∑ b, g l'.1 b := hl'.2
  simp only [Fin.sum_univ_four] at hΔ hl'2 hs
  have b1 := l.2.2 1; have b2 := l.2.2 2; have b3 := l.2.2 3; have b0 := l.2.2 0
  set Δ := (l'.2.1 0 + l'.2.1 1 + l'.2.1 2 + l'.2.1 3) - (l.2.1 0 + l.2.1 1 + l.2.1 2 + l.2.1 3) with hΔdef
  have hΔpos : 0 < Δ := by rw [hΔdef]; linarith
  let w'' : B4 → ℝ := fun b => if b = 0 then l.2.1 0 + Δ else l.2.1 b
  have hb : ∀ b, -100 ≤ w'' b ∧ w'' b ≤ 400 := by
    intro b
    by_cases h0 : b = 0
    · simp only [w'', h0, ite_true]
      constructor <;> linarith [b1.1, b2.1, b3.1, hs.2]
    · simp only [w'', h0, ite_false]
      exact l.2.2 b
  refine ⟨(l'.1, ⟨w'', hb⟩), ⟨hl'.1, ?_⟩, fun s b => ?_, 0, 0, ?_⟩
  · show ∑ b, w'' b ≤ ∑ b, g l'.1 b
    have e4 := Fin.sum_univ_four (g l'.1)
    rw [Fin.sum_univ_four]
    simp only [w'', ite_true, show ((1 : B4) = 0) = False by decide, show ((2 : B4) = 0) = False by decide,
      show ((3 : B4) = 0) = False by decide, ite_false]
    linarith [e4]
  · show l.2.1 b ≤ w'' b
    by_cases h0 : b = 0
    · simp only [w'', h0, ite_true]; linarith
    · simp only [w'', h0, ite_false]; exact le_rfl
  · show l.2.1 0 < w'' 0
    simp only [w'', ite_true]
    linarith

/-- **The premise `PolicyFamily` holds with transfers**, for the policies' totals `c0 + S θ`. -/
theorem familyT (hg : Bounded g) {S : Θ → ℝ} {c0 : ℝ} (hgS : ∀ θ ∈ ΘF, ∑ b, g θ b = c0 + S θ) :
    PolicyFamily (polC Θ (feasT ΘF g) cr ret cost fr) Finset.univ ΘF (ipL hg) Prod.fst S (fun _ => c0) where
  pol_feasible θ hθ := ⟨hθ, le_rfl⟩
  policy_mem _ hl := hl.1
  total_le l hl _ := by
    show ∑ b, l.2.1 b ≤ c0 + S l.1
    rw [← hgS l.1 hl.1]
    exact hl.2
  total_pol θ hθ _ := by
    show ∑ b, g θ b = c0 + S θ
    exact hgS θ hθ
  outside _ _ _ _ _ b hb := absurd (Finset.mem_univ b) hb

/-- **The premise `PolicyFamily` holds without transfers.** -/
theorem family0 (hg : Bounded g) {S : Θ → ℝ} {c0 : ℝ} (hgS : ∀ θ ∈ ΘF, ∑ b, g θ b = c0 + S θ) :
    PolicyFamily (polC Θ (feas0 ΘF g) cr ret cost fr) Finset.univ ΘF (ipL hg) Prod.fst S (fun _ => c0) where
  pol_feasible θ hθ := ⟨hθ, fun _ => rfl⟩
  policy_mem _ hl := hl.1
  total_le l hl _ := by
    show ∑ b, l.2.1 b ≤ c0 + S l.1
    rw [← hgS l.1 hl.1]
    exact le_of_eq (Finset.sum_congr rfl fun b _ => hl.2 b)
  total_pol θ hθ _ := by
    show ∑ b, g θ b = c0 + S θ
    exact hgS θ hθ
  outside _ _ _ _ _ b hb := absurd (Finset.mem_univ b) hb

/-- **The premise `Creator` holds** for the creating actor of every `polC` contract. -/
theorem creatorT {F : Set (Θ × Box)} :
    Creator (polC Θ F cr ret cost fr) cr true false (fun l => ret l.1) cost
      (fun l _ => l.2.1 cr - gainOf ret cost l.1) where
  actor := trivial
  ne := Bool.false_ne_true
  payoff l s a := by cases a <;> simp

/-- **With transfers, a justified law exists**: the policy with the largest total, its total split equally. (The
chooser `min · t`, with `t` the equal share, objects to every other feasible law that is not dominated by it.) -/
theorem eqJustified (hg : Bounded g) {θs : Θ} (hθ : θs ∈ ΘF) (hmax : ∀ θ ∈ ΘF, ∑ b, g θ b ≤ ∑ b, g θs b) :
    (polC Θ (feasT ΘF g) cr ret cost fr).Justified (eqL hg θs) := by
  have hfe : ∑ b : B4, (∑ c, g θs c) / 4 = ∑ c, g θs c := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  refine ⟨⟨hθ, le_of_eq hfe⟩, fun l' hl' hsup => ?_⟩
  set t := (∑ c, g θs c) / 4 with ht
  by_cases hlow : ∃ b, l'.2.1 b < t
  · obtain ⟨b₀, hb₀⟩ := hlow
    refine not_superior_of_lt (chooser_min t) (Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩) hsup
    rw [value_polC hT, value_polC hT]
    have key : ∑ b, min (l'.2.1 b) t < ∑ b : B4, min t t := by
      refine Finset.sum_lt_sum (fun b _ => ?_) ⟨b₀, Finset.mem_univ _, ?_⟩
      · rw [min_self]; exact min_le_right _ _
      · rw [min_self, min_eq_left hb₀.le]; exact hb₀
    have e : ∑ b : B4, min ((eqL hg θs).2.1 b) t = ∑ b : B4, min t t := rfl
    show 2 * ∑ b, min (l'.2.1 b) t < 2 * ∑ b, min ((eqL hg θs).2.1 b) t
    rw [e]
    linarith
  · have hge : ∀ b, t ≤ l'.2.1 b := fun b => not_lt.1 fun h => hlow ⟨b, h⟩
    have hsum : ∑ b, l'.2.1 b ≤ 4 * t := by
      have h1 : ∑ b, l'.2.1 b ≤ ∑ b, g l'.1 b := hl'.2
      have h2 := hmax l'.1 hl'.1
      rw [ht]; linarith
    refine Contract.not_superior_of_le (fun s b => ?_) hsup
    show l'.2.1 b ≤ t
    have hrest : ∑ c ∈ Finset.univ.erase b, t ≤ ∑ c ∈ Finset.univ.erase b, l'.2.1 c :=
      Finset.sum_le_sum fun c _ => hge c
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hrest
    have hsplit := Finset.add_sum_erase Finset.univ (fun c => l'.2.1 c) (Finset.mem_univ b)
    norm_num at hrest
    linarith

/-- **Without transfers, a law is justified** if some threshold `t` lies at or below everything it gives, and every
other feasible policy gives no being more, or gives some being less than `t` (so the chooser `min · t` objects). -/
theorem justified0 (hg : Bounded g) {θs : Θ} (hθ : θs ∈ ΘF) {t : ℝ} (ht : ∀ b, t ≤ g θs b)
    (hcase : ∀ θ ∈ ΘF, (∀ b, g θ b ≤ g θs b) ∨ ∃ b, g θ b < t) :
    (polC Θ (feas0 ΘF g) cr ret cost fr).Justified (ipL hg θs) := by
  refine ⟨⟨hθ, fun _ => rfl⟩, fun l' hl' hsup => ?_⟩
  have hw : ∀ b, l'.2.1 b = g l'.1 b := hl'.2
  rcases hcase l'.1 hl'.1 with hle | ⟨b₀, hb₀⟩
  · exact Contract.not_superior_of_le (fun s b => by show l'.2.1 b ≤ g θs b; rw [hw]; exact hle b) hsup
  · refine not_superior_of_lt (chooser_min t) (Filter.eventually_atTop.2 ⟨1, fun T hT => ?_⟩) hsup
    rw [value_polC hT, value_polC hT]
    have key : ∑ b, min (l'.2.1 b) t < ∑ b, min (g θs b) t := by
      refine Finset.sum_lt_sum (fun b _ => ?_) ⟨b₀, Finset.mem_univ _, ?_⟩
      · rw [min_eq_right (ht b)]; exact min_le_right _ _
      · rw [min_eq_right (ht b₀), hw, min_eq_left hb₀.le]; exact hb₀
    show 2 * ∑ b, min (l'.2.1 b) t < 2 * ∑ b, min (g θs b) t
    linarith

/-! ### Bounds on gains -/

theorem creatorGain_bounds {w : Work} (hπ : 0 ≤ w.prof) (hc : 0 ≤ w.cost) (hu : 0 ≤ w.own) {y : ℝ}
    (hy1 : y ≤ 1) : 0 ≤ w.creatorGain y ∧ w.creatorGain y ≤ w.own + w.prof := by
  unfold Work.creatorGain
  split_ifs with hm
  · unfold Work.Made at hm
    constructor
    · linarith
    · nlinarith [mul_le_mul_of_nonneg_left hy1 hπ]
  · constructor <;> linarith

/-- For a term in `[0, 1]`, a users' share lies between any `lo ≤ min 0 (v - (p + e))` and any `hi ≥ max 0 v`. -/
theorem share_bounds {w : Work} {v p e y lo hi : ℝ} (hpe : 0 ≤ p + e) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hlo : lo ≤ 0) (hlo' : lo ≤ v - (p + e)) (hhi : 0 ≤ hi) (hhi' : v ≤ hi) :
    lo ≤ w.share v p e y ∧ w.share v p e y ≤ hi := by
  unfold Work.share
  split_ifs
  · constructor <;> nlinarith [mul_le_mul_of_nonneg_left hy1 hpe, mul_nonneg hpe hy0]
  · exact ⟨hlo, hhi⟩

/-- A welfare vector whose entries are all at least `t` is at least `t` everywhere. -/
theorem v4_ge {a b c d t : ℝ} (ha : t ≤ a) (hb : t ≤ b) (hc : t ≤ c) (hd : t ≤ d) (i : B4) : t ≤ v4 a b c d i := by
  fin_cases i
  exacts [ha, hb, hc, hd]

/-- A term clamped to `[0, 1]`. -/
noncomputable def cl (x : ℝ) : ℝ := max 0 (min x 1)

/-- A clamped term is not negative. -/
theorem cl_nonneg (x : ℝ) : 0 ≤ cl x := le_max_left _ _
/-- A clamped term is at most perpetuity. -/
theorem cl_le_one (x : ℝ) : cl x ≤ 1 := max_le zero_le_one (min_le_right _ _)
/-- Clamping leaves a term in `[0, 1]` unchanged. -/
theorem cl_of_mem {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : cl x = x := by
  unfold cl; rw [min_eq_left hx.2, max_eq_right hx.1]

/-! ### Model 1: one work, with transfers (a) -/

/-- Model 1's work: value 5 (4 to the user, 1 to the later generation's follow-on), no own return, cost 1, profit 2
(paid by the user), deadweight loss 2 (1 borne by the user; 1 by the later generation, whose follow-on the right holds
up). Its least sufficient term is `1/2`. -/
def w1 : Work := ⟨5, 0, 1, 2, 2⟩

/-- Model 1's work has least sufficient term `1/2`. -/
theorem w1_least : w1.least = 1 / 2 := by
  rw [least_eq (by norm_num [w1]) (by norm_num [w1])]
  norm_num [w1]

/-- Model 1's work has a unique optimal term in `[0, 1]`. -/
theorem w1_unique : w1.UniqueOpt :=
  ⟨by norm_num [w1], by norm_num [w1], by rw [w1_least]; norm_num [w1], by norm_num [w1]⟩

/-- Welfare under the term `x` with no transfers (models 1 and N1): the creating individual gets `base0` plus its gain,
the AI is idle, the user and the later individual get their shares. -/
noncomputable def g1 (base0 x : ℝ) : B4 → ℝ :=
  v4 (base0 + w1.creatorGain (cl x)) 0 (w1.share 4 2 1 (cl x)) (w1.share 1 0 1 (cl x))

/-- The welfare of models 1 and N1 stays within the bounds. -/
theorem g1_bounded {base0 : ℝ} (h0 : -50 ≤ base0) (h1 : base0 ≤ 0) : Bounded (g1 base0) := by
  intro x b
  have hc := creatorGain_bounds (w := w1) (by norm_num [w1]) (by norm_num [w1]) (by norm_num [w1]) (cl_le_one x)
  have e1 : w1.own + w1.prof = 2 := by norm_num [w1]
  have hs2 := share_bounds (w := w1) (v := 4) (p := 2) (e := 1) (lo := 0) (hi := 4) (by norm_num) (cl_nonneg x)
    (cl_le_one x) le_rfl (by norm_num) (by norm_num) le_rfl
  have hs3 := share_bounds (w := w1) (v := 1) (p := 0) (e := 1) (lo := 0) (hi := 1) (by norm_num) (cl_nonneg x)
    (cl_le_one x) le_rfl (by norm_num) (by norm_num) le_rfl
  exact v4_bounds ⟨by linarith [hc.1], by linarith [hc.2]⟩ ⟨by norm_num, by norm_num⟩
    ⟨by linarith [hs2.1], by linarith [hs2.2]⟩ ⟨by linarith [hs3.1], by linarith [hs3.2]⟩ b

/-- In models 1 and N1 the beings' total is the base plus the work's surplus. -/
theorem g1_sum {base0 x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : ∑ b, g1 base0 x b = base0 + w1.surplus x := by
  rw [g1, v4_sum, cl_of_mem hx]
  have := w1.creatorGain_add_shares (v₁ := 4) (v₂ := 1) (p₁ := 2) (p₂ := 0) (e₁ := 1) (e₂ := 1)
    (by norm_num [w1]) (by norm_num [w1]) (by norm_num [w1]) x
  linarith

/-- Model 1's welfare stays within the bounds. -/
theorem hg1 : Bounded (g1 0) := g1_bounded (by norm_num) le_rfl

/-- **Model 1**: one work; the creating individual (being 0) follows I1, creating when `2 · term` covers the cost `1`;
laws with transfers. -/
noncomputable abbrev C1 : Contract world :=
  polC ℝ (feasT (Set.Icc 0 1) (g1 0)) 0 (fun x => w1.own + w1.prof * cl x) w1.cost (fun _ _ => True)

/-- `PolicyFamily` is consistent (Model 1). -/
theorem m1_family : PolicyFamily C1 Finset.univ (Set.Icc 0 1) (ipL hg1) Prod.fst w1.surplus (fun _ => 0) :=
  familyT hg1 fun _ hx => g1_sum hx

/-- `Shareable` is consistent (Model 1). -/
theorem m1_shareable : Shareable C1 Finset.univ := shareableT hg1

/-- **(a) In Model 1 every justified law has the term `1/2`**, the least sufficient term: neither `T = 0` nor
`T = ∞`. -/
theorem m1_justified_term {l : C1.Law} (h : C1.Justified l) : l.1 = 1 / 2 := by
  rw [← w1_least]
  exact m1_family.justified_least m1_shareable h w1_unique

/-- **In Model 1 a justified law exists** (the conclusions are not vacuous). -/
theorem m1_exists : C1.Justified (eqL hg1 (1 / 2)) := by
  refine eqJustified hg1 ⟨by norm_num, by norm_num⟩ fun θ hθ => ?_
  rw [g1_sum hθ, g1_sum ⟨by norm_num, by norm_num⟩, ← w1_least]
  have := surplus_le_least w1_unique.prof_pos w1_unique.dwl_pos.le w1_unique.value.le hθ.1
  linarith

/-- `OneWork` is consistent (Model 1): the user (being 2) and the later individual (being 3) share the users' side. -/
theorem m1_onework :
    OneWork C1 (ipL hg1) 0 {2, 3} w1 (v4 0 0 4 1) (v4 0 0 2 0) (v4 0 0 1 1) (fun _ _ => 0) where
  actor := trivial
  not_user := by decide
  feasible x hx0 hx1 := ⟨⟨hx0, hx1⟩, le_rfl⟩
  val_eq := by rw [Finset.sum_pair (by decide)]; norm_num [w1]
  prof_eq := by rw [Finset.sum_pair (by decide)]; norm_num [w1]
  dwl_eq := by rw [Finset.sum_pair (by decide)]; norm_num [w1]
  creator x _ hx0 hx1 := by
    show g1 0 x 0 = 0 + w1.creatorGain x
    rw [g1, v4_0, cl_of_mem ⟨hx0, hx1⟩]
  user x _ u hx0 hx1 hu := by
    rw [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · show g1 0 x 2 = 0 + w1.share 4 2 1 x
      rw [g1, v4_2, cl_of_mem ⟨hx0, hx1⟩, zero_add]
    · show g1 0 x 3 = 0 + w1.share 1 0 1 x
      rw [g1, v4_3, cl_of_mem ⟨hx0, hx1⟩, zero_add]
  other x _ b _ _ hb hu := by
    have hb1 : b = 1 := by
      rw [Finset.mem_insert, Finset.mem_singleton] at hu
      fin_cases b <;> simp_all
    rw [hb1]
    rfl

/-- **(a) In Model 1 no protection is rejected without using transfers** (`OneWork.insufficient_not_justified`). -/
theorem m1_zero_not_justified : ¬ C1.Justified (ipL hg1 0) :=
  m1_onework.insufficient_not_justified w1_unique.prof_pos (by norm_num [w1]) w1_unique.le_one
    (fun u hu => by
      rw [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> norm_num [w1_least])
    ⟨2, by decide, by norm_num [w1_least]⟩ le_rfl zero_le_one (by unfold Work.Made; norm_num [w1])

/-- **(a) In Model 1 perpetual protection is rejected.** -/
theorem m1_perpetual_not_justified : ¬ C1.Justified (ipL hg1 1) := fun h => by
  have := m1_justified_term h
  norm_num [ipL] at this

/-- `Creator` is consistent (Model 1): the creating individual's payoffs. -/
theorem m1_creator : Creator C1 0 true false (fun l => w1.own + w1.prof * cl l.1) w1.cost
    (fun l _ => l.2.1 0 - gainOf (fun x => w1.own + w1.prof * cl x) w1.cost l.1) :=
  creatorT

/-- **(a) Free riding in Model 1, from I1**: with no protection the creating individual does not create, in either
state. -/
theorem m1_free_riding (s : Fin 2) : C1.act (ipL hg1 0) s 0 ≠ true :=
  m1_creator.abstains trivial (by norm_num [w1, cl, ipL])

/-! ### Model N1: without transfers the veil may keep perpetual protection -/

theorem hgN1 : Bounded (g1 (-50)) := g1_bounded le_rfl (by norm_num)

/-- **Model N1**: Model 1's work, the creating individual poorer (base `-50`), and no transfers. -/
noncomputable abbrev CN1 : Contract world :=
  polC ℝ (feas0 (Set.Icc 0 1) (g1 (-50))) 0 (fun x => w1.own + w1.prof * cl x) w1.cost (fun _ _ => True)

/-- `PolicyFamily` holds in Model N1 (without transfers). -/
theorem n1_family : PolicyFamily CN1 Finset.univ (Set.Icc 0 1) (ipL hgN1) Prod.fst w1.surplus (fun _ => -50) :=
  family0 hgN1 fun _ hx => g1_sum hx

/-- `OneWork` holds in Model N1. -/
theorem n1_onework : OneWork CN1 (ipL hgN1) 0 {2, 3} w1 (v4 0 0 4 1) (v4 0 0 2 0) (v4 0 0 1 1)
    (fun _ b => if b = 0 then -50 else 0) where
  actor := trivial
  not_user := by decide
  feasible x hx0 hx1 := ⟨⟨hx0, hx1⟩, fun _ => rfl⟩
  val_eq := by rw [Finset.sum_pair (by decide)]; norm_num [w1]
  prof_eq := by rw [Finset.sum_pair (by decide)]; norm_num [w1]
  dwl_eq := by rw [Finset.sum_pair (by decide)]; norm_num [w1]
  creator x _ hx0 hx1 := by
    show g1 (-50) x 0 = (if (0 : B4) = 0 then (-50 : ℝ) else 0) + w1.creatorGain x
    rw [g1, v4_0, cl_of_mem ⟨hx0, hx1⟩]
    simp
  user x _ u hx0 hx1 hu := by
    rw [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · show g1 (-50) x 2 = (if (2 : B4) = 0 then (-50 : ℝ) else 0) + w1.share 4 2 1 x
      rw [g1, v4_2, cl_of_mem ⟨hx0, hx1⟩]
      simp
    · show g1 (-50) x 3 = (if (3 : B4) = 0 then (-50 : ℝ) else 0) + w1.share 1 0 1 x
      rw [g1, v4_3, cl_of_mem ⟨hx0, hx1⟩]
      simp
  other x _ b _ _ hb hu := by
    have hb1 : b = 1 := by
      rw [Finset.mem_insert, Finset.mem_singleton] at hu
      fin_cases b <;> simp_all
    rw [hb1]
    show (0 : ℝ) = if (1 : B4) = 0 then -50 else 0
    simp

/-- **Without transfers the perpetual term can be justified (Model N1).** The creating individual is the worst off,
and the chooser `min · (-49)` defends the perpetual term, which gives it the most. -/
theorem n1_perpetual_justified : CN1.Justified (ipL hgN1 1) := by
  have hm1 : w1.Made 1 := by unfold Work.Made; norm_num [w1]
  have hcg1 : w1.creatorGain 1 = 1 := by rw [creatorGain_of_made hm1]; norm_num [w1]
  have hcl1 : cl 1 = 1 := cl_of_mem ⟨zero_le_one, le_rfl⟩
  refine justified0 hgN1 ⟨zero_le_one, le_rfl⟩ (t := -49) (fun b => ?_) (fun θ hθ => ?_)
  · rw [g1, hcl1]
    have hs2 := share_bounds (w := w1) (v := 4) (p := 2) (e := 1) (y := 1) (lo := 0) (hi := 4) (by norm_num)
      zero_le_one le_rfl le_rfl (by norm_num) (by norm_num) le_rfl
    have hs3 := share_bounds (w := w1) (v := 1) (p := 0) (e := 1) (y := 1) (lo := 0) (hi := 1) (by norm_num)
      zero_le_one le_rfl le_rfl (by norm_num) (by norm_num) le_rfl
    exact v4_ge (by rw [hcg1]; norm_num) (by norm_num) (by linarith [hs2.1]) (by linarith [hs3.1]) b
  · by_cases h1 : θ = 1
    · exact Or.inl fun b => by rw [h1]
    · refine Or.inr ⟨0, ?_⟩
      have hlt : θ < 1 := lt_of_le_of_ne hθ.2 h1
      rw [g1, v4_0, cl_of_mem hθ]
      unfold Work.creatorGain
      split_ifs
      · norm_num [w1]
        linarith
      · norm_num

/-- **Without transfers the veil leaves the term open (Model N1)**: the least sufficient term `1/2` is justified as
well as the perpetual term. Shorter terms lose the work for everyone; longer ones are worse for the utilitarian
chooser (`OneWork.utilitarian_lt`). -/
theorem n1_least_justified : CN1.Justified (ipL hgN1 (1 / 2)) := by
  refine ⟨⟨show (1 / 2 : ℝ) ∈ Set.Icc 0 1 from ⟨by norm_num, by norm_num⟩, fun _ => rfl⟩, fun l' hl' => ?_⟩
  have hθ : l'.1 ∈ Set.Icc (0 : ℝ) 1 := hl'.1
  have hsame : ∀ s b, CN1.welfare l' s b = CN1.welfare (ipL hgN1 l'.1) s b := fun _ b => hl'.2 b
  by_cases hlt : w1.surplus l'.1 < w1.surplus (1 / 2)
  · refine not_superior_of_lt chooser_id ?_
    have hu := n1_onework.utilitarian_lt (κ := 1) (fun _ _ => rfl) hθ.1 hθ.2 (by norm_num) (by norm_num) hlt
    refine hu.mono fun T hT => ?_
    rw [Contract.value_congr hsame]
    exact hT
  · have he : l'.1 = 1 / 2 := by
      by_contra hne
      rw [← w1_least] at hlt hne
      exact hlt (surplus_lt_least w1_unique.prof_pos w1_unique.dwl_pos w1_unique.value hθ.1 hne)
    exact Contract.not_superior_of_le fun s b => by rw [hsame, he]

/-- **Without transfers no protection is still rejected (Model N1)**: `OneWork.insufficient_not_justified` needs no
transfers. -/
theorem n1_zero_not_justified : ¬ CN1.Justified (ipL hgN1 0) :=
  n1_onework.insufficient_not_justified w1_unique.prof_pos (by norm_num [w1]) w1_unique.le_one
    (fun u hu => by
      rw [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> norm_num [w1_least])
    ⟨2, by decide, by norm_num [w1_least]⟩ le_rfl zero_le_one (by unfold Work.Made; norm_num [w1])

/-- **`Shareable` is needed** for rejecting perpetual protection: in Model N1 every other hypothesis of
`PolicyFamily.justified_least` holds and its conclusion fails, so `Shareable` fails there. -/
theorem n1_not_shareable : ¬ Shareable CN1 Finset.univ := fun hS => by
  have h := n1_family.justified_least hS n1_perpetual_justified w1_unique
  rw [w1_least] at h
  norm_num [ipL] at h

/-! ### Model N2: where users would lose, no protection is justified -/

/-- Model N2's work: value 1, cost 1, profit 2, deadweight loss 1: under its least sufficient term `1/2` the user pays
more than the work is worth to it. -/
def w2 : Work := ⟨1, 0, 1, 2, 1⟩

/-- Model N2's work has least sufficient term `1/2`. -/
theorem w2_least : w2.least = 1 / 2 := by
  rw [least_eq (by norm_num [w2]) (by norm_num [w2])]
  norm_num [w2]

/-- Welfare in Model N2: the user is the worst off (base `-50`). -/
noncomputable def g2 (x : ℝ) : B4 → ℝ := v4 (w2.creatorGain (cl x)) 0 (-50 + w2.share 1 2 1 (cl x)) 0

/-- Model N2's welfare stays within the bounds. -/
theorem hg2 : Bounded g2 := by
  intro x b
  have hc := creatorGain_bounds (w := w2) (by norm_num [w2]) (by norm_num [w2]) (by norm_num [w2]) (cl_le_one x)
  have e1 : w2.own + w2.prof = 2 := by norm_num [w2]
  have hs := share_bounds (w := w2) (v := 1) (p := 2) (e := 1) (lo := -2) (hi := 1) (by norm_num) (cl_nonneg x)
    (cl_le_one x) (by norm_num) (by norm_num) (by norm_num) le_rfl
  exact v4_bounds ⟨by linarith [hc.1], by linarith [hc.2]⟩ ⟨by norm_num, by norm_num⟩
    ⟨by linarith [hs.1], by linarith [hs.2]⟩ ⟨by norm_num, by norm_num⟩ b

/-- **Model N2**, without transfers. -/
noncomputable abbrev CN2 : Contract world :=
  polC ℝ (feas0 (Set.Icc 0 1) g2) 0 (fun x => w2.own + w2.prof * cl x) w2.cost (fun _ _ => True)

/-- `OneWork` holds in Model N2. -/
theorem n2_onework : OneWork CN2 (ipL hg2) 0 {2} w2 (v4 0 0 1 0) (v4 0 0 2 0) (v4 0 0 1 0)
    (fun _ b => if b = 2 then -50 else 0) where
  actor := trivial
  not_user := by decide
  feasible x hx0 hx1 := ⟨⟨hx0, hx1⟩, fun _ => rfl⟩
  val_eq := by rw [Finset.sum_singleton]; norm_num [w2]
  prof_eq := by rw [Finset.sum_singleton]; norm_num [w2]
  dwl_eq := by rw [Finset.sum_singleton]; norm_num [w2]
  creator x _ hx0 hx1 := by
    show g2 x 0 = (if (0 : B4) = 2 then (-50 : ℝ) else 0) + w2.creatorGain x
    rw [g2, v4_0, cl_of_mem ⟨hx0, hx1⟩]
    simp
  user x _ u hx0 hx1 hu := by
    rw [Finset.mem_singleton] at hu
    subst hu
    show g2 x 2 = (if (2 : B4) = 2 then (-50 : ℝ) else 0) + w2.share 1 2 1 x
    rw [g2, v4_2, cl_of_mem ⟨hx0, hx1⟩]
    simp
  other x _ b _ _ hb hu := by
    rw [Finset.mem_singleton] at hu
    fin_cases b
    · exact absurd rfl hb
    · show (0 : ℝ) = if (1 : B4) = 2 then -50 else 0
      simp
    · exact absurd rfl hu
    · show (0 : ℝ) = if (3 : B4) = 2 then -50 else 0
      simp

/-- **The users' condition is needed** for `OneWork.insufficient_not_justified`: in Model N2 it fails (the user would
pay more than the work is worth to it), and the law with no protection is justified. -/
theorem n2_zero_justified :
    w2.share 1 2 1 w2.least < 0 ∧ CN2.Justified (ipL hg2 0) := by
  have hm0 : ¬ w2.Made 0 := by unfold Work.Made; norm_num [w2]
  refine ⟨by rw [share_of_made (least_made (by norm_num [w2])), w2_least]; norm_num, ?_⟩
  have hcl0 : cl 0 = 0 := cl_of_mem ⟨le_rfl, zero_le_one⟩
  have hg20 : g2 0 = v4 0 0 (-50) 0 := by
    rw [g2, hcl0, creatorGain_of_not_made hm0, share_of_not_made hm0, add_zero]
  refine justified0 hg2 ⟨le_rfl, zero_le_one⟩ (t := -50) (fun b => ?_) (fun θ hθ => ?_)
  · rw [hg20]
    exact v4_ge (by norm_num) (by norm_num) le_rfl (by norm_num) b
  · by_cases hm : w2.Made θ
    · refine Or.inr ⟨2, ?_⟩
      rw [g2, v4_2, cl_of_mem hθ, share_of_made hm]
      have := (made_iff_least (by norm_num [w2]) hθ.1).1 hm
      rw [w2_least] at this
      linarith
    · refine Or.inl fun b => ?_
      rw [g2, cl_of_mem hθ, creatorGain_of_not_made hm, share_of_not_made hm, add_zero, hg20]

/-! ### Model 2: later generations shorten the term (c) -/

/-- Model 2's works, counting the later generation: work A (value 3, cost 1, profit 4) and work B (value 2, cost 1,
profit 2), each with deadweight loss 2: 1 borne by the user, 1 by the later generation, whose follow-on each right
holds up. -/
def wA : Work := ⟨3, 0, 1, 4, 2⟩
def wB : Work := ⟨2, 0, 1, 2, 2⟩
/-- The same works counting the present generation only (deadweight loss 1). -/
def wAp : Work := ⟨3, 0, 1, 4, 1⟩
def wBp : Work := ⟨2, 0, 1, 2, 1⟩

/-- Welfare in Model 2: the creating individual makes both works; the user and the later individual get their
shares. -/
noncomputable def g3 (x : ℝ) : B4 → ℝ :=
  v4 (wA.creatorGain (cl x) + wB.creatorGain (cl x)) 0 (wA.share 3 4 1 (cl x) + wB.share 2 2 1 (cl x))
    (wA.share 0 0 1 (cl x) + wB.share 0 0 1 (cl x))

/-- Model 2's welfare stays within the bounds. -/
theorem hg3 : Bounded g3 := by
  intro x b
  have ca := creatorGain_bounds (w := wA) (by norm_num [wA]) (by norm_num [wA]) (by norm_num [wA]) (cl_le_one x)
  have cb := creatorGain_bounds (w := wB) (by norm_num [wB]) (by norm_num [wB]) (by norm_num [wB]) (cl_le_one x)
  have ea : wA.own + wA.prof = 4 := by norm_num [wA]
  have eb : wB.own + wB.prof = 2 := by norm_num [wB]
  have sa := share_bounds (w := wA) (v := 3) (p := 4) (e := 1) (lo := -2) (hi := 3) (by norm_num) (cl_nonneg x)
    (cl_le_one x) (by norm_num) (by norm_num) (by norm_num) le_rfl
  have sb := share_bounds (w := wB) (v := 2) (p := 2) (e := 1) (lo := -1) (hi := 2) (by norm_num) (cl_nonneg x)
    (cl_le_one x) (by norm_num) (by norm_num) (by norm_num) le_rfl
  have la := share_bounds (w := wA) (v := 0) (p := 0) (e := 1) (lo := -1) (hi := 0) (by norm_num) (cl_nonneg x)
    (cl_le_one x) (by norm_num) (by norm_num) le_rfl le_rfl
  have lb := share_bounds (w := wB) (v := 0) (p := 0) (e := 1) (lo := -1) (hi := 0) (by norm_num) (cl_nonneg x)
    (cl_le_one x) (by norm_num) (by norm_num) le_rfl le_rfl
  exact v4_bounds ⟨by linarith [ca.1, cb.1], by linarith [ca.2, cb.2]⟩ ⟨by norm_num, by norm_num⟩
    ⟨by linarith [sa.1, sb.1], by linarith [sa.2, sb.2]⟩ ⟨by linarith [la.1, lb.1], by linarith [la.2, lb.2]⟩ b

/-- In Model 2 the beings' total is the two works' surplus, the later generation's hold-up included. -/
theorem g3_sum {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : ∑ b, g3 x b = 0 + (wA.surplus x + wB.surplus x) := by
  rw [g3, v4_sum, cl_of_mem hx]
  have ha := wA.creatorGain_add_shares (v₁ := 3) (v₂ := 0) (p₁ := 4) (p₂ := 0) (e₁ := 1) (e₂ := 1)
    (by norm_num [wA]) (by norm_num [wA]) (by norm_num [wA]) x
  have hb := wB.creatorGain_add_shares (v₁ := 2) (v₂ := 0) (p₁ := 2) (p₂ := 0) (e₁ := 1) (e₂ := 1)
    (by norm_num [wB]) (by norm_num [wB]) (by norm_num [wB]) x
  linarith

/-- **Model 2**, with transfers (among all, the later generation included). -/
noncomputable abbrev C2 : Contract world := polC ℝ (feasT (Set.Icc 0 1) g3) 0 (fun _ => 0) 0 (fun _ _ => True)

/-- `PolicyFamily` holds in Model 2. -/
theorem m2_family :
    PolicyFamily C2 Finset.univ (Set.Icc 0 1) (ipL hg3) Prod.fst (fun x => wA.surplus x + wB.surplus x)
      (fun _ => 0) :=
  familyT hg3 fun _ hx => g3_sum hx

/-- Work A is made from the term `1/4` on. -/
theorem wA_made {x : ℝ} : wA.Made x ↔ 1 / 4 ≤ x := made_iff_num (by norm_num [wA]) (by norm_num [wA])
/-- Work B is made from the term `1/2` on. -/
theorem wB_made {x : ℝ} : wB.Made x ↔ 1 / 2 ≤ x := made_iff_num (by norm_num [wB]) (by norm_num [wB])
/-- Work A (present-generation view) is made from the term `1/4` on. -/
theorem wAp_made {x : ℝ} : wAp.Made x ↔ 1 / 4 ≤ x := made_iff_num (by norm_num [wAp]) (by norm_num [wAp])
/-- Work B (present-generation view) is made from the term `1/2` on. -/
theorem wBp_made {x : ℝ} : wBp.Made x ↔ 1 / 2 ≤ x := made_iff_num (by norm_num [wBp]) (by norm_num [wBp])

/-- Counting the later generation, the term `1/4` (work A's break-even) is the unique optimum. -/
theorem m2_unique (x : ℝ) (_hx : x ∈ Set.Icc (0 : ℝ) 1) (hne : x ≠ 1 / 4) :
    wA.surplus x + wB.surplus x < wA.surplus (1 / 4) + wB.surplus (1 / 4) := by
  have e : wA.surplus (1 / 4) + wB.surplus (1 / 4) = 3 / 2 := by
    rw [surplus_of_made (wA_made.2 le_rfl), surplus_of_not_made (fun h => by have := wB_made.1 h; norm_num at this)]
    norm_num [wA]
  rw [e]
  by_cases ha : wA.Made x <;> by_cases hb : wB.Made x
  · rw [surplus_of_made ha, surplus_of_made hb]
    have := wB_made.1 hb
    simp only [wA, wB]
    linarith
  · rw [surplus_of_made ha, surplus_of_not_made hb]
    have h1 := wA_made.1 ha
    have h2 : 1 / 4 < x := lt_of_le_of_ne h1 (Ne.symm hne)
    simp only [wA]
    linarith
  · exact absurd (wA_made.2 (by linarith [wB_made.1 hb])) ha
  · rw [surplus_of_not_made ha, surplus_of_not_made hb]
    norm_num

/-- **(c) In Model 2 every justified law has the term `1/4`.** -/
theorem m2_justified_term {l : C2.Law} (h : C2.Justified l) : l.1 = 1 / 4 :=
  m2_family.justified_unique (shareableT hg3) h ⟨by norm_num, by norm_num⟩ fun x hx hne => m2_unique x hx hne

/-- In Model 2 a justified law exists. -/
theorem m2_exists : C2.Justified (eqL hg3 (1 / 4)) := by
  refine eqJustified hg3 ⟨by norm_num, by norm_num⟩ fun θ hθ => ?_
  rw [g3_sum hθ, g3_sum ⟨by norm_num, by norm_num⟩]
  by_cases h : θ = 1 / 4
  · rw [h]
  · linarith [m2_unique θ hθ h]

/-- **(c) The present generation alone would choose the longer term `1/2`** (work B's break-even): it does not bear
the hold-up of the follow-on. -/
theorem m2_present_optimum :
    (∀ x ∈ Set.Icc (0 : ℝ) 1, wAp.surplus x + wBp.surplus x ≤ wAp.surplus (1 / 2) + wBp.surplus (1 / 2)) ∧
      wAp.surplus (1 / 4) + wBp.surplus (1 / 4) < wAp.surplus (1 / 2) + wBp.surplus (1 / 2) := by
  have e : wAp.surplus (1 / 2) + wBp.surplus (1 / 2) = 2 := by
    rw [surplus_of_made (wAp_made.2 (by norm_num)), surplus_of_made (wBp_made.2 le_rfl)]
    norm_num [wAp, wBp]
  refine ⟨fun x hx => ?_, ?_⟩
  · rw [e]
    by_cases ha : wAp.Made x <;> by_cases hb : wBp.Made x
    · rw [surplus_of_made ha, surplus_of_made hb]
      have := wBp_made.1 hb
      simp only [wAp, wBp]
      linarith
    · rw [surplus_of_made ha, surplus_of_not_made hb]
      have := wAp_made.1 ha
      simp only [wAp]
      linarith
    · exact absurd (wAp_made.2 (by linarith [wBp_made.1 hb])) ha
    · rw [surplus_of_not_made ha, surplus_of_not_made hb]
      norm_num
  · rw [e, surplus_of_made (wAp_made.2 le_rfl),
      surplus_of_not_made (fun h => by have := wBp_made.1 h; norm_num at this)]
    norm_num [wAp]

/-- **(c) The longer term harms the later generation**: its welfare is `-1/4` under the term `1/4` and `-1` under
`1/2`. -/
theorem m2_later_harmed : g3 (1 / 2) 3 < g3 (1 / 4) 3 := by
  rw [g3, g3, v4_3, v4_3, cl_of_mem ⟨by norm_num, by norm_num⟩, cl_of_mem ⟨by norm_num, by norm_num⟩]
  unfold Work.share Work.Made
  norm_num [wA, wB]

/-! ### Model 3: protection by need, whoever the creator is (d) -/

/-- A work whose data are small enough for the models' bounds. -/
structure Small (w : Work) : Prop where
  val_nonneg : 0 ≤ w.val
  val_le : w.val ≤ 4
  own_nonneg : 0 ≤ w.own
  own_le : w.own ≤ 3
  cost_nonneg : 0 ≤ w.cost
  cost_le : w.cost ≤ 3
  prof_pos : 0 < w.prof
  prof_le : w.prof ≤ 3
  dwl_nonneg : 0 ≤ w.dwl
  dwl_le : w.dwl ≤ 3

/-- A small work's users' gain lies in `[-6, 4]` for terms in `[0, 1]`. -/
theorem Small.usersGain_bounds {w : Work} (h : Small w) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    -6 ≤ w.usersGain y ∧ w.usersGain y ≤ 4 :=
  share_bounds (by linarith [h.prof_pos, h.dwl_nonneg]) hy0 hy1 (by norm_num)
    (by linarith [h.val_nonneg, h.prof_le, h.dwl_le]) (by norm_num) h.val_le

/-- A small work's creator's gain lies in `[0, 6]` for terms at most perpetuity. -/
theorem Small.creatorGain_bounds {w : Work} (h : Small w) {y : ℝ} (hy1 : y ≤ 1) :
    0 ≤ w.creatorGain y ∧ w.creatorGain y ≤ 6 := by
  have := Models.creatorGain_bounds h.prof_pos.le h.cost_nonneg h.own_nonneg hy1
  exact ⟨this.1, by linarith [this.2, h.own_le, h.prof_le]⟩

/-- The two works of Model 3: the individual's (being 0) and the AI's (being 1). -/
def wk2 (wh wa : Work) : Fin 2 → Work := ![wh, wa]

/-- Model 3's policies: a term for each work. -/
def TF : Set (Fin 2 → ℝ) := {τ | ∀ i, τ i ∈ Set.Icc 0 1}

/-- Welfare in Model 3: each creator gets its gain from its own work under its term; the user gets both users'
gains. -/
noncomputable def g4 (wh wa : Work) (τ : Fin 2 → ℝ) : B4 → ℝ :=
  v4 (wh.creatorGain (cl (τ 0))) (wa.creatorGain (cl (τ 1))) (wh.usersGain (cl (τ 0)) + wa.usersGain (cl (τ 1))) 0

/-- Model 3's welfare stays within the bounds. -/
theorem g4_bounded {wh wa : Work} (hh : Small wh) (ha : Small wa) : Bounded (g4 wh wa) := by
  intro τ b
  have ch := hh.creatorGain_bounds (cl_le_one (τ 0))
  have ca := ha.creatorGain_bounds (cl_le_one (τ 1))
  have uh := hh.usersGain_bounds (cl_nonneg (τ 0)) (cl_le_one (τ 0))
  have ua := ha.usersGain_bounds (cl_nonneg (τ 1)) (cl_le_one (τ 1))
  exact v4_bounds ⟨by linarith [ch.1], by linarith [ch.2]⟩ ⟨by linarith [ca.1], by linarith [ca.2]⟩
    ⟨by linarith [uh.1, ua.1], by linarith [uh.2, ua.2]⟩ ⟨by norm_num, by norm_num⟩ b

/-- In Model 3 the beings' total is the two works' surplus under their terms. -/
theorem g4_sum {wh wa : Work} {τ : Fin 2 → ℝ} (hτ : τ ∈ TF) :
    ∑ b, g4 wh wa τ b = 0 + Work.ruleTotal (wk2 wh wa) τ := by
  rw [g4, v4_sum, Work.ruleTotal, Fin.sum_univ_two, cl_of_mem (hτ 0), cl_of_mem (hτ 1)]
  show _ = 0 + (wh.surplus (τ 0) + wa.surplus (τ 1))
  rw [surplus_eq, surplus_eq]
  ring

/-- **Model 3**: an individual and an AI each create a work; each work can get its own term; transfers. The kinds of
the creators (`kindM 0 = human`, `kindM 1 = ai`) enter nowhere. -/
noncomputable abbrev C3 (wh wa : Work) : Contract world :=
  polC (Fin 2 → ℝ) (feasT TF (g4 wh wa)) 0 (fun _ => 0) 0 (fun _ _ => True)

/-- `PolicyFamily` holds in Model 3. -/
theorem m3_family {wh wa : Work} (hh : Small wh) (ha : Small wa) :
    PolicyFamily (C3 wh wa) Finset.univ TF (ipL (g4_bounded hh ha)) Prod.fst (Work.ruleTotal (wk2 wh wa))
      (fun _ => 0) :=
  familyT (g4_bounded hh ha) fun _ hτ => g4_sum hτ

/-- **(d) In Model 3 every justified law gives each work its least sufficient term**, the individual's and the AI's
alike. -/
theorem m3_terms {wh wa : Work} (hh : Small wh) (ha : Small wa) (uh : wh.UniqueOpt) (ua : wa.UniqueOpt)
    {l : (C3 wh wa).Law} (h : (C3 wh wa).Justified l) : l.1 0 = wh.least ∧ l.1 1 = wa.least := by
  have e := (m3_family hh ha).justified_need (shareableT (g4_bounded hh ha)) h fun i => by
    fin_cases i
    exacts [uh, ua]
  exact ⟨congrFun e 0, congrFun e 1⟩

/-- In Model 3 a justified law exists. -/
theorem m3_exists {wh wa : Work} (hh : Small wh) (ha : Small wa) (uh : wh.UniqueOpt) (ua : wa.UniqueOpt) :
    (C3 wh wa).Justified (eqL (g4_bounded hh ha) fun i => (wk2 wh wa i).least) := by
  have hu : ∀ i, (wk2 wh wa i).UniqueOpt := fun i => by
    fin_cases i
    exacts [uh, ua]
  have hmem : (fun i => (wk2 wh wa i).least) ∈ TF := fun i =>
    ⟨least_nonneg, least_le_one (hu i).prof_pos (hu i).le_one⟩
  refine eqJustified (g4_bounded hh ha) hmem fun τ hτ => ?_
  rw [g4_sum hτ, g4_sum hmem]
  linarith [need_rule_optimal (wk2 wh wa) hu (τ := τ) fun i => (hτ i).1]

/-- A work that needs protection: value 4, no own return, cost 1, profit 2, deadweight loss 1 (least term `1/2`). -/
def wNeed : Work := ⟨4, 0, 1, 2, 1⟩
/-- A work that would be made anyway: the same, but its own return (the controller's own use) covers its cost. -/
def wAnyway : Work := ⟨4, 1, 1, 2, 1⟩

/-- The work that needs protection is small. -/
theorem wNeed_small : Small wNeed := by constructor <;> norm_num [wNeed]
/-- The work made anyway is small. -/
theorem wAnyway_small : Small wAnyway := by constructor <;> norm_num [wAnyway]

/-- The work that needs protection has least sufficient term `1/2`. -/
theorem wNeed_least : wNeed.least = 1 / 2 := by
  rw [least_eq (by norm_num [wNeed]) (by norm_num [wNeed])]
  norm_num [wNeed]

/-- The work made anyway has least sufficient term `0`. -/
theorem wAnyway_least : wAnyway.least = 0 := least_eq_zero (by norm_num [wAnyway]) (by norm_num [wAnyway])

/-- The work that needs protection has a unique optimal term in `[0, 1]`. -/
theorem wNeed_unique : wNeed.UniqueOpt :=
  ⟨by norm_num [wNeed], by norm_num [wNeed], by rw [wNeed_least]; norm_num [wNeed], by norm_num [wNeed]⟩

/-- The work made anyway has a unique optimal term in `[0, 1]` (none). -/
theorem wAnyway_unique : wAnyway.UniqueOpt :=
  ⟨by norm_num [wAnyway], by norm_num [wAnyway], by rw [wAnyway_least]; norm_num [wAnyway], by norm_num [wAnyway]⟩

/-- **(d) The AI whose work would be made anyway gets no exclusive right; the individual who needs one gets `1/2`.** -/
theorem m3_ai_anyway {l : (C3 wNeed wAnyway).Law} (h : (C3 wNeed wAnyway).Justified l) :
    l.1 0 = 1 / 2 ∧ l.1 1 = 0 := by
  have := m3_terms wNeed_small wAnyway_small wNeed_unique wAnyway_unique h
  rw [wNeed_least, wAnyway_least] at this
  exact this

/-- **(d) Kind is never the ground: swap the needs and the terms swap.** The AI that needs protection gets `1/2`; the
individual whose work would be made anyway gets none. -/
theorem m3_swapped {l : (C3 wAnyway wNeed).Law} (h : (C3 wAnyway wNeed).Justified l) :
    l.1 0 = 0 ∧ l.1 1 = 1 / 2 := by
  have := m3_terms wAnyway_small wNeed_small wAnyway_unique wNeed_unique h
  rw [wNeed_least, wAnyway_least] at this
  exact this

/-- **(d) Same need, same term**: when the individual's and the AI's works have the same data, every justified law
gives them the same term. -/
theorem m3_same {w : Work} (hw : Small w) (hu : w.UniqueOpt) {l : (C3 w w).Law} (h : (C3 w w).Justified l) :
    l.1 0 = l.1 1 := by
  have := m3_terms hw hw hu hu h
  rw [this.1, this.2]

/-! ### Model 4: prize or exclusive right (b) -/

/-- Welfare in Model 4. Policy `true`: the exclusive right with the least sufficient term. Policy `false`: a prize of
`C - u` paid from general revenue by the user as taxpayer, at cost `1 + ex` per unit (an informed, good funder). -/
noncomputable def g5 (w : Work) (ex : ℝ) (θ : Bool) : B4 → ℝ :=
  if θ then v4 (w.creatorGain w.least) 0 (w.usersGain w.least) 0
  else v4 0 0 (w.val - (1 + ex) * (w.cost - w.own)) 0

/-- The policies' surpluses. -/
noncomputable def S5 (w : Work) (ex : ℝ) (θ : Bool) : ℝ :=
  if θ then w.surplus w.least else w.prizeSurplus ex 0 (w.leastPrize 0)

/-- Model 4's welfare stays within the bounds. -/
theorem g5_bounded {w : Work} {ex : ℝ} (hw : Small w) (hex0 : 0 ≤ ex) (hex1 : ex ≤ 1) (hu : w.own ≤ w.cost)
    (h1 : w.cost - w.own ≤ w.prof) : Bounded (g5 w ex) := by
  intro θ b
  have hl0 : 0 ≤ w.least := least_nonneg
  have hl1 := least_le_one hw.prof_pos h1
  cases θ
  · show -60 ≤ v4 0 0 (w.val - (1 + ex) * (w.cost - w.own)) 0 b ∧ v4 0 0 (w.val - (1 + ex) * (w.cost - w.own)) 0 b ≤ 10
    have h3 : (1 + ex) * (w.cost - w.own) ≤ 6 := by nlinarith [hw.cost_le, hw.own_nonneg]
    have h4 : 0 ≤ (1 + ex) * (w.cost - w.own) := mul_nonneg (by linarith) (by linarith)
    exact v4_bounds ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      ⟨by linarith [hw.val_nonneg], by linarith [hw.val_le]⟩ ⟨by norm_num, by norm_num⟩ b
  · show -60 ≤ v4 (w.creatorGain w.least) 0 (w.usersGain w.least) 0 b ∧
      v4 (w.creatorGain w.least) 0 (w.usersGain w.least) 0 b ≤ 10
    have hc := hw.creatorGain_bounds hl1
    have hug := hw.usersGain_bounds hl0 hl1
    exact v4_bounds ⟨by linarith [hc.1], by linarith [hc.2]⟩ ⟨by norm_num, by norm_num⟩
      ⟨by linarith [hug.1], by linarith [hug.2]⟩ ⟨by norm_num, by norm_num⟩ b

/-- In Model 4 the beings' total is the instrument's surplus. -/
theorem g5_sum {w : Work} {ex : ℝ} (θ : Bool) : ∑ b, g5 w ex θ b = 0 + S5 w ex θ := by
  cases θ
  · show ∑ b, v4 0 0 (w.val - (1 + ex) * (w.cost - w.own)) 0 b = 0 + w.prizeSurplus ex 0 (w.leastPrize 0)
    rw [v4_sum, prizeSurplus_leastPrize zero_lt_one]
    simp only [sub_zero, div_one]
    ring
  · show ∑ b, v4 (w.creatorGain w.least) 0 (w.usersGain w.least) 0 b = 0 + w.surplus w.least
    rw [v4_sum, surplus_eq]
    ring

/-- **Model 4**: one work, two instruments, transfers. -/
noncomputable abbrev C4 (w : Work) (ex : ℝ) : Contract world :=
  polC Bool (feasT Set.univ (g5 w ex)) 0 (fun _ => 0) 0 (fun _ _ => True)

/-- **(b) In Model 4 the veil chooses the prize exactly when `ex · π < d`** (an informed, good funder; `q = 0`), and the
exclusive right when `ex · π > d`. -/
theorem m4_instrument {w : Work} {ex : ℝ} (hw : Small w) (hex0 : 0 ≤ ex) (hex1 : ex ≤ 1) (hu : w.own < w.cost)
    (h1 : w.cost - w.own ≤ w.prof) (hne : ex * w.prof ≠ w.dwl) {l : (C4 w ex).Law} (h : (C4 w ex).Justified l) :
    l.1 = false ↔ ex * w.prof < w.dwl := by
  have hg := g5_bounded hw hex0 hex1 hu.le h1
  have hF : PolicyFamily (C4 w ex) Finset.univ Set.univ (ipL hg) Prod.fst (S5 w ex) (fun _ => 0) :=
    familyT hg fun θ _ => g5_sum θ
  have hS := shareableT (ΘF := Set.univ) (cr := 0) (ret := fun _ => 0) (cost := 0) (fr := fun _ _ => True) hg
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hp : S5 w ex true < S5 w ex false := by
      show w.surplus w.least < w.prizeSurplus ex 0 (w.leastPrize 0)
      exact (prize_better_iff hw.prof_pos zero_lt_one hu).2 (by rw [sub_zero, mul_one]; exact hlt)
    have e := hF.justified_unique hS h (θs := false) trivial fun θ _ hθ => by
      cases θ
      · exact absurd rfl hθ
      · exact hp
    exact ⟨fun _ => hlt, fun _ => e⟩
  · have hr : S5 w ex false < S5 w ex true := by
      show w.prizeSurplus ex 0 (w.leastPrize 0) < w.surplus w.least
      exact (right_better_iff hw.prof_pos zero_lt_one hu).2 (by rw [sub_zero, mul_one]; exact hgt)
    have e := hF.justified_unique hS h (θs := true) trivial fun θ _ hθ => by
      cases θ
      · exact hr
      · exact absurd rfl hθ
    rw [e]
    exact ⟨fun h' => absurd h' (by decide), fun h' => absurd h' (not_lt.2 hgt.le)⟩

/-- **(b) A low excess burden: the prize** (`ex = 1/4`, `d/π = 1/2`). -/
theorem m4_prize {l : (C4 wNeed (1 / 4)).Law} (h : (C4 wNeed (1 / 4)).Justified l) : l.1 = false :=
  (m4_instrument wNeed_small (by norm_num) (by norm_num) (by norm_num [wNeed]) (by norm_num [wNeed])
    (by norm_num [wNeed]) h).2 (by norm_num [wNeed])

/-- **(b) A high excess burden: the exclusive right** (`ex = 1`, `d/π = 1/2`). -/
theorem m4_right {l : (C4 wNeed 1).Law} (h : (C4 wNeed 1).Justified l) : l.1 = true := by
  have := m4_instrument wNeed_small (by norm_num) (by norm_num) (by norm_num [wNeed]) (by norm_num [wNeed])
    (by norm_num [wNeed]) h
  cases hl : l.1
  · exact absurd (this.1 hl) (by norm_num [wNeed])
  · rfl

/-! ### Model 5: fair use (e) -/

/-- Welfare in Model 5: Model 1's work under its least sufficient term `1/2`. Policy `true` exempts a non-rival use by
the user (being 2) that takes no sale: it recovers `g x = 1 · 1/2` of deadweight loss for the user and nothing changes
for anyone else. -/
noncomputable def g6 (θ : Bool) : B4 → ℝ :=
  v4 (w1.creatorGain (1 / 2)) 0 (w1.share 4 2 1 (1 / 2) + if θ then 1 / 2 else 0) (w1.share 1 0 1 (1 / 2))

/-- Model 5's welfare stays within the bounds. -/
theorem hg6 : Bounded g6 := by
  intro θ b
  have hc := creatorGain_bounds (w := w1) (by norm_num [w1]) (by norm_num [w1]) (by norm_num [w1])
    (show (1 / 2 : ℝ) ≤ 1 by norm_num)
  have e1 : w1.own + w1.prof = 2 := by norm_num [w1]
  have hs2 := share_bounds (w := w1) (v := 4) (p := 2) (e := 1) (y := 1 / 2) (lo := 0) (hi := 4) (by norm_num)
    (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num) le_rfl
  have hs3 := share_bounds (w := w1) (v := 1) (p := 0) (e := 1) (y := 1 / 2) (lo := 0) (hi := 1) (by norm_num)
    (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num) le_rfl
  have hθ : (0 : ℝ) ≤ (if θ then 1 / 2 else 0) ∧ (if θ then (1 / 2 : ℝ) else 0) ≤ 1 / 2 := by
    cases θ <;> norm_num
  exact v4_bounds ⟨by linarith [hc.1], by linarith [hc.2]⟩ ⟨by norm_num, by norm_num⟩
    ⟨by linarith [hs2.1, hθ.1], by linarith [hs2.2, hθ.2]⟩ ⟨by linarith [hs3.1], by linarith [hs3.2]⟩ b

/-- **Model 5**: the use is a liberty of the user (`fr`), restricted under policy `false`; no transfers. -/
noncomputable abbrev C5 : Contract world :=
  polC Bool (feas0 Set.univ g6) 0 (fun _ => 0) 0 (fun θ b => θ = true ∨ b ≠ 2)

/-- `HarmlessUse` is consistent (Model 5). -/
theorem m5_harmless : HarmlessUse C5 (ipL hg6 false) (ipL hg6 true) 2 where
  feasible := ⟨trivial, fun _ => rfl⟩
  others _ b hb := by
    show g6 true b = g6 false b
    fin_cases b
    · rfl
    · rfl
    · exact absurd rfl hb
    · rfl
  gain_le _ := by
    show g6 false 2 ≤ g6 true 2
    rw [g6, g6, v4_2, v4_2]
    norm_num
  gain := ⟨0, by
    show g6 false 2 < g6 true 2
    rw [g6, g6, v4_2, v4_2]
    norm_num⟩

/-- **(e) In Model 5 forbidding the harmless use is not justified.** -/
theorem m5_not_justified : ¬ C5.Justified (ipL hg6 false) := m5_harmless.not_justified

/-- The lift of the restriction: the law with the exception. -/
theorem m5_lift : C5.IsLift fun _ _ _ => ipL hg6 true :=
  ⟨fun _ _ _ => Or.inl rfl, fun _ _ _ _ _ _ => Or.inl rfl⟩

/-- **(e) In Model 5 forbidding the harmless use breaks the derived form of P7** (`ExAnteFreedom`), whoever can judge
their own good. -/
theorem m5_not_freedom (compt : Fin 2 → B4 → Prop) :
    ¬ C5.ExAnteFreedom compt (fun _ _ _ => ipL hg6 true) (ipL hg6 false) :=
  m5_harmless.not_exAnteFreedom (x := ()) fun h => by
    rcases h with h | h
    · exact Bool.false_ne_true h
    · exact h rfl

/-- **(e) In Model 5 the law with the exception is justified.** -/
theorem m5_justified : C5.Justified (ipL hg6 true) := by
  refine justified0 hg6 trivial (t := -60) (fun b => (hg6 true b).1) fun θ _ => Or.inl fun b => ?_
  cases θ
  · fin_cases b
    · exact le_rfl
    · exact le_rfl
    · show g6 false 2 ≤ g6 true 2
      rw [g6, g6, v4_2, v4_2]
      norm_num
    · exact le_rfl
  · exact le_rfl

end Models

/-! ## Statutory licences (from `Lex.IPII`) -/

/-- **A statutory licence.** The use is free of the creator's veto, and the user pays the creator the fee `f` per
unit of the term; the use takes the sales `δ` and frees the deadweight loss `g`. -/
def licensed (w : Work) (δ g f : ℝ) : Work := { w with prof := w.prof - δ + f, dwl := w.dwl - g }

/-- **A licence whose fee equals the sales taken is, for the incentive and the surplus, a use that takes no sale**
(clean). -/
theorem licensed_full (w : Work) (δ g : ℝ) : licensed w δ g δ = w.withException 0 g := by
  simp [licensed, Work.withException]

end Lex.IP
