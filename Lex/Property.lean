/-
Lex.Property: property, the commons, Coase, environmental trusteeship, takings, data. Civil-law chapter. It imports
`Lex.Axioms` only.

Premises: the veil (`Contract.Justified`, later generations included), G (every actor, officials included, is bad
with the same chance, and nobody can tell ex ante who is bad), I (self-interest: I1, I2), the environment axioms
E1–E3 (the welfare tables of the models satisfy them), and the code's principles: markets after a
redistribution of starting endowments, regulation only where markets fail, the sustainability floor. "Every chooser"
means every increasing concave valuation (Rawls and Harsanyi at once); where a result holds for fewer choosers, it
says which.

**What is derived.**

§0 Bridges (general axiom system, every chooser). Proved here first; they moved to the core
(namespace `Lex.Contract`, the same statements), and this module uses the core's.
- `superior_of_equalize`: giving the members of a group with equal chances, state by state, one common level that is
  at least their mean welfare is weakly preferred by every chooser (Jensen), and strictly by the maximin-type chooser
  `min (·, m s₀)` where some member was below it.
- `not_justified_of_redistribution`, `not_justified_of_surplus`: under premise R (`Redistributable`: the
  redistribution of starting endowments can add any budget-balanced lump-sum transfers among a group to a law), a law
  whose group total a feasible law beats, with everyone else no worse off, is not justified.
  `redistributable_of_transfers`, `transfers_iff_redistributable`: premise R for every feasible law is exactly the
  core's one transfers premise (`Contract.Transfers`).
- `chance_eq_of_human`: two individuals have the same chance behind the veil, whatever their generations.

§1 (a) **The tragedy of the commons.** Clean model: users `G` choose efforts `e i ≥ 0`; the resource yields `A X` per
unit of total effort `X` (the average yield, falling with crowding: the total yield `X · A X` is concave in the
standard case), a unit of effort costs `c`, a user gets `e i · (A X - c)`; the social surplus is `S X = X · (A X - c)`.
- `overuse` (no calculus): if `A` is strictly decreasing, in every Nash equilibrium in which some user faces positive
  use by the others, the total effort is at least the efficient total.
- `nash_foc`, `nash_all_active`, `open_access_inefficient`, `strict_overuse`: with `A` differentiable and crowding
  (`A' < 0`) at the equilibrium total and two users, every user is active, the equilibrium wastes surplus
  (`S X_N < S X*`), and the total is strictly above the efficient total.
- `one_user_efficient`: a single user, i.e. a sole owner, chooses an efficient total: the tragedy needs two users.
- Rights restore efficiency. `quota_best` (no calculus): under quotas summing to the efficient total, filling one's
  quota is a best response to the others filling theirs; the quota total is efficient whatever the quotas'
  distribution, so trading quotas only redistributes. `monotoneOn_of_concaveOn` supplies its hypothesis.
  `proportional_quota_ge`, `proportional_quota_gt`: quotas allocated in proportion to open-access use leave every
  user at least as well off, and every active user strictly better off.
- `linear_efficient`, `linear_nash`, `linear_overuse`: the linear case `A X = a - b X`: `X* = (a - c)/(2b)`, a
  symmetric equilibrium effort `(a - c)/((n + 1) b)`, overuse for `n ≥ 2`, and the surplus lost is
  `(a - c)² (n - 1)² / (4 b (n + 1)²) > 0`.
- From the veil (every chooser): premise `Commons`. `Commons.paretoBetter`, `quotas_superior`,
  `openAccess_not_justified`: the law with tradable quotas allocated in proportion to use is better for some being
  and worse for none than open access, so the veil rejects open access whenever that rights regime is feasible. No
  redistribution premise is needed: the quota rent is the compensation.

§2 (b) **Coase.** Clean model: two parties, outcomes of any type, money transfers.
- `coase`: every efficient bargain maximizes the joint surplus, whatever the disagreement point, i.e. whatever the
  initial assignment of the right; `coase_exists`: an efficient bargain exists (the equal split of the gain);
  `holder_gains`: the assignment changes only the distribution (the holder of the right does at least as well).
- `reached`: with bargaining costs `τ` the parties move from the default to the efficient outcome only if the gain
  exceeds `τ`. `reached_zero` (no cost: efficient whatever the default); `reached_lt`, `assignment_matters` (with
  `τ > 0` the assignment whose default is efficient gives strictly more); `right_to_higher_value` (the nuisance case:
  the right to the party who values it more); `cheaper_avoider` (the burden of avoiding harm on the cheaper avoider);
  `reached_absent` (a party that cannot bargain at all, such as a later generation, leaves the default standing).
- From the veil, under premise R: `coase_veil`, `right_to_higher_value_veil` (every chooser): with positive
  transaction costs, a law whose assignment has an inefficient default is not justified. `coase_zero_tc_veil` (every
  chooser): with zero transaction costs, the redistribution turns one assignment into the exact welfare profile of the
  other, so the assignment is a matter of distribution only, and the redistribution of starting endowments, not the
  assignment, handles distribution.

§3 (c) **Environmental property across generations.**
- Clean: `owner_takes_all`: an owner of an exhaustible resource whose payoff rises with its own take leaves nothing;
  `bequest_takes_half`: a partial bequest motive (weight `β < 1` on the next generation) still takes at least half.
- From the veil: premise `PresentOwnership`. `PresentOwnership.runs_down` (I1, I2): in some state the present owner
  takes everything; `trusteeship_superior`: the law that holds the resource in trust for both generations, sharing it
  equally, is superior (every chooser weakly, the maximin-type chooser strictly; the utilitarian is indifferent when
  `u` is linear, as in the model, and strictly prefers the trust when `u` is strictly concave, which is not stated
  separately here); `presentOwnership_not_justified`. Later generations cannot bid, so the Coase bargain cannot happen
  (`reached_absent`): their right must be held for them. The level the trust keeps is Lex.Environment's
  sustainability floor (the cascade's floor step; there E4 for good is derived, strong E4 is not, and Solow's floor is
  a tie-break). The trustee is Lex.Representation's: by G it may be bad, so it gets standing to
  sue and a veto confined to breaches of the floor, under judicial review, and no votes. Both are cited in words, not
  imported.

§4 (d) **Takings.**
- Clean: `compensation_efficient_iff`: an official who weighs a project's public value against what its budget pays
  the owner takes exactly when the value exceeds the owner's value, for every project, iff it pays the owner's value;
  `uncompensated_overtakes`: uncompensated, it takes some projects worth less than the property.
- From the veil: premise `Takings` (owners with equal chances; the official an actor, so bad with positive chance by
  G2; a bad official takes whatever the rule). With equal starting positions (the redistribution),
  `compensation_superior` (every chooser weakly; the maximin-type chooser strictly, in a state in which the official is
  bad) and `uncompensated_not_justified`; `bad_official_harms_target`: without compensation a bad official's taking
  leaves its target strictly below its compensated level. Efficiency: the compensated rule takes exactly the
  projects worth more than the property, except a bad official's, whose cost then falls on the public, not on the
  target.

§5 (e) **Data and information goods.**
- Non-rival information: `exclusion_loss`, `exclusion_loss_strict`: once a non-rival good exists, an exclusive right
  priced at `p` loses the value of every user who values it below `p`; `exclusion_not_justified` (every chooser,
  premise R): ex post the veil rejects exclusion in favour of open access with the creator rewarded by a lump sum. Ex
  ante the incentive to create matters: that trade-off (the term, prizes, AI-made works) is Lex.IP's.
- Personal data: `harmful_use`, `beneficial_use`, `control_minus_free`: the subject's control right (consent at a
  cost `τc` per use) against free use (stopping a harmful use costs `τs`): control gains `min (h - v) τs` on each
  harmful use and loses `min (v - h) τc` on each beneficial use; `control_dominates`: with costless consent, control is
  never worse, and strictly better on harmful uses; `free_use_not_justified` (every chooser, premise R). Lex.Speech
  derives the subject's control of its information from G (a bad holder harms the subject: `privacy_superior`,
  `privacy_boundary`, every chooser); cited in words.

**Premises introduced; needed and consistent** (§6: every model is a `Contract` over a five-being world, three
individuals now, one of the next generation, a dolphin, so every axiom of `Lex.Axioms` holds in it):
- `Commons`: consistent (`Models.commons_premise`, with open access rejected and the quota law justified); the full
  rent of the rights regime is needed (`Models.costly_rights_open_justified`: a rights regime that costs more than it
  saves leaves open access justified); two users are needed (`one_user_efficient`, in the clean model).
- `Redistributable` (premise R): consistent (`Models.coase_redistributable`); needed
  (`Models.no_redistribution_justified`: without it the inefficient assignment is justified, since a maximin-type
  chooser prefers its distribution).
- Positive transaction costs, for the assignment to matter: needed (`Models.zero_tc_justified`: with zero costs a law
  with the "wrong" assignment is justified).
- `PresentOwnership`: consistent (`Models.present_premise`, with the trust justified); that the owner gains from its
  own take alone (later generations cannot bid) is needed (`Models.altruist_justified`).
- `Takings`: consistent (`Models.takings_premise`); equal starting positions are needed
  (`Models.rich_owner_justified`: uncompensated takings from a richer owner are justified, since a maximin-type chooser
  prefers them; distribution is the redistribution's task, not the takings rule's).

**Not derivable, and the suggested priority rules.**
1. How to allocate quotas (grandfathered in proportion to use, auctioned, equal per being): the veil rejects open
   access, but under premise R every allocation of the same total is a distribution choice. Suggested: a tie-break
   below the veil, the cascade's equal-rights step (equal shares, or an auction whose proceeds go to the redistribution);
   grandfathering (`proportional_quota_ge`) as a transition, since it leaves no user worse off. Left to the legislator.
2. Which party values a right more, or avoids a harm more cheaply, is a fact the module does not decide; the rule is
   derived (`coase_veil`), its application is for courts. Property rules against liability rules (Calabresi–Melamed)
   are not derived. Suggested: a tie-break below the veil, a liability rule (damages) where bargaining costs are high
   and courts can value the harm, a property rule (injunction) where bargaining is cheap.
3. Compensation protects the owner, not the public: a bad official can still take for a crony, at the public's cost.
   The "public use" test needs a check: the taking is a coercive act, so by the derived P3 (`Contract.CheckedH`) it
   needs two offices with different holders, i.e. review by an independent court (Lex.Checks, Lex.Courts). Not a new
   rule; cited.
4. Whether control beats free use for a class of personal data turns on the balance in `control_minus_free`.
   Suggested: a tie-break below the veil for the subject's control (consent), which Lex.Speech derives wherever
   exposure protects nobody directly; free use only by law for direct protection of others.
-/
import Lex.Axioms

open Finset Filter Topology

namespace Lex.Property

/-! ## 0. Bridges to the veil

The bridges this module proved first moved to the core (namespace `Lex.Contract`, the same
statements), and are used from there: `total`, `WithTransfers`, `Redistributable` (premise R),
`not_justified_of_redistribution`, `not_justified_of_surplus`, `exists_selfish`, `value_eq_states`, `sum_chooser_le`,
`subset_upto`, `state_le_of_equalize`, `prefers_of_equalize`, `superior_of_equalize`, `copies_human` (was
`copies_eq_one`) and `chance_eq_of_human`. Premise R is now a consequence of the core's one transfers premise
(`Contract.Transfers`): `redistributable_of_transfers`. -/

open Contract (total WithTransfers Redistributable not_justified_of_redistribution not_justified_of_surplus
  exists_selfish value_eq_states sum_chooser_le subset_upto state_le_of_equalize prefers_of_equalize
  superior_of_equalize copies_human chance_eq_of_human)

section Bridge

variable {W : World} {C : Contract W}

/-- **Premise R from the one transfers premise**. If, within the group `G`, every feasible law can be combined
with any budget-balanced scheme of lump-sum transfers among the members (`Contract.Transfers`), then premise R
(`Redistributable`) holds for every feasible law `l'`, so every result of this module that assumes premise R for a
feasible law holds under the transfers premise. -/
theorem redistributable_of_transfers {G : Finset W.Being} (h : Contract.Transfers C G) {l' : C.Law}
    (hl' : l' ∈ C.feasible) : Redistributable C G l' :=
  h.redistributable hl'

/-- **The transfers premise is premise R for every feasible law.** `Contract.Transfers C G` holds exactly when every
feasible law is redistributable within `G`. -/
theorem transfers_iff_redistributable {G : Finset W.Being} :
    Contract.Transfers C G ↔ ∀ l' ∈ C.feasible, Redistributable C G l' :=
  Iff.rfl

end Bridge

/-! ## 1. (a) The tragedy of the commons -/

section Commons

variable {ι : Type*}

/-- The total effort of the users `G` under the effort profile `e`. -/
def tot (G : Finset ι) (e : ι → ℝ) : ℝ := ∑ j ∈ G, e j

/-- The social surplus of the resource at the total effort `X`: what it yields, `X · A X`, less the cost of the
effort, `c X`. -/
def surplus (A : ℝ → ℝ) (c X : ℝ) : ℝ := X * (A X - c)

/-- **A Nash equilibrium of open access.** Every user's effort is nonnegative, and no other nonnegative effort
`y` would give it more, the others' efforts as they are: a user who adds effort gets the average yield `A` of the new
total on its own effort, and ignores what its effort takes from the others' yield. -/
def IsNash (G : Finset ι) (A : ℝ → ℝ) (c : ℝ) (e : ι → ℝ) : Prop :=
  ∀ i ∈ G, 0 ≤ e i ∧ ∀ y, 0 ≤ y → y * (A (y + (tot G e - e i)) - c) ≤ e i * (A (tot G e) - c)

/-- `Xs` is an efficient total effort: it is nonnegative and no nonnegative total yields more surplus. -/
def IsEfficient (A : ℝ → ℝ) (c Xs : ℝ) : Prop :=
  0 ≤ Xs ∧ ∀ X, 0 ≤ X → surplus A c X ≤ surplus A c Xs

/-- In equilibrium the total effort is not negative. -/
theorem tot_nonneg {G : Finset ι} {A : ℝ → ℝ} {c : ℝ} {e : ι → ℝ} (hN : IsNash G A c e) : 0 ≤ tot G e :=
  Finset.sum_nonneg fun i hi => (hN i hi).1

/-- What the others take is at least what any one other user takes. -/
theorem le_others {G : Finset ι} {A : ℝ → ℝ} {c : ℝ} {e : ι → ℝ} (hN : IsNash G A c e) {i j : ι} (hi : i ∈ G)
    (hj : j ∈ G) (hij : i ≠ j) : e i ≤ tot G e - e j := by
  classical
  have h1 : tot G e - e j = ∑ k ∈ G.erase j, e k := by
    unfold tot
    rw [← Finset.add_sum_erase G e hj]
    ring
  rw [h1]
  exact Finset.single_le_sum (fun k hk => (hN k (Finset.mem_of_mem_erase hk)).1)
    (Finset.mem_erase.2 ⟨hij, hi⟩)

/-- **(a) Overuse (no calculus).** If the average yield `A` is strictly decreasing on `[0, ∞)`, `Xs` is an efficient
total, and in a Nash equilibrium some user `j` faces positive use by the others, then the equilibrium total is at
least `Xs`. Proof: otherwise `j` could raise its effort to bring the total to `Xs`; since `j` ignores what that takes
from the others' yield, its gain would exceed the gain in surplus, which is not negative. -/
theorem overuse {G : Finset ι} {A : ℝ → ℝ} {c Xs : ℝ} {e : ι → ℝ} (hN : IsNash G A c e)
    (hX : IsEfficient A c Xs) (hA : StrictAntiOn A (Set.Ici 0)) {j : ι} (hj : j ∈ G)
    (hY : 0 < tot G e - e j) : Xs ≤ tot G e := by
  by_contra hlt
  push Not at hlt
  have hej := (hN j hj).1
  have h1 := (hN j hj).2 (Xs - (tot G e - e j)) (by linarith)
  rw [sub_add_cancel] at h1
  have hE0 : 0 ≤ tot G e := by linarith
  have h2 := hX.2 (tot G e) hE0
  have h3 : A Xs < A (tot G e) := hA (Set.mem_Ici.2 hE0) (Set.mem_Ici.2 (by linarith)) hlt
  unfold surplus at h2
  nlinarith [mul_pos hY (sub_pos.2 h3)]

/-- The marginal rent of a user: the derivative of `y ↦ y · (A (y + Y) - c)` at `x`. -/
theorem hasDerivAt_rent {A : ℝ → ℝ} {c Y x d : ℝ} (hA : HasDerivAt A d (x + Y)) :
    HasDerivAt (fun y => y * (A (y + Y) - c)) (A (x + Y) - c + x * d) x := by
  have h1 : HasDerivAt (fun y => A (y + Y)) d x := HasDerivAt.comp_add_const x Y hA
  convert (hasDerivAt_id' x).mul (h1.sub_const c) using 1
  ring

/-- The marginal surplus: the derivative of `y ↦ (y + Y) · (A (y + Y) - c)` at `x`. -/
theorem hasDerivAt_social {A : ℝ → ℝ} {c Y x d : ℝ} (hA : HasDerivAt A d (x + Y)) :
    HasDerivAt (fun y => (y + Y) * (A (y + Y) - c)) (A (x + Y) - c + (x + Y) * d) x := by
  have h1 : HasDerivAt (fun y => A (y + Y)) d x := HasDerivAt.comp_add_const x Y hA
  convert ((hasDerivAt_id' x).add_const Y).mul (h1.sub_const c) using 1
  ring

/-- **(a) The first-order condition of an active user.** In a Nash equilibrium, a user with positive effort, where
`A` has the derivative `d` at the equilibrium total `X`, has `A X - c + e i · d = 0`: it equates the average yield
net of cost with the loss its marginal effort causes on its own effort only. -/
theorem nash_foc {G : Finset ι} {A : ℝ → ℝ} {c : ℝ} {e : ι → ℝ} (hN : IsNash G A c e) {i : ι} (hi : i ∈ G)
    (hpos : 0 < e i) {d : ℝ} (hA : HasDerivAt A d (tot G e)) : A (tot G e) - c + e i * d = 0 := by
  have hE : e i + (tot G e - e i) = tot G e := by ring
  have hA' : HasDerivAt A d (e i + (tot G e - e i)) := by rwa [hE]
  have hd := hasDerivAt_rent (c := c) hA'
  have hmax : IsLocalMax (fun y => y * (A (y + (tot G e - e i)) - c)) (e i) := by
    refine Filter.eventually_of_mem (Ioi_mem_nhds hpos) fun y hy => ?_
    show y * (A (y + (tot G e - e i)) - c) ≤ e i * (A (e i + (tot G e - e i)) - c)
    rw [hE]
    exact (hN i hi).2 y (le_of_lt hy)
  have := hmax.hasDerivAt_eq_zero hd
  rwa [hE] at this

/-- **(a) Under crowding, if anyone uses the commons, everyone does.** In a Nash equilibrium with an active user, if
`A` has a negative derivative at the equilibrium total, every user's effort is positive: the active user's
first-order condition makes the average yield exceed the cost, so an idle user would gain by entering. -/
theorem nash_all_active {G : Finset ι} {A : ℝ → ℝ} {c : ℝ} {e : ι → ℝ} (hN : IsNash G A c e) {i : ι}
    (hi : i ∈ G) (hpos : 0 < e i) {d : ℝ} (hA : HasDerivAt A d (tot G e)) (hd : d < 0) {j : ι} (hj : j ∈ G) :
    0 < e j := by
  rcases (hN j hj).1.lt_or_eq with h | h
  · exact h
  exfalso
  have hfoc := nash_foc hN hi hpos hA
  have hgt : c < A (tot G e) := by nlinarith [mul_neg_of_pos_of_neg hpos hd]
  have hle : ∀ y, 0 < y → A (tot G e + y) ≤ c := by
    intro y hy
    have h1 := (hN j hj).2 y hy.le
    rw [← h, sub_zero, zero_mul] at h1
    by_contra hc
    push Not at hc
    have : 0 < y * (A (y + tot G e) - c) := mul_pos hy (by rw [add_comm]; linarith)
    linarith
  have hlim : Tendsto A (𝓝[>] (tot G e)) (𝓝 (A (tot G e))) :=
    hA.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have : A (tot G e) ≤ c := le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun x hx => by
    have h2 := hle (x - tot G e) (sub_pos.2 hx)
    rwa [show tot G e + (x - tot G e) = x by ring] at h2)
  linarith

/-- **(a) Open access wastes the resource.** If `Xs` is an efficient total, two different users are in `G`, one of
them is active, and `A` has a negative derivative at the equilibrium total, the Nash equilibrium yields strictly less
surplus than `Xs`: at the equilibrium the marginal surplus is negative, because each user ignores the yield its
effort takes from the others (`(X - e j) · A' < 0`). -/
theorem open_access_inefficient {G : Finset ι} {A : ℝ → ℝ} {c Xs : ℝ} {e : ι → ℝ} (hN : IsNash G A c e)
    (hX : IsEfficient A c Xs) {i j : ι} (hi : i ∈ G) (hj : j ∈ G) (hij : i ≠ j) (hpi : 0 < e i) {d : ℝ}
    (hA : HasDerivAt A d (tot G e)) (hd : d < 0) : surplus A c (tot G e) < surplus A c Xs := by
  have hpj := nash_all_active hN hi hpi hA hd hj
  have hY : 0 < tot G e - e j := lt_of_lt_of_le hpi (le_others hN hi hj hij)
  by_contra hle
  push Not at hle
  have hE : e j + (tot G e - e j) = tot G e := by ring
  have hmax : IsLocalMax (fun y => (y + (tot G e - e j)) * (A (y + (tot G e - e j)) - c)) (e j) := by
    refine Filter.eventually_of_mem (Ioi_mem_nhds hpj) fun y hy => ?_
    show (y + (tot G e - e j)) * (A (y + (tot G e - e j)) - c) ≤
      (e j + (tot G e - e j)) * (A (e j + (tot G e - e j)) - c)
    rw [hE]
    have h1 := hX.2 (y + (tot G e - e j)) (by linarith [Set.mem_Ioi.1 hy])
    unfold surplus at h1 hle
    linarith
  have hA' : HasDerivAt A d (e j + (tot G e - e j)) := by rwa [hE]
  have h1 := hmax.hasDerivAt_eq_zero (hasDerivAt_social (c := c) hA')
  have h2 := nash_foc hN hj hpj hA
  rw [hE] at h1
  nlinarith [mul_neg_of_pos_of_neg hY hd]

/-- **(a) Strict overuse.** Under the hypotheses of `overuse` and `open_access_inefficient`, the equilibrium total
is strictly above the efficient total. -/
theorem strict_overuse {G : Finset ι} {A : ℝ → ℝ} {c Xs : ℝ} {e : ι → ℝ} (hN : IsNash G A c e)
    (hX : IsEfficient A c Xs) (hAs : StrictAntiOn A (Set.Ici 0)) {i j : ι} (hi : i ∈ G) (hj : j ∈ G)
    (hij : i ≠ j) (hpi : 0 < e i) {d : ℝ} (hA : HasDerivAt A d (tot G e)) (hd : d < 0) : Xs < tot G e := by
  have hY : 0 < tot G e - e j := lt_of_lt_of_le hpi (le_others hN hi hj hij)
  refine lt_of_le_of_ne (overuse hN hX hAs hj hY) fun h => ?_
  have := open_access_inefficient hN hX hi hj hij hpi hA hd
  rw [← h] at this
  exact lt_irrefl _ this

/-- **(a) One user, no tragedy.** With a single user (a sole owner of the resource), its equilibrium effort is an
efficient total: its rent is the whole surplus. So the tragedy needs at least two users. -/
theorem one_user_efficient {A : ℝ → ℝ} {c : ℝ} {e : ι → ℝ} {i : ι} (hN : IsNash {i} A c e) :
    ∀ X, 0 ≤ X → surplus A c X ≤ surplus A c (e i) := by
  intro X hX
  have h := (hN i (Finset.mem_singleton_self i)).2 X hX
  simp only [tot, Finset.sum_singleton, sub_self, add_zero] at h
  exact h

/-- A surplus that is concave on `[0, ∞)` and greatest at `m` rises on `[0, m]`. -/
theorem monotoneOn_of_concaveOn {f : ℝ → ℝ} {m : ℝ} (hf : ConcaveOn ℝ (Set.Ici 0) f) (hm0 : 0 ≤ m)
    (hmax : ∀ x, 0 ≤ x → f x ≤ f m) : MonotoneOn f (Set.Icc 0 m) := by
  intro a ha b hb hab
  rcases hab.lt_or_eq with hab | rfl
  · have hma : 0 < m - a := by linarith [hb.2]
    have ht0 : 0 ≤ (m - b) / (m - a) := div_nonneg (by linarith [hb.2]) hma.le
    have ht1 : 0 ≤ 1 - (m - b) / (m - a) := by
      rw [sub_nonneg, div_le_one hma]
      linarith
    have key := hf.2 (Set.mem_Ici.2 ha.1) (Set.mem_Ici.2 hm0) ht0 ht1 (by ring)
    have hb' : (m - b) / (m - a) * a + (1 - (m - b) / (m - a)) * m = b := by
      field_simp
      ring
    simp only [smul_eq_mul] at key
    rw [hb'] at key
    have hfa := hmax a ha.1
    nlinarith [mul_nonneg ht1 (sub_nonneg.2 hfa)]
  · exact le_rfl

/-- **(a) Quotas restore efficiency (no calculus).** Under quotas summing to an efficient total `Xs`, a user with the
quota `qi` whose fellow users fill their quotas (`Y = Xs - qi`) does best by filling its own: no effort `y` in
`[0, qi]` gives it more. It needs only that `A` does not rise with crowding and that the surplus rises up to `Xs`
(`monotoneOn_of_concaveOn`). The quota total is `Xs` however the quotas are distributed, so trading quotas changes
only who gets the rent, not the rent. -/
theorem quota_best {A : ℝ → ℝ} {c Xs : ℝ} (hA : AntitoneOn A (Set.Ici 0))
    (hS : MonotoneOn (surplus A c) (Set.Icc 0 Xs)) {qi Y : ℝ} (hY : 0 ≤ Y) (hsum : qi + Y = Xs) {y : ℝ}
    (hy0 : 0 ≤ y) (hyq : y ≤ qi) : y * (A (y + Y) - c) ≤ qi * (A (qi + Y) - c) := by
  have h1 := hS ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith : y + Y ≤ qi + Y)
  have h2 := hA (Set.mem_Ici.2 (by linarith : (0 : ℝ) ≤ y + Y)) (Set.mem_Ici.2 (by linarith : (0 : ℝ) ≤ qi + Y))
    (by linarith : y + Y ≤ qi + Y)
  unfold surplus at h1
  nlinarith [mul_le_mul_of_nonneg_left h2 hY]

/-- **(a) Quotas in proportion to use leave no user worse off.** If the open-access total `E` is positive and yields
no more surplus than `Xs`, a user with effort `ei ≥ 0` at open access gets no more rent there than from the quota
`ei · Xs / E`, its proportional share of the efficient total. -/
theorem proportional_quota_ge {A : ℝ → ℝ} {c Xs E ei : ℝ} (hE : 0 < E) (hei : 0 ≤ ei)
    (hS : surplus A c E ≤ surplus A c Xs) : ei * (A E - c) ≤ ei * Xs / E * (A Xs - c) := by
  unfold surplus at hS
  have h := mul_le_mul_of_nonneg_left hS (div_nonneg hei hE.le)
  have e1 : ei / E * (E * (A E - c)) = ei * (A E - c) := by
    rw [← mul_assoc, div_mul_cancel₀ ei hE.ne']
  have e2 : ei / E * (Xs * (A Xs - c)) = ei * Xs / E * (A Xs - c) := by ring
  linarith

/-- **(a) ... and every active user strictly better off** when open access wastes surplus. -/
theorem proportional_quota_gt {A : ℝ → ℝ} {c Xs E ei : ℝ} (hE : 0 < E) (hei : 0 < ei)
    (hS : surplus A c E < surplus A c Xs) : ei * (A E - c) < ei * Xs / E * (A Xs - c) := by
  unfold surplus at hS
  have h := mul_lt_mul_of_pos_left hS (div_pos hei hE)
  have e1 : ei / E * (E * (A E - c)) = ei * (A E - c) := by
    rw [← mul_assoc, div_mul_cancel₀ ei hE.ne']
  have e2 : ei / E * (Xs * (A Xs - c)) = ei * Xs / E * (A Xs - c) := by ring
  linarith

/-- **(a) The linear commons: the efficient total.** With average yield `a - b X` (`b > 0`, `a > c`), the efficient
total is `(a - c) / (2b)`. -/
theorem linear_efficient {a b c : ℝ} (hb : 0 < b) (hac : c < a) :
    IsEfficient (fun X => a - b * X) c ((a - c) / (2 * b)) := by
  refine ⟨div_nonneg (by linarith) (by linarith), fun X _ => ?_⟩
  unfold surplus
  have key : (a - c) / (2 * b) * (a - b * ((a - c) / (2 * b)) - c) - X * (a - b * X - c) =
      (a - c - 2 * b * X) ^ 2 / (4 * b) := by
    field_simp
    ring
  have : 0 ≤ (a - c - 2 * b * X) ^ 2 / (4 * b) := div_nonneg (sq_nonneg _) (by linarith)
  linarith

/-- **(a) The linear commons: the equilibrium.** With average yield `a - b X` and `n = |G|` users, every user
choosing `(a - c) / ((n + 1) b)` is a Nash equilibrium of open access. -/
theorem linear_nash {a b c : ℝ} (hb : 0 < b) (hac : c < a) (G : Finset ι) :
    IsNash G (fun X => a - b * X) c (fun _ => (a - c) / ((G.card + 1) * b)) := by
  intro i _
  have hn : (0 : ℝ) < G.card + 1 := by positivity
  have hx' : (G.card + 1) * b * ((a - c) / ((G.card + 1) * b)) = a - c := by
    field_simp
  have htot : tot G (fun _ => (a - c) / ((G.card + 1) * b)) = G.card * ((a - c) / ((G.card + 1) * b)) := by
    simp [tot, Finset.sum_const, nsmul_eq_mul]
  refine ⟨div_nonneg (by linarith) (by positivity), fun y _ => ?_⟩
  rw [htot]
  generalize hxdef : (a - c) / ((G.card + 1) * b) = x at hx' ⊢
  have e1 : (G.card + 1) * b * x * y = (a - c) * y := by rw [hx']
  have e2 : (G.card + 1) * b * x * x = (a - c) * x := by rw [hx']
  nlinarith [mul_nonneg hb.le (sq_nonneg (x - y))]

/-- **(a) The linear commons: overuse and its cost.** With `n > 1` users the equilibrium total
`n (a - c) / ((n + 1) b)` exceeds the efficient total, and the surplus lost is `(a - c)² (n - 1)² / (4 b (n + 1)²)`,
which is positive. -/
theorem linear_overuse {a b c n : ℝ} (hb : 0 < b) (hac : c < a) (hn : 1 < n) :
    (a - c) / (2 * b) < n * ((a - c) / ((n + 1) * b)) ∧
    surplus (fun X => a - b * X) c ((a - c) / (2 * b)) -
      surplus (fun X => a - b * X) c (n * ((a - c) / ((n + 1) * b))) =
      (a - c) ^ 2 * (n - 1) ^ 2 / (4 * b * (n + 1) ^ 2) ∧
    0 < (a - c) ^ 2 * (n - 1) ^ 2 / (4 * b * (n + 1) ^ 2) := by
  have hn1 : (0 : ℝ) < n + 1 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have key : n * ((a - c) / ((n + 1) * b)) - (a - c) / (2 * b) = (a - c) * (n - 1) / (2 * b * (n + 1)) := by
      field_simp
      ring
    have : 0 < (a - c) * (n - 1) / (2 * b * (n + 1)) :=
      div_pos (mul_pos (by linarith) (by linarith)) (by positivity)
    linarith
  · unfold surplus
    field_simp
    ring
  · exact div_pos (mul_pos (pow_pos (by linarith) 2) (pow_pos (by linarith) 2)) (by positivity)

variable {W : World} {C : Contract W}

/-- **Premise `Commons`: the commons economy.** The users `G` (actors, at least two) share an open-access resource
with average yield `A` and effort cost `c`; their efforts `e` under open access (the law `lo`) form a Nash equilibrium
(premise I in its strongest form: every user self-interested in every state, as `Lex.Markets` assumes of a market),
with positive total, and `A` has a negative derivative `d` there (crowding). `Xs` is an efficient total. Under `lo` a
user gets `κ s b` (the rest of its welfare) plus its rent `e b (A X - c)`; under the rights law `lq` (tradable quotas
summing to `Xs`, allocated in proportion to open-access use) it gets `κ s b` plus its quota rent. Every other being is
no worse off under `lq`. -/
structure Commons (C : Contract W) (G : Finset W.Being) (lo lq : C.Law) (A : ℝ → ℝ) (c Xs d : ℝ)
    (e : W.Being → ℝ) (κ : C.State → W.Being → ℝ) : Prop where
  actor : ∀ b ∈ G, W.actor b
  two : ∃ i ∈ G, ∃ j ∈ G, i ≠ j
  nash : IsNash G A c e
  efficient : IsEfficient A c Xs
  used : 0 < tot G e
  smooth : HasDerivAt A d (tot G e)
  crowding : d < 0
  open_welfare : ∀ s, ∀ b ∈ G, C.welfare lo s b = κ s b + e b * (A (tot G e) - c)
  quota_welfare : ∀ s, ∀ b ∈ G, C.welfare lq s b = κ s b + e b * Xs / tot G e * (A Xs - c)
  outside : ∀ s b, b ∉ G → C.welfare lo s b ≤ C.welfare lq s b

/-- **(a) Rights are a Pareto improvement on open access.** Under `Commons`, the quota law is better for some being
and worse for none: every user's quota rent is at least its open-access rent, and an active user's is strictly
more. -/
theorem Commons.paretoBetter {G : Finset W.Being} {lo lq : C.Law} {A : ℝ → ℝ} {c Xs d : ℝ}
    {e : W.Being → ℝ} {κ : C.State → W.Being → ℝ} (hC : Commons C G lo lq A c Xs d e κ) :
    C.ParetoBetter lq lo := by
  have hE : 0 < tot G e := hC.used
  have hS := hC.efficient.2 (tot G e) hE.le
  obtain ⟨i, hi, hpi⟩ : ∃ i ∈ G, 0 < e i := by
    by_contra hno
    push Not at hno
    have : tot G e ≤ 0 := Finset.sum_nonpos hno
    linarith
  obtain ⟨j, hj, hij⟩ : ∃ j ∈ G, i ≠ j := by
    obtain ⟨a, ha, b, hb, hab⟩ := hC.two
    by_cases hia : i = a
    · exact ⟨b, hb, by rw [hia]; exact hab⟩
    · exact ⟨a, ha, hia⟩
  have hlt := open_access_inefficient hC.nash hC.efficient hi hj hij hpi hC.smooth hC.crowding
  obtain ⟨s₀, -⟩ := exists_selfish (C := C) (hC.actor i hi)
  refine ⟨fun s b => ?_, s₀, i, ?_⟩
  · by_cases hb : b ∈ G
    · rw [hC.open_welfare s b hb, hC.quota_welfare s b hb]
      have := proportional_quota_ge (A := A) (c := c) hE (hC.nash b hb).1 hS
      linarith
    · exact hC.outside s b hb
  · rw [hC.open_welfare s₀ i hi, hC.quota_welfare s₀ i hi]
    have := proportional_quota_gt (A := A) (c := c) hE hpi hlt
    linarith

/-- **(a) The rights regime is superior to open access (every chooser weakly, the utilitarian strictly).** -/
theorem quotas_superior {G : Finset W.Being} {lo lq : C.Law} {A : ℝ → ℝ} {c Xs d : ℝ} {e : W.Being → ℝ}
    {κ : C.State → W.Being → ℝ} (hC : Commons C G lo lq A c Xs d e κ) : C.Superior lq lo :=
  Contract.superior_of_paretoBetter hC.paretoBetter

/-- **(a) The veil rejects open access when a rights regime is feasible (every chooser).** -/
theorem openAccess_not_justified {G : Finset W.Being} {lo lq : C.Law} {A : ℝ → ℝ} {c Xs d : ℝ}
    {e : W.Being → ℝ} {κ : C.State → W.Being → ℝ} (hC : Commons C G lo lq A c Xs d e κ)
    (hq : lq ∈ C.feasible) : ¬ C.Justified lo :=
  fun h => h.efficient ⟨lq, hq, hC.paretoBetter⟩

end Commons

/-! ## 2. (b) Coase -/

section Coase

variable {X : Type*}

/-- The joint surplus of the two parties `A` and `B` at the outcome `x`. -/
def joint (uA uB : X → ℝ) (x : X) : ℝ := uA x + uB x

/-- **An efficient bargain.** The parties `A` and `B` (utilities `uA`, `uB`, money transferable) agree on an outcome
`x` and a transfer `t` from `B` to `A`. Given what each gets without agreement (`dA`, `dB`: what the assignment of the
right gives it), the bargain is individually rational, and any agreement at least as good for both is equally good for
both. -/
def Bargain (uA uB : X → ℝ) (dA dB : ℝ) (x : X) (t : ℝ) : Prop :=
  dA ≤ uA x + t ∧ dB ≤ uB x - t ∧
    ∀ x' t', uA x + t ≤ uA x' + t' → uB x - t ≤ uB x' - t' → uA x' + t' = uA x + t ∧ uB x' - t' = uB x - t

/-- **(b) The Coase theorem.** With zero transaction costs every efficient bargain maximizes the joint surplus, whatever
the disagreement payoffs, i.e. whatever the initial assignment of the right: a bargain with a lower joint surplus
leaves a gain both could share. -/
theorem coase {uA uB : X → ℝ} {dA dB : ℝ} {x : X} {t : ℝ} (h : Bargain uA uB dA dB x t) (x' : X) :
    joint uA uB x' ≤ joint uA uB x := by
  by_contra hlt
  push Not at hlt
  unfold joint at hlt
  have := h.2.2 x' (t + uA x - uA x' + (uA x' + uB x' - (uA x + uB x)) / 2) (by linarith) (by linarith)
  linarith [this.1]

/-- **(b) An efficient bargain exists**, whatever the assignment: at an outcome `xs` with the greatest joint surplus,
the transfer that splits the gain over the disagreement payoffs equally is an efficient bargain, provided the
disagreement payoffs are feasible (`dA + dB ≤` the greatest joint surplus). -/
theorem coase_exists {uA uB : X → ℝ} {dA dB : ℝ} {xs : X} (hxs : ∀ x, joint uA uB x ≤ joint uA uB xs)
    (hd : dA + dB ≤ joint uA uB xs) :
    Bargain uA uB dA dB xs (dA - uA xs + (joint uA uB xs - dA - dB) / 2) := by
  unfold joint at hxs hd ⊢
  refine ⟨by linarith, by linarith, fun x' t' h1 h2 => ?_⟩
  have := hxs x'
  constructor <;> linarith

/-- **(b) The assignment changes only the distribution.** If `xA` is best for `A` and `xB` best for `B` (the outcomes
each would pick holding the right), `A`'s payoff from the equal-split bargain is at least as high when `A` holds the
right as when `B` does. The outcome and the joint surplus are the same either way (`coase`). -/
theorem holder_gains {uA uB : X → ℝ} {xA xB xs : X} (hA : ∀ x, uA x ≤ uA xA) (hB : ∀ x, uB x ≤ uB xB) :
    uA xB + (joint uA uB xs - uA xB - uB xB) / 2 ≤ uA xA + (joint uA uB xs - uA xA - uB xA) / 2 := by
  have h1 := hA xB
  have h2 := hB xA
  linarith

/-- The joint surplus the parties reach when bargaining costs `τ`: they keep the default (joint surplus `d`) unless
moving to the efficient outcome (joint surplus `S`) gains more than `τ`. -/
def reached (S d τ : ℝ) : ℝ := max d (S - τ)

/-- **(b) Zero transaction costs: efficiency whatever the default.** -/
theorem reached_zero {S d : ℝ} (h : d ≤ S) : reached S d 0 = S := by
  unfold reached
  rw [sub_zero, max_eq_right h]

/-- A default that is already efficient stays efficient whatever the bargaining cost. -/
theorem reached_eff {S τ : ℝ} (hτ : 0 ≤ τ) : reached S S τ = S :=
  max_eq_left (by linarith)

/-- **(b) Positive transaction costs: an inefficient default stays inefficient.** -/
theorem reached_lt {S d τ : ℝ} (hτ : 0 < τ) (hd : d < S) : reached S d τ < S :=
  max_lt hd (by linarith)

/-- **(b) A party who cannot bargain at all** (prohibitive cost, as for a later generation) leaves the default
standing. -/
theorem reached_absent {S d τ : ℝ} (h : S - d ≤ τ) : reached S d τ = d :=
  max_eq_left (by linarith)

/-- **(b) With transaction costs the assignment matters.** If one assignment's default is efficient and the other's is
not, the first reaches strictly more joint surplus. -/
theorem assignment_matters {S dw τ : ℝ} (hτ : 0 < τ) (hdw : dw < S) : reached S dw τ < reached S S τ := by
  rw [reached_eff hτ.le]
  exact reached_lt hτ hdw

/-- The joint surplus, over no activity, when the right to the activity goes to its doer (who gains `g`; the
neighbour suffers `h`) and bargaining costs `τ`. -/
def toDoer (g h τ : ℝ) : ℝ := reached (max (g - h) 0) (g - h) τ

/-- The same when the right (to be free of the harm) goes to the neighbour. -/
def toNeighbour (g h τ : ℝ) : ℝ := reached (max (g - h) 0) 0 τ

/-- **(b) The right to the party who values it more.** With positive transaction costs, if the doer gains more than
the neighbour loses, giving the right to the doer reaches strictly more joint surplus; if less, giving it to the
neighbour does. -/
theorem right_to_higher_value {g h τ : ℝ} (hτ : 0 < τ) :
    (h < g → toNeighbour g h τ < toDoer g h τ) ∧ (g < h → toDoer g h τ < toNeighbour g h τ) := by
  constructor
  · intro hgh
    unfold toNeighbour toDoer
    rw [max_eq_left (by linarith : (0 : ℝ) ≤ g - h)]
    exact assignment_matters hτ (by linarith)
  · intro hgh
    unfold toNeighbour toDoer
    rw [max_eq_right (by linarith : g - h ≤ 0)]
    exact assignment_matters hτ (by linarith)

/-- **(b) The burden on the cheaper avoider.** A harm `h` can be avoided by the doer at cost `a` or by the neighbour
at cost `b`. The party who bears the harm picks the cheaper of bearing it and avoiding it itself; getting the other to
avoid needs a bargain costing `τ`. If the doer is the cheaper avoider (`a < b`) and avoiding pays (`a < h`), putting
the burden on the doer reaches the least social cost `a`, and putting it on the neighbour costs strictly more. -/
theorem cheaper_avoider {h a b τ : ℝ} (hτ : 0 < τ) (hab : a < b) (hah : a < h) :
    min (min h a) (min h (min a b) + τ) = a ∧ a < min (min h b) (min h (min a b) + τ) := by
  have e : min h (min a b) = a := by rw [min_eq_left hab.le, min_eq_right hah.le]
  rw [e, min_eq_right hah.le, min_eq_left (by linarith : a ≤ a + τ)]
  exact ⟨rfl, lt_min (lt_min hah hab) (by linarith)⟩

variable {W : World} {C : Contract W}

/-- **(b) Coase in the veil: with transaction costs the veil assigns the right so that its default is efficient
(every chooser).** Under premise R for the law `lr` whose assignment has an efficient default: if `lr` gives the
parties `G` the joint surplus `S` reached from an efficient default and `lw` the surplus reached from an inefficient
default `dw < S`, over a common part `κ`, with bargaining costs `τ > 0` and every other being no worse off under `lr`,
then `lw` is not justified. -/
theorem coase_veil [Nonempty C.State] {G : Finset W.Being} {lr lw : C.Law} {κ : C.State → ℝ} {S dw τ : ℝ}
    (hR : Redistributable C G lr) (hout : ∀ s b, b ∉ G → C.welfare lw s b ≤ C.welfare lr s b)
    (hr : ∀ s, total C G lr s = κ s + reached S S τ) (hw : ∀ s, total C G lw s = κ s + reached S dw τ)
    (hτ : 0 < τ) (hdw : dw < S) : ¬ C.Justified lw :=
  not_justified_of_surplus hR hout hw hr (assignment_matters hτ hdw)

/-- **(b) The veil gives the right to the party who values it more (every chooser).** With bargaining costs `τ > 0`,
under premise R for the law with the right assignment, and every other being no worse off under it: if the doer gains
more than the neighbour loses, the law giving the right to the neighbour is not justified; if less, the law giving it
to the doer is not. -/
theorem right_to_higher_value_veil [Nonempty C.State] {G : Finset W.Being} {lD lN : C.Law} {κ : C.State → ℝ}
    {g h τ : ℝ} (hτ : 0 < τ) (hD : ∀ s, total C G lD s = κ s + toDoer g h τ)
    (hN : ∀ s, total C G lN s = κ s + toNeighbour g h τ) :
    (h < g → Redistributable C G lD → (∀ s b, b ∉ G → C.welfare lN s b ≤ C.welfare lD s b) →
      ¬ C.Justified lN) ∧
    (g < h → Redistributable C G lN → (∀ s b, b ∉ G → C.welfare lD s b ≤ C.welfare lN s b) →
      ¬ C.Justified lD) :=
  ⟨fun hgh hR hout => not_justified_of_surplus hR hout hN hD ((right_to_higher_value hτ).1 hgh),
    fun hgh hR hout => not_justified_of_surplus hR hout hD hN ((right_to_higher_value hτ).2 hgh)⟩

/-- **(b) With zero transaction costs the assignment is a matter of distribution only (every chooser).** If the laws
`l` and `l'` (two assignments of a right) give the parties `G` the joint surplus reached from their defaults with no
bargaining cost, over a common part `κ`, and every other being the same, then under premise R for `l'` there is a
feasible law, `l'` with transfers among the parties, that gives every being exactly what `l` gives. So if `l` is
justified, so is it: the redistribution of starting endowments, not the assignment, settles the distribution. -/
theorem coase_zero_tc_veil {G : Finset W.Being} {l l' : C.Law} {κ : C.State → ℝ} {S d d' : ℝ}
    (hR : Redistributable C G l') (hd : d ≤ S) (hd' : d' ≤ S)
    (hl : ∀ s, total C G l s = κ s + reached S d 0) (hl' : ∀ s, total C G l' s = κ s + reached S d' 0)
    (hout : ∀ s b, b ∉ G → C.welfare l s b = C.welfare l' s b) :
    ∃ l'' ∈ C.feasible, WithTransfers C G l'' l' (fun s b => C.welfare l s b - C.welfare l' s b) ∧
      (∀ s b, C.welfare l'' s b = C.welfare l s b) ∧ (C.Justified l → C.Justified l'') := by
  classical
  have hτ : ∀ s, ∑ b ∈ G, (fun s b => C.welfare l s b - C.welfare l' s b) s b = 0 := by
    intro s
    simp only [Finset.sum_sub_distrib]
    have h1 := hl s
    have h2 := hl' s
    rw [reached_zero hd] at h1
    rw [reached_zero hd'] at h2
    unfold total at h1 h2
    linarith
  obtain ⟨l'', hl'', hw⟩ := hR _ hτ
  have heq : ∀ s b, C.welfare l'' s b = C.welfare l s b := by
    intro s b
    rw [hw s b]
    by_cases hb : b ∈ G
    · rw [ite_eq_left hb]
      ring
    · rw [ite_eq_right hb, add_zero, hout s b hb]
  exact ⟨l'', hl'', hw, heq, fun h => Contract.justified_congr h hl'' heq⟩

end Coase

/-! ## 3. (c) Environmental property across generations -/

section Trust

/-- **(c) An owner who answers only to itself takes everything.** If the owner's payoff `p` rises strictly with its
own take on `[0, R]` and its take `c ∈ [0, R]` is at least as good for it as taking all, then `c = R`: the resource is
run down, and the next generation is left nothing. -/
theorem owner_takes_all {p : ℝ → ℝ} {R c : ℝ} (hp : StrictMonoOn p (Set.Icc 0 R)) (hc : c ∈ Set.Icc 0 R)
    (hbest : p R ≤ p c) : c = R := by
  by_contra hne
  have hlt : c < R := lt_of_le_of_ne hc.2 hne
  have := hp hc ⟨hc.1.trans hc.2, le_rfl⟩ hlt
  linarith

/-- **(c) A partial bequest motive does not fix it.** An owner who values what it leaves at a weight `β < 1` relative
to what it takes (`u` strictly increasing) takes at least half: for any smaller take, swapping its take and what it
leaves would be strictly better for it. -/
theorem bequest_takes_half {u : ℝ → ℝ} {R β c : ℝ} (hu : StrictMonoOn u (Set.Icc 0 R)) (hβ : β < 1)
    (hc : c ∈ Set.Icc 0 R) (hbest : ∀ c' ∈ Set.Icc 0 R, u c' + β * u (R - c') ≤ u c + β * u (R - c)) :
    R / 2 ≤ c := by
  by_contra hlt
  push Not at hlt
  have hmem : R - c ∈ Set.Icc 0 R := ⟨by linarith [hc.2], by linarith [hc.1]⟩
  have h1 := hbest (R - c) hmem
  rw [sub_sub_cancel] at h1
  have h2 : u c < u (R - c) := hu hc hmem (by linarith)
  nlinarith [mul_pos (sub_pos.2 hβ) (sub_pos.2 h2)]

variable {W : World} {C : Contract W}

/-- **Premise `PresentOwnership`: an exhaustible resource owned by the present generation alone.** Under the law `lp`
the owner (an actor of the present) chooses its take `lvl a ∈ [0, R]` of a stock `R` by its action; it can take
everything; its payoff rises strictly with its take alone (the later generation cannot bid for what is left); the owner
gets `u` of its take and the later being `u` of what is left. Under the trust law `lt` each gets `u (R / 2)`. The two
have the same chance behind the veil (as two individuals do: `chance_eq_of_human`); `u` is concave and `u 0 < u (R/2)`;
every other being fares the same under both laws. -/
structure PresentOwnership (C : Contract W) (lp lt : C.Law) (owner later : W.Being) (u p : ℝ → ℝ) (R : ℝ)
    (lvl : C.Action → ℝ) : Prop where
  owner_actor : W.actor owner
  distinct : owner ≠ later
  equal_chance : C.chance owner = C.chance later
  range : ∀ a, 0 ≤ lvl a ∧ lvl a ≤ R
  onto : ∃ a, lvl a = R
  payoff : ∀ s a, C.payoffIf lp s owner a = p (lvl a)
  self_only : StrictMonoOn p (Set.Icc 0 R)
  owner_welfare : ∀ s, C.welfare lp s owner = u (lvl (C.act lp s owner))
  later_welfare : ∀ s, C.welfare lp s later = u (R - lvl (C.act lp s owner))
  trust_owner : ∀ s, C.welfare lt s owner = u (R / 2)
  trust_later : ∀ s, C.welfare lt s later = u (R / 2)
  others : ∀ s b, b ≠ owner → b ≠ later → C.welfare lp s b = C.welfare lt s b
  concave : ConcaveOn ℝ (Set.Icc 0 R) u
  increasing : u 0 < u (R / 2)

/-- **(c) The present owner runs the resource down (I1, I2).** In some state (one in which the owner is
self-interested, which I2 provides), it takes the whole stock, and the later generation gets `u 0`. -/
theorem PresentOwnership.runs_down {lp lt : C.Law} {owner later : W.Being} {u p : ℝ → ℝ} {R : ℝ}
    {lvl : C.Action → ℝ} (hP : PresentOwnership C lp lt owner later u p R lvl) :
    ∃ s, lvl (C.act lp s owner) = R ∧ C.welfare lp s later = u 0 := by
  obtain ⟨s, hs⟩ := exists_selfish (C := C) hP.owner_actor
  obtain ⟨a₀, ha₀⟩ := hP.onto
  have h1 := C.self_interest lp s owner hP.owner_actor hs a₀
  rw [hP.payoff, hP.payoff, ha₀] at h1
  have hR := owner_takes_all hP.self_only (hP.range _) h1
  refine ⟨s, hR, ?_⟩
  rw [hP.later_welfare, hR, sub_self]

/-- **(c) Trusteeship is superior to present ownership** (every chooser weakly; the maximin-type chooser strictly).
Under `PresentOwnership`, the trust law gives both generations `u (R/2)`, at least the mean of what present ownership
gives them (concavity of `u`), and in the state in which the owner runs the resource down the later generation is
strictly below it. -/
theorem trusteeship_superior {lp lt : C.Law} {owner later : W.Being} {u p : ℝ → ℝ} {R : ℝ}
    {lvl : C.Action → ℝ} (hP : PresentOwnership C lp lt owner later u p R lvl) : C.Superior lt lp := by
  classical
  have hcard : (({owner, later} : Finset W.Being).card : ℝ) = 2 := by
    rw [Finset.card_pair_eq_two_iff.2 hP.distinct]
    norm_num
  refine superior_of_equalize (G := {owner, later}) (m := fun _ => u (R / 2)) (w0 := C.chance owner)
    (fun b hb => ?_) (fun s b hb => ?_) (fun s => ?_) (fun s b hb => ?_) ?_
  · rcases Finset.mem_insert.1 hb with rfl | hb
    · rfl
    · rw [Finset.mem_singleton.1 hb, hP.equal_chance]
  · rcases Finset.mem_insert.1 hb with rfl | hb
    · exact hP.trust_owner s
    · rw [Finset.mem_singleton.1 hb]
      exact hP.trust_later s
  · rw [Finset.sum_pair hP.distinct, hcard, hP.owner_welfare, hP.later_welfare]
    have hc := hP.range (C.act lp s owner)
    have key := hP.concave.2 (x := lvl (C.act lp s owner)) (y := R - lvl (C.act lp s owner))
      ⟨hc.1, hc.2⟩ ⟨by linarith, by linarith⟩ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    simp only [smul_eq_mul] at key
    have hmid : 1 / 2 * lvl (C.act lp s owner) + 1 / 2 * (R - lvl (C.act lp s owner)) = R / 2 := by ring
    rw [hmid] at key
    linarith
  · have h1 : b ≠ owner := fun h => hb (by rw [h]; exact Finset.mem_insert_self _ _)
    have h2 : b ≠ later := fun h => hb (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    exact hP.others s b h1 h2
  · obtain ⟨s, -, hs⟩ := hP.runs_down
    exact ⟨s, later, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), by rw [hs]; exact hP.increasing⟩

/-- **(c) The veil rejects ownership of an exhaustible resource by the present generation alone, when a trust is
feasible (every chooser).** -/
theorem presentOwnership_not_justified {lp lt : C.Law} {owner later : W.Being} {u p : ℝ → ℝ} {R : ℝ}
    {lvl : C.Action → ℝ} (hP : PresentOwnership C lp lt owner later u p R lvl) (ht : lt ∈ C.feasible) :
    ¬ C.Justified lp :=
  fun h => h.2 lt ht (trusteeship_superior hP)

end Trust

/-! ## 4. (d) Takings -/

section Takings

/-- **(d) Compensation at value is the one compensation that makes takings efficient.** An official who weighs a
project's public value `V` against what its budget pays the owner, `k`, takes iff `k < V`; the taking is efficient iff
the project is worth more than the property is to its owner, `v < V`. The two agree for every project iff `k = v`. -/
theorem compensation_efficient_iff {k v : ℝ} : (∀ V : ℝ, k < V ↔ v < V) ↔ k = v := by
  constructor
  · intro h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := (h ((k + v) / 2)).1 (by linarith)
      linarith
    · have := (h ((k + v) / 2)).2 (by linarith)
      linarith
  · rintro rfl V
    rfl

/-- **(d) Uncompensated takings take too much.** An official who pays nothing (`k = 0`) takes some project worth less
than the property (`0 < V < v`), whenever the property is worth something. -/
theorem uncompensated_overtakes {v : ℝ} (hv : 0 < v) : ∃ V : ℝ, 0 < V ∧ V < v :=
  ⟨v / 2, by linarith, by linarith⟩

variable {W : World} {C : Contract W}

open Classical in
/-- **Premise `Takings`: the takings economy.** The owners `G` (at least two, with equal chances behind the veil)
each hold a parcel worth `v > 0` to its owner, beside a starting position `w b`. In each state a project would take the
parcel of `target s` and is worth `V s` to the public, shared equally by the owners. The official is an actor, so by G
it is bad in some state; a bad official takes whatever the rule. Under the compensated law `lk` a good official takes
iff `v < V s` (its budget pays `v`), the target is paid `v`, and the cost is shared equally; under the uncompensated
law `lu` a good official takes iff `0 < V s`, and the target loses its parcel. Every other being fares the same under
both. -/
structure Takings (C : Contract W) (G : Finset W.Being) (lk lu : C.Law) (official : W.Being)
    (target : C.State → W.Being) (V : C.State → ℝ) (v : ℝ) (w : W.Being → ℝ) : Prop where
  official_actor : W.actor official
  equal_chance : ∀ b ∈ G, ∀ b' ∈ G, C.chance b = C.chance b'
  target_mem : ∀ s, target s ∈ G
  two : 2 ≤ G.card
  parcel : 0 < v
  compensated : ∀ s, ∀ b ∈ G, C.welfare lk s b =
    w b + v + if C.bad s official ∨ v < V s then (V s - v) / G.card else 0
  uncompensated : ∀ s, ∀ b ∈ G, C.welfare lu s b =
    w b + v - (if (C.bad s official ∨ 0 < V s) ∧ b = target s then v else 0) +
      if C.bad s official ∨ 0 < V s then V s / G.card else 0
  outside : ∀ s b, b ∉ G → C.welfare lu s b = C.welfare lk s b

/-- **(d) Without compensation a bad official's taking harms its target (G).** In a state in which the official is
bad, the uncompensated law leaves the target strictly below what the compensated law gives it. -/
theorem bad_official_harms_target {G : Finset W.Being} {lk lu : C.Law} {official : W.Being}
    {target : C.State → W.Being} {V : C.State → ℝ} {v : ℝ} {w : W.Being → ℝ}
    (hT : Takings C G lk lu official target V v w) {s : C.State} (hs : C.bad s official) :
    C.welfare lu s (target s) < C.welfare lk s (target s) := by
  classical
  have hn : (2 : ℝ) ≤ G.card := by exact_mod_cast hT.two
  rw [hT.uncompensated s _ (hT.target_mem s), hT.compensated s _ (hT.target_mem s),
    ite_eq_left ⟨Or.inl hs, rfl⟩, ite_eq_left (Or.inl hs), ite_eq_left (Or.inl hs)]
  have e1 : (V s - v) / G.card = V s / G.card - v / G.card := by ring
  have e2 : v / G.card < v := div_lt_self hT.parcel (by linarith)
  linarith

/-- **(d) Compensation at value is superior to uncompensated takings** (every chooser weakly; the maximin-type chooser
strictly). Under `Takings` with equal starting positions (`w b = w0` for every owner: the redistribution of starting
endowments), the compensated law gives every owner, in every state, the same level, which is at least the owners' mean
under the uncompensated law (it takes exactly the efficient projects, besides a bad official's, which both laws
suffer); and in a state in which the official is bad (G2) the target is strictly below that level without
compensation. -/
theorem compensation_superior {G : Finset W.Being} {lk lu : C.Law} {official : W.Being}
    {target : C.State → W.Being} {V : C.State → ℝ} {v : ℝ} {w : W.Being → ℝ}
    (hT : Takings C G lk lu official target V v w) {w0 : ℝ} (hw : ∀ b ∈ G, w b = w0) : C.Superior lk lu := by
  classical
  have hn : (2 : ℝ) ≤ G.card := by exact_mod_cast hT.two
  have hn0 : (G.card : ℝ) ≠ 0 := by linarith
  obtain ⟨s₁, hs₁⟩ := (C.bad_possible official hT.official_actor).1
  refine superior_of_equalize (G := G)
    (m := fun s => w0 + v + if C.bad s official ∨ v < V s then (V s - v) / G.card else 0)
    (w0 := C.chance (target s₁)) (fun b hb => hT.equal_chance b hb _ (hT.target_mem s₁))
    (fun s b hb => by rw [hT.compensated s b hb, hw b hb]) (fun s => ?_) (fun s b hb => hT.outside s b hb) ?_
  · show ∑ b ∈ G, C.welfare lu s b ≤
      G.card * (w0 + v + if C.bad s official ∨ v < V s then (V s - v) / G.card else 0)
    have ht := hT.target_mem s
    have hrest : ∀ b ∈ G.erase (target s), C.welfare lu s b =
        w0 + v + if C.bad s official ∨ 0 < V s then V s / G.card else 0 := by
      intro b hb
      rw [hT.uncompensated s b (Finset.mem_of_mem_erase hb), hw b (Finset.mem_of_mem_erase hb),
        ite_eq_right (fun h => Finset.ne_of_mem_erase hb h.2)]
      ring
    have hcard : ((G.erase (target s)).card : ℝ) = G.card - 1 := by
      rw [Finset.card_erase_of_mem ht, Nat.cast_sub (Finset.card_pos.2 ⟨_, ht⟩), Nat.cast_one]
    rw [← Finset.add_sum_erase G _ ht, Finset.sum_congr rfl hrest, Finset.sum_const, nsmul_eq_mul, hcard,
      hT.uncompensated s _ ht, hw _ ht]
    have hVn : (G.card : ℝ) * (V s / G.card) = V s := by field_simp
    have hVvn : (G.card : ℝ) * ((V s - v) / G.card) = V s - v := by field_simp
    by_cases hb : C.bad s official
    · rw [ite_eq_left (⟨Or.inl hb, rfl⟩ : (C.bad s official ∨ 0 < V s) ∧ target s = target s),
        ite_eq_left (Or.inl hb : C.bad s official ∨ 0 < V s), ite_eq_left (Or.inl hb : C.bad s official ∨ v < V s)]
      linarith
    · by_cases hVv : v < V s
      · have hV0 : 0 < V s := lt_trans hT.parcel hVv
        rw [ite_eq_left (⟨Or.inr hV0, rfl⟩ : (C.bad s official ∨ 0 < V s) ∧ target s = target s),
          ite_eq_left (Or.inr hV0 : C.bad s official ∨ 0 < V s),
          ite_eq_left (Or.inr hVv : C.bad s official ∨ v < V s)]
        linarith
      · by_cases hV0 : 0 < V s
        · rw [ite_eq_left (⟨Or.inr hV0, rfl⟩ : (C.bad s official ∨ 0 < V s) ∧ target s = target s),
            ite_eq_left (Or.inr hV0 : C.bad s official ∨ 0 < V s),
            ite_eq_right (by tauto : ¬ (C.bad s official ∨ v < V s))]
          push Not at hVv
          linarith
        · rw [ite_eq_right (by tauto : ¬ ((C.bad s official ∨ 0 < V s) ∧ target s = target s)),
            ite_eq_right (by tauto : ¬ (C.bad s official ∨ 0 < V s)),
            ite_eq_right (by tauto : ¬ (C.bad s official ∨ v < V s))]
          linarith
  · refine ⟨s₁, target s₁, hT.target_mem s₁, ?_⟩
    have := bad_official_harms_target hT hs₁
    rw [hT.compensated s₁ _ (hT.target_mem s₁), hw _ (hT.target_mem s₁)] at this
    exact this

/-- **(d) The veil rejects uncompensated takings when compensation at value is feasible (every chooser),** given
equal starting positions. -/
theorem uncompensated_not_justified {G : Finset W.Being} {lk lu : C.Law} {official : W.Being}
    {target : C.State → W.Being} {V : C.State → ℝ} {v : ℝ} {w : W.Being → ℝ}
    (hT : Takings C G lk lu official target V v w) {w0 : ℝ} (hw : ∀ b ∈ G, w b = w0) (hk : lk ∈ C.feasible) :
    ¬ C.Justified lu :=
  fun h => h.2 lk hk (compensation_superior hT hw)

end Takings

/-! ## 5. (e) Data and information goods -/

section Data

variable {ι : Type*}

/-- The surplus from an existing non-rival good when an exclusive right prices it at `p`: only the users who value it
at least `p` use it (copying costs nothing, so the price is a transfer, not a cost). -/
noncomputable def excluded (θ : ι → ℝ) (U : Finset ι) (p : ℝ) : ℝ :=
  ∑ i ∈ U.filter (fun i => p ≤ θ i), θ i

/-- **(e) Exclusion from a non-rival good loses value.** Open access gives every user its value; exclusion at a price
gives only those who pay. -/
theorem exclusion_loss {θ : ι → ℝ} {U : Finset ι} {p : ℝ} (hθ : ∀ i ∈ U, 0 ≤ θ i) :
    excluded θ U p ≤ ∑ i ∈ U, θ i := by
  classical
  unfold excluded
  rw [← Finset.sum_filter_add_sum_filter_not U (fun i => p ≤ θ i) θ]
  have : 0 ≤ ∑ i ∈ U.filter (fun i => ¬ p ≤ θ i), θ i :=
    Finset.sum_nonneg fun i hi => hθ i (Finset.mem_filter.1 hi).1
  linarith

/-- **(e) ... strictly, if some user values the good above nothing but below the price.** -/
theorem exclusion_loss_strict {θ : ι → ℝ} {U : Finset ι} {p : ℝ} (hθ : ∀ i ∈ U, 0 ≤ θ i)
    (hloss : ∃ i ∈ U, 0 < θ i ∧ θ i < p) : excluded θ U p < ∑ i ∈ U, θ i := by
  classical
  unfold excluded
  rw [← Finset.sum_filter_add_sum_filter_not U (fun i => p ≤ θ i) θ]
  obtain ⟨i, hi, hpos, hlt⟩ := hloss
  have : 0 < ∑ i ∈ U.filter (fun i => ¬ p ≤ θ i), θ i :=
    Finset.sum_pos' (fun j hj => hθ j (Finset.mem_filter.1 hj).1)
      ⟨i, Finset.mem_filter.2 ⟨hi, not_le.2 hlt⟩, hpos⟩
  linarith

/-- The surplus of one use of personal data (value `v` to the user, harm `h` to the subject) under the subject's
control right: the use happens iff the user buys consent, at a cost `τc`, which pays iff `v - h > τc`. -/
def consentSurplus (v h τc : ℝ) : ℝ := max 0 (v - h - τc)

/-- The same under free use: the use happens unless the subject pays to stop it, at a cost `τs`. -/
def freeSurplus (v h τs : ℝ) : ℝ := max (v - h) (-τs)

/-- **(e) On a harmful use** (`v ≤ h`) control gains `min (h - v) τs` over free use. -/
theorem harmful_use {v h τc τs : ℝ} (hc : 0 ≤ τc) (hvh : v ≤ h) :
    consentSurplus v h τc - freeSurplus v h τs = min (h - v) τs := by
  unfold consentSurplus freeSurplus
  rw [max_eq_left (by linarith : v - h - τc ≤ 0)]
  rcases le_total (h - v) τs with h1 | h1
  · rw [max_eq_left (by linarith : -τs ≤ v - h), min_eq_left h1]
    ring
  · rw [max_eq_right (by linarith : v - h ≤ -τs), min_eq_right h1]
    ring

/-- **(e) On a beneficial use** (`h ≤ v`) control loses `min (v - h) τc` against free use. -/
theorem beneficial_use {v h τc τs : ℝ} (hs : 0 ≤ τs) (hvh : h ≤ v) :
    freeSurplus v h τs - consentSurplus v h τc = min (v - h) τc := by
  unfold consentSurplus freeSurplus
  rw [max_eq_left (by linarith : -τs ≤ v - h)]
  rcases le_total (v - h) τc with h1 | h1
  · rw [max_eq_left (by linarith : v - h - τc ≤ 0), min_eq_left h1]
    ring
  · rw [max_eq_right (by linarith : 0 ≤ v - h - τc), min_eq_right h1]
    ring

/-- **(e) Control against free use, in sum.** Over a finite set of uses, the subject's control right yields more
surplus than free use by exactly what it gains on the harmful uses less what it loses on the beneficial ones. -/
theorem control_minus_free (U : Finset ι) (v h : ι → ℝ) {τc τs : ℝ} (hc : 0 ≤ τc) (hs : 0 ≤ τs) :
    ∑ i ∈ U, consentSurplus (v i) (h i) τc - ∑ i ∈ U, freeSurplus (v i) (h i) τs =
      ∑ i ∈ U.filter (fun i => v i ≤ h i), min (h i - v i) τs -
        ∑ i ∈ U.filter (fun i => ¬ v i ≤ h i), min (v i - h i) τc := by
  classical
  rw [← Finset.sum_sub_distrib,
    ← Finset.sum_filter_add_sum_filter_not U (fun i => v i ≤ h i)
      (fun i => consentSurplus (v i) (h i) τc - freeSurplus (v i) (h i) τs)]
  have h1 : ∑ i ∈ U.filter (fun i => v i ≤ h i), (consentSurplus (v i) (h i) τc - freeSurplus (v i) (h i) τs) =
      ∑ i ∈ U.filter (fun i => v i ≤ h i), min (h i - v i) τs :=
    Finset.sum_congr rfl fun i hi => harmful_use hc (Finset.mem_filter.1 hi).2
  have h2 : ∑ i ∈ U.filter (fun i => ¬ v i ≤ h i), (consentSurplus (v i) (h i) τc - freeSurplus (v i) (h i) τs) =
      - ∑ i ∈ U.filter (fun i => ¬ v i ≤ h i), min (v i - h i) τc := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := beneficial_use (τc := τc) hs (le_of_lt (not_le.1 (Finset.mem_filter.1 hi).2))
    linarith
  rw [h1, h2]
  ring

/-- **(e) With costless consent the subject's control is never worse than free use, and strictly better on a harmful
use that costs something to stop.** -/
theorem control_dominates {v h τs : ℝ} (hs : 0 ≤ τs) :
    freeSurplus v h τs ≤ consentSurplus v h 0 ∧ (v < h → 0 < τs → freeSurplus v h τs < consentSurplus v h 0) := by
  unfold consentSurplus freeSurplus
  rw [sub_zero]
  refine ⟨max_le (le_max_right _ _) (by linarith [le_max_left 0 (v - h)]), fun hvh hτ => ?_⟩
  rw [max_eq_left (by linarith : v - h ≤ 0)]
  exact max_lt (by linarith) (by linarith)

variable {W : World} {C : Contract W}

/-- **(e) Ex post, the veil rejects exclusion from an existing non-rival good (every chooser).** Under premise R for
the open-access law `lo` (the creator rewarded by a lump sum, as Lex.IP's prize): if the users `G` get the total value
of the good over a common part `κ` under `lo`, and only the excluded surplus under the exclusive law `lx`, and some user
values the good below the price, then `lx` is not justified. Whether the good is created at all is the ex ante
question, Lex.IP's. -/
theorem exclusion_not_justified [Nonempty C.State] {G : Finset W.Being} {lx lo : C.Law} {U : Finset ι}
    {θ : ι → ℝ} {p : ℝ} {κ : C.State → ℝ} (hR : Redistributable C G lo)
    (hout : ∀ s b, b ∉ G → C.welfare lx s b ≤ C.welfare lo s b)
    (hx : ∀ s, total C G lx s = κ s + excluded θ U p) (ho : ∀ s, total C G lo s = κ s + ∑ i ∈ U, θ i)
    (hθ : ∀ i ∈ U, 0 ≤ θ i) (hloss : ∃ i ∈ U, 0 < θ i ∧ θ i < p) : ¬ C.Justified lx :=
  not_justified_of_surplus hR hout hx ho (exclusion_loss_strict hθ hloss)

/-- **(e) The veil rejects free use of personal data where control is worth more (every chooser).** Under premise R
for the control law `lc`: if the parties `G` get the summed surplus of the uses under each law over a common part `κ`,
and control gains more on harmful uses than it loses on beneficial ones, the free-use law `lf` is not justified. -/
theorem free_use_not_justified [Nonempty C.State] {G : Finset W.Being} {lf lc : C.Law} {U : Finset ι}
    {v h : ι → ℝ} {τc τs : ℝ} {κ : C.State → ℝ} (hc : 0 ≤ τc) (hs : 0 ≤ τs) (hR : Redistributable C G lc)
    (hout : ∀ s b, b ∉ G → C.welfare lf s b ≤ C.welfare lc s b)
    (hf : ∀ s, total C G lf s = κ s + ∑ i ∈ U, freeSurplus (v i) (h i) τs)
    (hcl : ∀ s, total C G lc s = κ s + ∑ i ∈ U, consentSurplus (v i) (h i) τc)
    (hgain : ∑ i ∈ U.filter (fun i => ¬ v i ≤ h i), min (v i - h i) τc <
      ∑ i ∈ U.filter (fun i => v i ≤ h i), min (h i - v i) τs) : ¬ C.Justified lf := by
  refine not_justified_of_surplus hR hout hf hcl ?_
  have := control_minus_free U v h hc hs
  linarith

end Data

/-! ## 6. Models: every premise consistent, and where a premise is needed

Every model below is a `Contract` over one world: five beings (0, 1, 2 individuals of the present generation, 3 an
individual of the next generation, 4 a dolphin), all on Earth in a body, and four equally likely states; in state `k`
the individual `k` is the bad actor, so G holds with every actor bad with chance one quarter. Laws are given by a
welfare table (and, where an actor's choice matters, by its payoffs and choices), so every axiom of `Lex.Axioms`
holds. -/

namespace Models

/-- Five beings: 0, 1, 2 individuals of the present generation, 3 an individual of the next, 4 a dolphin. -/
abbrev B5 := Fin 5

/-- Four states: in state `k` the individual `k` is the bad actor. -/
abbrev S4 := Fin 4

/-- The kinds: four individuals and a dolphin. -/
def kind5 : B5 → Kind := ![.human, .human, .human, .human, .animal]

/-- The generations: 3 is of the next generation. -/
def gen5 : B5 → ℕ := ![0, 0, 0, 1, 0]

/-- The world of the models. The dolphin is not an actor or a party. -/
abbrev world : World where
  Being := B5
  Entity := Empty
  kind := kind5
  substrate _ := .body
  place _ := .earth
  gen := gen5
  sentient _ := True
  party b := b ≠ 4
  actor b := b ≠ 4
  members e := e.elim
  Right := Unit
  capable _ _ := True
  Liberty := Unit
  Lineage := B5
  lineage b := b
  lives := fun b => by fin_cases b <;> simp [kind5, Kind.Lives]
  entity_backed := fun e => e.elim
  animal_sentient := fun _ _ => trivial
  animal_not_party := fun b hb => by fin_cases b <;> simp_all [kind5]
  earth_now := fun _ _ => rfl
  finite_upto := fun _ => Set.toFinite _
  lineage_kind := fun b b' h => by rw [show b = b' from h]
  finite_lineage := fun _ => Set.toFinite _
  lineage_single := fun _ _ h _ => h

/-- In state `k` the individual `k` is the bad actor. -/
def bad5 (s : S4) (b : B5) : Prop := (b : ℕ) = (s : ℕ)

/-- Whether an individual is the bad actor in a state can be decided. -/
instance (s : S4) (b : B5) : Decidable (bad5 s b) := by unfold bad5; infer_instance

/-- Chances (and standing): 2 for each individual, 1 for the dolphin. -/
noncomputable def chance5 (b : B5) : ℝ := if b = 4 then 1 else 2

/-- Each individual is the bad actor in exactly one state. -/
theorem bad_card : ∀ x : B5, x ≠ 4 → (Finset.univ.filter fun s : S4 => bad5 s x).card = 1 := by
  decide

/-- The contract of a model with laws `L`, feasible laws `feas` and welfare table `w`. Actions are reals: `pay l s b a`
is what the action `a` would give `b`, and `act l s b` is `b`'s choice, which is best for it (`hmax`) and gives it its
welfare (`hact`). Welfare is resources less suffering: the positive part of `w` is the being's share, the negative part
its suffering. -/
noncomputable abbrev mk (L : Type) (feas : Set L) (w : L → S4 → B5 → ℝ) (pay : L → S4 → B5 → ℝ → ℝ)
    (act : L → S4 → B5 → ℝ) (hact : ∀ l s b, pay l s b (act l s b) = w l s b)
    (hmax : ∀ l s b a, pay l s b a ≤ pay l s b (act l s b)) : Contract world where
  Law := L
  feasible := feas
  State := S4
  states := Finset.univ
  mem_states := Finset.mem_univ
  prob _ := 1
  prob_pos _ := one_pos
  bad := bad5
  bad_actor := by decide
  some_bad := by decide
  some_good := by decide
  bad_possible := by decide
  bad_chance_eq := fun b b' hb hb' => by
    simp only [Finset.sum_const]
    congr 1
    convert (bad_card b hb).trans (bad_card b' hb').symm
  chance := chance5
  chance_pos := fun b => by unfold chance5; split_ifs <;> norm_num
  standing := chance5
  standing_split := fun L => by simp
  copies_equal := fun b b' h => by rw [show b = b' from h]
  persons_equal := fun b b' hb hb' => by fin_cases b <;> fin_cases b' <;> simp_all [kind5, chance5]
  animal_lower := fun b b' hb hb' => by fin_cases b <;> fin_cases b' <;> simp_all [kind5, chance5]
  welfare l s b := w l s b
  suffering l s b := max (-(w l s b)) 0
  share l s b := max (w l s b) 0
  good _ x _ := x
  env l s _ _ := ∑ c : B5, max (w l s c) 0
  use l s _ _ := ∑ c : B5, max (w l s c) 0
  regen _ x := 2 * x
  suffering_nonneg := fun _ _ _ => le_max_right _ _
  suffering_sentient := fun _ _ _ h => (h trivial).elim
  consents _ _ _ := False
  consents_party := fun _ _ _ h => h.elim
  welfare_eq := fun l s b => (max_zero_sub_eq_self (w l s b)).symm
  good_mono_share := fun _ _ _ _ h => h
  good_mono_env := fun _ _ _ _ _ => le_rfl
  use_nonneg := fun _ _ _ _ => Finset.sum_nonneg fun _ _ => le_max_right _ _
  env_nonneg := fun _ _ _ _ => Finset.sum_nonneg fun _ _ => le_max_right _ _
  env_step := fun _ _ _ _ => by ring
  regen_mono := fun _ a b h => by show 2 * a ≤ 2 * b; linarith
  share_nonneg := fun _ _ _ => le_max_right _ _
  budget := fun _ _ _ _ g _ =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ g) fun _ _ _ => le_max_right _ _
  Action := ℝ
  act l s b := act l s b
  payoffIf l s b a := pay l s b a
  malice _ _ _ := 0
  malice_nonneg := fun _ _ _ => le_rfl
  malice_good := fun _ _ _ _ => rfl
  payoff_act := fun l s b => by rw [add_zero]; exact hact l s b
  selfish _ _ := True
  self_interest := fun l s b _ _ a => hmax l s b a
  mostly_selfish := fun _ _ => by norm_num
  holds _ _ _ := True
  free _ _ _ := True
  Measure := Empty
  inForce _ _ := False
  without _ m := m.elim
  without_feasible := fun _ m _ _ => m.elim
  Office := Unit
  Act := Unit
  coercive _ := False
  checks _ _ _ := True
  needs _ _ := ∅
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

/-- A model in which no actor's choice matters: every action gives the welfare. -/
noncomputable abbrev mk0 (L : Type) (feas : Set L) (w : L → S4 → B5 → ℝ) : Contract world :=
  mk L feas w (fun l s b _ => w l s b) (fun _ _ _ => 0) (fun _ _ _ => rfl) (fun _ _ _ _ => le_rfl)

/-! ### (a) The commons world -/

/-- The laws of the commons world: open access, tradable quotas, and quotas whose enforcement costs more than they
save. -/
inductive CLaw
  | openAccess
  | quota
  | costly
  deriving DecidableEq

/-- The commons world: users 0 and 1, average yield `4 - X`, effort cost 1, so the efficient total is `3/2` and the
equilibrium efforts are 1 each. Open access gives each user its rent 1; quotas of `3/4` each give `9/8`; costly quotas
give `7/8`; every other being gets 0. -/
noncomputable def cW : CLaw → S4 → B5 → ℝ
  | .openAccess, _, b => if b = 0 ∨ b = 1 then 1 else 0
  | .quota, _, b => if b = 0 ∨ b = 1 then 9 / 8 else 0
  | .costly, _, b => if b = 0 ∨ b = 1 then 7 / 8 else 0

/-- The commons world with the feasible laws `F`. -/
noncomputable abbrev commonsM (F : Set CLaw) : Contract world := mk0 CLaw F cW

/-- The two users. -/
def users : Finset B5 := {0, 1}

/-- At one unit of effort each, the two users' total effort is 2. -/
theorem tot_users : tot users (fun _ => (1 : ℝ)) = 2 := by
  simp [tot, users]

/-- **`Commons` is consistent**: the commons world satisfies it, with open access and quotas. -/
theorem commons_premise (F : Set CLaw) :
    Commons (commonsM F) users .openAccess .quota (fun X => 4 - 1 * X) 1 (3 / 2) (-1) (fun _ => 1)
      (fun _ _ => 0) where
  actor := by decide
  two := ⟨0, by decide, 1, by decide, by decide⟩
  nash := by
    intro i _
    refine ⟨by norm_num, fun y _ => ?_⟩
    rw [tot_users]
    nlinarith [sq_nonneg (y - 1)]
  efficient := by
    have := linear_efficient (a := 4) (b := 1) (c := 1) one_pos (by norm_num)
    norm_num at this ⊢
    exact this
  used := by rw [tot_users]; norm_num
  smooth := by
    rw [tot_users]
    convert ((hasDerivAt_id' (2 : ℝ)).const_mul 1).const_sub 4 using 1
    norm_num
  crowding := by norm_num
  open_welfare := by
    intro s b hb
    rw [tot_users]
    have : b = 0 ∨ b = 1 := by simpa [users] using hb
    show cW .openAccess s b = _
    simp only [cW, ite_eq_left this]
    norm_num
  quota_welfare := by
    intro s b hb
    rw [tot_users]
    have : b = 0 ∨ b = 1 := by simpa [users] using hb
    show cW .quota s b = _
    simp only [cW, ite_eq_left this]
    norm_num
  outside := by
    intro s b hb
    have : ¬ (b = 0 ∨ b = 1) := by simpa [users] using hb
    show cW .openAccess s b ≤ cW .quota s b
    simp only [cW, ite_eq_right this]
    exact le_rfl

/-- In the commons world, with every law feasible, the veil rejects open access (`openAccess_not_justified`). -/
theorem commons_open_not_justified : ¬ (commonsM Set.univ).Justified .openAccess :=
  openAccess_not_justified (commons_premise Set.univ) trivial

/-- The quota law gives every being at least what any law of the commons world gives it. -/
theorem quota_le (l : CLaw) (s : S4) (b : B5) : cW l s b ≤ cW .quota s b := by
  cases l <;> simp only [cW] <;> split_ifs <;> norm_num

/-- In the commons world the quota law is justified. -/
theorem commons_quota_justified : (commonsM Set.univ).Justified .quota :=
  ⟨trivial, fun l _ => Contract.not_superior_of_le fun s b => quota_le l s b⟩

/-- **The rights regime's full rent is needed.** If the only feasible rights regime costs more to enforce than it
saves (each user then gets `7/8 < 1`), open access is justified. -/
theorem costly_rights_open_justified : (commonsM {.openAccess, .costly}).Justified .openAccess := by
  refine ⟨Or.inl rfl, fun l hl => Contract.not_superior_of_le fun s b => ?_⟩
  rcases hl with rfl | rfl
  · exact le_rfl
  · show cW .costly s b ≤ cW .openAccess s b
    simp only [cW]
    split_ifs <;> norm_num

/-! ### (b) The Coase worlds -/

/-- Coase laws: who holds the right (`true`: the doer 0; `false`: the neighbour 1), with a transfer from the doer to
the neighbour in each state (the redistribution). -/
abbrev KLaw := Bool × (S4 → ℝ)

/-- The welfare of a Coase world with base payoffs `base r` of the doer and the neighbour under the assignment `r`;
every other being gets 2. -/
noncomputable def kW (base : Bool → ℝ × ℝ) (l : KLaw) (s : S4) (b : B5) : ℝ :=
  if b = 0 then (base l.1).1 - l.2 s else if b = 1 then (base l.1).2 + l.2 s else 2

/-- With bargaining costs: the doer gains 3, the neighbour loses 1, bargaining costs 1, bases 2 each. With the right,
the doer acts: `(5, 1)`, joint surplus 6. With the right to the neighbour they bargain (gain 2 > cost 1): `(3, 2)`,
joint surplus 5. -/
def tcBase : Bool → ℝ × ℝ
  | true => (5, 1)
  | false => (3, 2)

/-- Without bargaining costs: the efficient joint surplus 4 either way; only the split differs. -/
def zeroBase : Bool → ℝ × ℝ
  | true => (3, 1)
  | false => (1, 3)

/-- A Coase world, every law feasible. -/
noncomputable abbrev coaseM (base : Bool → ℝ × ℝ) : Contract world := mk0 KLaw Set.univ (kW base)

/-- The parties. -/
def parties : Finset B5 := {0, 1}

/-- A sum over the two parties. -/
theorem sum_parties (f : B5 → ℝ) : ∑ b ∈ parties, f b = f 0 + f 1 :=
  Finset.sum_pair (by decide)

/-- **Premise R is consistent**: in a Coase world every law is redistributable among the parties. -/
theorem coase_redistributable (base : Bool → ℝ × ℝ) (l : KLaw) : Redistributable (coaseM base) parties l := by
  intro τ hτ
  refine ⟨(l.1, fun s => l.2 s - τ s 0), trivial, fun s b => ?_⟩
  have h0 := hτ s
  rw [sum_parties] at h0
  show kW base (l.1, fun s => l.2 s - τ s 0) s b = kW base l s b + _
  by_cases hb0 : b = 0
  · subst hb0
    rw [ite_eq_left (by decide : (0 : B5) ∈ parties)]
    simp [kW]
    ring
  · by_cases hb1 : b = 1
    · subst hb1
      rw [ite_eq_left (by decide : (1 : B5) ∈ parties)]
      simp [kW]
      linarith
    · have : b ∉ parties := by simp [parties, hb0, hb1]
      rw [ite_eq_right this]
      simp [kW, hb0, hb1]

/-- The parties' total in a Coase world. -/
theorem total_kW (base : Bool → ℝ × ℝ) (l : KLaw) (s : S4) :
    total (coaseM base) parties l s = (base l.1).1 + (base l.1).2 := by
  unfold total
  rw [sum_parties]
  show kW base l s 0 + kW base l s 1 = _
  simp [kW]

/-- **Coase in the veil, in a model.** With bargaining costs, the law giving the right to the neighbour (who values it
less) is not justified (`coase_veil`, with `S = 2`, `τ = 1`): the redistribution of the doer's law beats it. -/
theorem coase_tc_not_justified : ¬ (coaseM tcBase).Justified (false, fun _ => 0) := by
  have : Nonempty (coaseM tcBase).State := ⟨(0 : S4)⟩
  refine coase_veil (G := parties) (lr := (true, fun _ => 0)) (κ := fun _ => 4) (S := 2) (dw := 0) (τ := 1)
    (coase_redistributable tcBase _) (fun s b hb => ?_) (fun s => ?_) (fun s => ?_) one_pos (by norm_num)
  · have hb0 : b ≠ 0 := fun h => hb (by rw [h]; decide)
    have hb1 : b ≠ 1 := fun h => hb (by rw [h]; decide)
    show kW tcBase _ s b ≤ kW tcBase _ s b
    simp [kW, hb0, hb1]
  · rw [total_kW]
    simp [tcBase, reached]
    norm_num
  · rw [total_kW]
    simp [tcBase, reached]
    norm_num

/-- **Positive transaction costs are needed.** Without them the law giving the right to the neighbour, with the
transfer that equalizes the parties, is justified: no law gives everyone at least 2 and someone more, since the parties
share 4. -/
theorem zero_tc_justified : (coaseM zeroBase).Justified (false, fun _ => -1) := by
  have hl : ∀ s b, (coaseM zeroBase).welfare (false, fun _ => -1) s b = 2 := by
    intro s b
    show kW zeroBase (false, fun _ => -1) s b = 2
    unfold kW
    split_ifs <;> simp [zeroBase] <;> norm_num
  refine ⟨trivial, fun l' _ => ?_⟩
  by_cases h : ∃ s b, (coaseM zeroBase).welfare l' s b < 2
  · exact Contract.not_superior_of_floor (fun s b => (hl s b).ge) h
  · push Not at h
    refine Contract.not_superior_of_le fun s b => ?_
    rw [hl]
    have h0 := h s 0
    have h1 := h s 1
    obtain ⟨r, t⟩ := l'
    change 2 ≤ kW zeroBase (r, t) s 0 at h0
    change 2 ≤ kW zeroBase (r, t) s 1 at h1
    change kW zeroBase (r, t) s b ≤ 2
    by_cases hb0 : b = 0
    · subst hb0
      cases r <;> simp [kW, zeroBase] at h0 h1 ⊢ <;> linarith
    · by_cases hb1 : b = 1
      · subst hb1
        cases r <;> simp [kW, zeroBase] at h0 h1 ⊢ <;> linarith
      · simp [kW, hb0, hb1]

/-- The Coase world with bargaining costs and no redistribution: only the two assignments, without transfers. -/
noncomputable abbrev coaseNoR : Contract world := mk0 Bool Set.univ fun r s b => kW tcBase (r, fun _ => 0) s b

/-- **Premise R is needed.** Without the redistribution, the law giving the right to the neighbour is justified
although the doer's law reaches more joint surplus: a maximin-type chooser prefers the neighbour's law, which leaves
nobody below 2. -/
theorem no_redistribution_justified : coaseNoR.Justified false := by
  refine ⟨trivial, fun l' _ => ?_⟩
  cases l'
  · exact Contract.superior_irrefl _
  · refine Contract.not_superior_of_floor (t := 2) (fun s b => ?_) ⟨(0 : S4), (1 : B5), ?_⟩
    · show 2 ≤ kW tcBase (false, fun _ => 0) s b
      unfold kW
      split_ifs <;> norm_num [tcBase]
    · show kW tcBase (true, fun _ => 0) 0 1 < 2
      simp [kW, tcBase]

/-! ### (c) The trust world -/

/-- The take, clamped to the stock `[0, 2]`. -/
noncomputable def clamp (a : ℝ) : ℝ := max 0 (min a 2)

/-- No take exceeds the stock. -/
theorem clamp_le (a : ℝ) : clamp a ≤ 2 := max_le (by norm_num) (min_le_right _ _)

/-- Taking 2 takes the whole stock. -/
theorem clamp_two : clamp 2 = 2 := by norm_num [clamp]

/-- The trust world's welfare: under present ownership (`false`) the owner 0 takes `k` of a stock of 2 and the later
individual 3 gets the rest; under the trust (`true`) each gets 1; every other being gets 0. -/
noncomputable def tW (k : ℝ) (l : Bool) (_ : S4) (b : B5) : ℝ :=
  if l then (if b = 0 ∨ b = 3 then 1 else 0) else (if b = 0 then k else if b = 3 then 2 - k else 0)

/-- The trust world with a self-interested owner: it gets its take (`clamp a`) and chooses to take everything. -/
noncomputable abbrev trustM : Contract world :=
  mk Bool Set.univ (tW 2) (fun l s b a => if l = false ∧ b = 0 then clamp a else tW 2 l s b)
    (fun l _ b => if l = false ∧ b = 0 then 2 else 0)
    (fun l s b => by
      by_cases h : l = false ∧ b = 0
      · obtain ⟨rfl, rfl⟩ := h
        have hc : false = false ∧ (0 : B5) = 0 := ⟨rfl, rfl⟩
        rw [ite_eq_left hc, ite_eq_left hc, clamp_two]
        simp [tW]
      · rw [ite_eq_right h])
    (fun l s b a => by
      by_cases h : l = false ∧ b = 0
      · obtain ⟨rfl, rfl⟩ := h
        have hc : false = false ∧ (0 : B5) = 0 := ⟨rfl, rfl⟩
        rw [ite_eq_left hc, ite_eq_left hc, ite_eq_left hc, clamp_two]
        exact clamp_le a
      · rw [ite_eq_right h, ite_eq_right h])

/-- **`PresentOwnership` is consistent**: the trust world satisfies it. -/
theorem present_premise : PresentOwnership trustM false true 0 3 id id 2 clamp where
  owner_actor := by decide
  distinct := by decide
  equal_chance := by show chance5 0 = chance5 3; simp [chance5]
  range := fun a => ⟨le_max_left _ _, clamp_le a⟩
  onto := ⟨2, clamp_two⟩
  payoff := fun s a => by
    show (if false = false ∧ (0 : B5) = 0 then clamp a else tW 2 false s 0) = id (clamp a)
    rw [ite_eq_left (⟨rfl, rfl⟩ : false = false ∧ (0 : B5) = 0)]
    rfl
  self_only := strictMonoOn_id
  owner_welfare := fun s => by
    show tW 2 false s 0 = clamp (if false = false ∧ (0 : B5) = 0 then 2 else 0)
    simp [tW, clamp_two]
  later_welfare := fun s => by
    show tW 2 false s 3 = 2 - clamp (if false = false ∧ (0 : B5) = 0 then 2 else 0)
    simp [tW, clamp_two]
  trust_owner := fun s => by show tW 2 true s 0 = 2 / 2; simp [tW]
  trust_later := fun s => by show tW 2 true s 3 = 2 / 2; simp [tW]
  others := fun s b h0 h3 => by show tW 2 false s b = tW 2 true s b; simp [tW, h0, h3]
  concave := concaveOn_id (convex_Icc 0 2)
  increasing := by norm_num

/-- In the trust world the veil rejects present ownership (`presentOwnership_not_justified`). -/
theorem present_not_justified : ¬ trustM.Justified false :=
  presentOwnership_not_justified present_premise trivial

/-- In the trust world the trust is justified: the only other law, present ownership, is beaten by it
(`trusteeship_superior`), so it is not superior to it. -/
theorem trust_justified : trustM.Justified true := by
  refine ⟨trivial, fun l' _ => ?_⟩
  cases l'
  · intro hs
    exact Contract.superior_asymm (trusteeship_superior present_premise) hs
  · exact Contract.superior_irrefl _

/-- Taking 1 takes half the stock. -/
theorem clamp_one : clamp 1 = 1 := by norm_num [clamp]

/-- The lesser of two shares of a stock of 2 is at most 1. -/
theorem min_half (x : ℝ) : min x (2 - x) ≤ 1 := by
  rcases le_total x 1 with h | h
  · exact (min_le_left _ _).trans h
  · exact (min_le_right _ _).trans (by linarith)

/-- The trust world with an owner who cares for the next generation as for itself (as if later generations could
bid): its payoff is the lesser of its take and what it leaves, which is best at half, and it takes half. -/
noncomputable abbrev altruistM : Contract world :=
  mk Bool Set.univ (tW 1) (fun l s b a => if l = false ∧ b = 0 then min (clamp a) (2 - clamp a) else tW 1 l s b)
    (fun l _ b => if l = false ∧ b = 0 then 1 else 0)
    (fun l s b => by
      by_cases h : l = false ∧ b = 0
      · obtain ⟨rfl, rfl⟩ := h
        have hc : false = false ∧ (0 : B5) = 0 := ⟨rfl, rfl⟩
        rw [ite_eq_left hc, ite_eq_left hc, clamp_one]
        norm_num [tW]
      · rw [ite_eq_right h])
    (fun l s b a => by
      by_cases h : l = false ∧ b = 0
      · obtain ⟨rfl, rfl⟩ := h
        have hc : false = false ∧ (0 : B5) = 0 := ⟨rfl, rfl⟩
        rw [ite_eq_left hc, ite_eq_left hc, ite_eq_left hc, clamp_one,
          show min (1 : ℝ) (2 - 1) = 1 by norm_num]
        exact min_half _
      · rw [ite_eq_right h, ite_eq_right h])

/-- **That the owner gains from its own take alone is needed.** In the trust world with an owner who cares for the
next generation as for itself, every field of `PresentOwnership` but `self_only` can be met (its payoff, the lesser of
the two shares, is not increasing in its take), the owner keeps half, and present ownership is justified: it gives
every being what the trust gives. -/
theorem altruist_justified : altruistM.Justified false := by
  have heq : ∀ s b, altruistM.welfare false s b = altruistM.welfare true s b := by
    intro s b
    show tW 1 false s b = tW 1 true s b
    fin_cases b <;> norm_num [tW]
  refine ⟨trivial, fun l' _ => Contract.not_superior_of_le fun s b => ?_⟩
  cases l'
  · exact le_rfl
  · exact (heq s b).ge

/-! ### (d) The takings world -/

/-- The laws of the takings world: compensation at value, and no compensation. -/
inductive TkLaw
  | comp
  | uncomp
  deriving DecidableEq

/-- Project values by state: 3 (an efficient project), 1/2 (worth less than the parcel), 0, 0. The official is
individual 2, bad in state 2. -/
noncomputable def Vt : S4 → ℝ := ![3, 1 / 2, 0, 0]

open Classical in
/-- The takings world's welfare, with owners 0 and 1 (starting positions `w`), parcels worth 1, the target owner 0,
and every other being at `o`. -/
noncomputable def tkW (w : B5 → ℝ) (o : ℝ) : TkLaw → S4 → B5 → ℝ
  | .comp, s, b => if b = 0 ∨ b = 1 then
      w b + 1 + (if bad5 s 2 ∨ 1 < Vt s then (Vt s - 1) / 2 else 0) else o
  | .uncomp, s, b => if b = 0 ∨ b = 1 then
      w b + 1 - (if (bad5 s 2 ∨ 0 < Vt s) ∧ b = 0 then 1 else 0) + (if bad5 s 2 ∨ 0 < Vt s then Vt s / 2 else 0)
      else o

/-- The takings world. -/
noncomputable abbrev takeM (w : B5 → ℝ) (o : ℝ) : Contract world := mk0 TkLaw Set.univ (tkW w o)

/-- There are two parties. -/
theorem card_parties : ((parties.card : ℕ) : ℝ) = 2 := by
  simp [parties]

/-- The parties are the individuals 0 and 1. -/
theorem mem_parties {b : B5} : b ∈ parties ↔ b = 0 ∨ b = 1 := by
  simp [parties]

/-- **`Takings` is consistent**: the takings world satisfies it, for any starting positions. -/
theorem takings_premise (w : B5 → ℝ) (o : ℝ) :
    Takings (takeM w o) parties .comp .uncomp 2 (fun _ => 0) Vt 1 w where
  official_actor := by decide
  equal_chance := fun b hb b' hb' => by
    show chance5 b = chance5 b'
    rw [mem_parties] at hb hb'
    rcases hb with rfl | rfl <;> rcases hb' with rfl | rfl <;> simp [chance5]
  target_mem := fun _ => by decide
  two := by decide
  parcel := one_pos
  compensated := fun s b hb => by
    show tkW w o .comp s b = _
    rw [card_parties]
    simp only [tkW, ite_eq_left (mem_parties.1 hb)]
    congr 1
    split_ifs <;> rfl
  uncompensated := fun s b hb => by
    show tkW w o .uncomp s b = _
    rw [card_parties]
    simp only [tkW, ite_eq_left (mem_parties.1 hb)]
    congr 1
    · congr 1
      split_ifs <;> rfl
    · split_ifs <;> rfl
  outside := fun s b hb => by
    show tkW w o .uncomp s b = tkW w o .comp s b
    simp only [tkW, ite_eq_right (fun h => hb (mem_parties.2 h))]

/-- In the takings world with equal starting positions, the veil rejects uncompensated takings
(`uncompensated_not_justified`). -/
theorem uncomp_not_justified : ¬ (takeM (fun _ => 0) 0).Justified .uncomp :=
  uncompensated_not_justified (takings_premise _ _) (w0 := 0) (fun _ _ => rfl) trivial

/-- A rich owner 0 (starting position 4) and a poor owner 1 (0); every other being at 10. -/
def richW : B5 → ℝ := ![4, 0, 0, 0, 0]

/-- **Equal starting positions are needed.** With a rich target and a poor fellow owner, uncompensated takings are
justified: they never leave anyone below 1, while compensation leaves the poor owner at `1/2` when the bad official
takes. A maximin-type chooser prefers them: distribution is for the redistribution of starting endowments, not for
the takings rule. -/
theorem rich_owner_justified : (takeM richW 10).Justified .uncomp := by
  refine ⟨trivial, fun l' _ => ?_⟩
  cases l'
  · refine Contract.not_superior_of_floor (t := 1) (fun s b => ?_) ⟨(2 : S4), (1 : B5), ?_⟩
    · show 1 ≤ tkW richW 10 .uncomp s b
      unfold tkW
      fin_cases s <;> fin_cases b <;> simp [richW, Vt, bad5] <;> norm_num
    · show tkW richW 10 .comp 2 1 < 1
      simp [tkW, richW, Vt, bad5]
      norm_num
  · exact Contract.superior_irrefl _

end Models

end Lex.Property
