/-
Lex.Markets: the welfare theorems, and what the veil makes of free markets.

Premise I and the conclusion examined here: people mostly follow their self-interest; hence a free market economy with
regulation limited to market failures.

**What is derived.**
1. In a finite exchange economy (finitely many agents and goods, endowments, utilities):
   - the **first welfare theorem**: with locally nonsatiated utilities, every competitive equilibrium allocation is
     Pareto efficient (`Economy.Equilibrium.paretoEfficient`), and it is in the core (`Equilibrium.inCore`);
   - **voluntary exchange**: in equilibrium nobody is worse off than with its endowment (`Equilibrium.voluntary`),
     and no group can re-trade its bundles to mutual benefit (`Equilibrium.no_retrade`);
   - the **second welfare theorem**, in general (not only a special case): with locally nonsatiated utilities and
     convex preferences every Pareto-efficient allocation is supported by prices (`ParetoEfficient.supported`); with
     continuity and positive bundles as well, it is a competitive equilibrium after a redistribution of the
     endowments (`ParetoEfficient.equilibrium_after_redistribution`). The proof separates two convex sets
     (Hahn-Banach, Mathlib's `geometric_hahn_banach_open`).
2. In Lex, for any world with finitely many beings and any contract, under the premises below:
   - **the veil never rejects a free market on grounds of efficiency** (`market_efficient`: a free market law is
     `Efficient`, P6), and every law the veil ranks above it (`Superior`) makes some being worse off in some state
     (`superior_to_market`): the veil can reject a market only on grounds of distribution. No chooser is used, so
     this holds for every chooser;
   - **from the veil** (`Contract.Justified`): a justified law wastes nothing (`Justified.allocation_efficient`),
     curtails no trade both sides want (`Justified.no_retrade`, `not_justified_of_retrade`; a ban on trade is
     rejected, `autarky_not_justified`), is supported by prices (`Justified.supported`), and, with continuity and
     positive bundles, **is a free market after a redistribution** (`Justified.marketAfterRedistribution`). These
     hold for the veil as defined (every increasing concave chooser weakly, some chooser strictly).

**Premises** (about the world, each a hypothesis):
- M1 `OwnBundle`: a being's welfare is its own utility of its own bundle (no externalities);
- M2 `Scarce`: every feasible law brings about a feasible allocation (no law makes goods from nothing);
- M3 `Nonsatiated`: utilities are locally nonsatiated;
- M4 `Rich`: laws can bring about any feasible allocation (needed only for the derivations from the veil);
- for the second welfare theorem: convex preferences (`ConvexPrefs`), continuity on the nonnegative bundles, and a
  positive amount of every good for every being in the justified allocation (the cheaper-point condition);
- built into `MarketLaw`: every being takes prices as given and maximizes its utility (premise I in its strongest
  form, in every state). Market power, fraud and the other market failures are for `Lex.MarketFailures`.

**Needed and consistent.** Each model is a `Contract`, so every axiom of `Lex.Axioms` holds in it:
`nonsatiation_needed`, `externality_needed`, `scarcity_needed`, `richness_needed` and `convexity_needed` each drop one
premise, keep the others, and break the conclusion. `marketC_premises`, `lStar_market` and `leontief_consistent` show
the premises hold together, with a justified law that is a free market after a redistribution. Not shown needed:
continuity and the positivity of bundles (standard: Arrow's exceptional case).

**Not derivable: laissez-faire.** A free market from the endowments as they are is efficient but need not be
justified: in `laissezFaire_rejected` (every premise holds) the veil rejects the market from unequal endowments in
favour of the market from equal ones, which is justified. The veil derives "free market after a redistribution",
not "free market from any starting point".

**Suggested priority rule: none.** Read the redistribution as the correction of a market failure (nobody can insure,
before birth, against the position they will be born into), and the conclusion is
derived, not ranked. Markets without redistribution would need a priority rule above the veil
(`Contract.JustifiedWithin` the market laws), and `laissezFaire_rejected` shows it then overrides the veil.
-/
import Lex.Axioms

open Finset

namespace Lex.Markets

/-! ## 1. A finite exchange economy and the first welfare theorem -/

section Economy

variable {A G : Type} [Fintype A] [Fintype G]

/-- The value of the bundle `x` at the prices `p`. -/
def cost (p x : G → ℝ) : ℝ := ∑ g, p g * x g

/-- A finite exchange economy: finitely many agents (`A`) and goods (`G`), each agent's endowment, and each agent's
utility over bundles. Bundles are vectors of quantities; only nonnegative bundles are consumed. -/
structure Economy (A G : Type) where
  endow : A → G → ℝ
  u : A → (G → ℝ) → ℝ

namespace Economy

variable (E : Economy A G)

/-- The bundle `y` is in agent `i`'s budget set at the prices `p`: it is nonnegative and costs no more than `i`'s
endowment. -/
def Budget (p : G → ℝ) (i : A) (y : G → ℝ) : Prop :=
  0 ≤ y ∧ cost p y ≤ cost p (E.endow i)

/-- A feasible allocation: every bundle nonnegative, and of every good no more is used than there is (free
disposal). -/
def Feasible (x : A → G → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ ∀ g, ∑ i, x i g ≤ ∑ i, E.endow i g

/-- A competitive equilibrium: nonnegative prices `p` and a feasible allocation `x` (markets clear, with free
disposal) in which every agent's bundle is in its budget set and maximizes its utility over that set. -/
def Equilibrium (p : G → ℝ) (x : A → G → ℝ) : Prop :=
  0 ≤ p ∧ E.Feasible x ∧ ∀ i, E.Budget p i (x i) ∧ ∀ y, E.Budget p i y → E.u i y ≤ E.u i (x i)

/-- The allocation `y` Pareto-dominates `x`: every agent likes its bundle under `y` at least as much, and some agent
strictly more. -/
def Dominates (y x : A → G → ℝ) : Prop :=
  (∀ i, E.u i (x i) ≤ E.u i (y i)) ∧ ∃ i, E.u i (x i) < E.u i (y i)

/-- A Pareto-efficient allocation: feasible, and no feasible allocation dominates it. -/
def ParetoEfficient (x : A → G → ℝ) : Prop :=
  E.Feasible x ∧ ∀ y, E.Feasible y → ¬ E.Dominates y x

/-- The coalition `S` blocks the allocation `x`: trading only among themselves, from their own endowments, its
members can each do at least as well as under `x`, and one of them better. -/
def Blocks (S : Finset A) (x : A → G → ℝ) : Prop :=
  ∃ y : A → G → ℝ, (∀ i ∈ S, 0 ≤ y i) ∧ (∀ g, ∑ i ∈ S, y i g ≤ ∑ i ∈ S, E.endow i g) ∧
    (∀ i ∈ S, E.u i (x i) ≤ E.u i (y i)) ∧ ∃ i ∈ S, E.u i (x i) < E.u i (y i)

/-- The core: feasible allocations that no coalition blocks. -/
def InCore (x : A → G → ℝ) : Prop :=
  E.Feasible x ∧ ∀ S, ¬ E.Blocks S x

/-- The same agents and utilities with the endowments `ω`. -/
def withEndow (ω : A → G → ℝ) : Economy A G := ⟨ω, E.u⟩

end Economy

/-- **Local nonsatiation.** Arbitrarily close to every nonnegative bundle (in every good) there is a nonnegative
bundle the agent strictly prefers. -/
def LNS (u : (G → ℝ) → ℝ) : Prop :=
  ∀ x : G → ℝ, 0 ≤ x → ∀ ε > 0, ∃ y : G → ℝ, 0 ≤ y ∧ (∀ g, |y g - x g| < ε) ∧ u x < u y

/-- **Strictly increasing** utility: more of every good is strictly better. -/
def StrictlyIncreasing (u : (G → ℝ) → ℝ) : Prop :=
  ∀ x y : G → ℝ, 0 ≤ x → (∀ g, x g < y g) → u x < u y

omit [Fintype G] in
/-- A strictly increasing utility is locally nonsatiated. -/
theorem StrictlyIncreasing.lns {u : (G → ℝ) → ℝ} (h : StrictlyIncreasing u) : LNS u := by
  intro x hx ε hε
  refine ⟨fun g => x g + ε / 2, fun g => ?_, fun g => ?_, h x _ hx fun g => by linarith⟩
  · have := hx g
    show (0 : ℝ) ≤ x g + ε / 2
    simp only [Pi.zero_apply] at this
    linarith
  · rw [add_sub_cancel_left, abs_of_pos (by linarith)]
    linarith

/-- Cost is monotone in the bundle at nonnegative prices. -/
theorem cost_mono {p x y : G → ℝ} (hp : 0 ≤ p) (h : ∀ g, x g ≤ y g) : cost p x ≤ cost p y :=
  Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (h g) (hp g)

/-- A nonnegative bundle has nonnegative cost at nonnegative prices. -/
theorem cost_nonneg {p x : G → ℝ} (hp : 0 ≤ p) (hx : 0 ≤ x) : 0 ≤ cost p x :=
  Finset.sum_nonneg fun g _ => mul_nonneg (hp g) (hx g)

/-- The cost of a sum of bundles is the sum of their costs. -/
theorem cost_add (p x y : G → ℝ) : cost p (x + y) = cost p x + cost p y := by
  simp only [cost, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- The cost of a difference of bundles is the difference of their costs. -/
theorem cost_sub (p x y : G → ℝ) : cost p (x - y) = cost p x - cost p y := by
  simp only [cost, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- Scaling a bundle scales its cost. -/
theorem cost_smul (p x : G → ℝ) (t : ℝ) : cost p (t • x) = t * cost p x := by
  simp only [cost, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun g _ => by ring

omit [Fintype A] in
/-- The cost of a sum of finitely many bundles is the sum of their costs. -/
theorem cost_sum (p : G → ℝ) (S : Finset A) (x : A → G → ℝ) :
    cost p (∑ i ∈ S, x i) = ∑ i ∈ S, cost p (x i) := by
  simp only [cost, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

/-- Taking `δ` of every good off a bundle lowers its cost by `δ` times the sum of the prices. -/
theorem cost_sub_const (p x : G → ℝ) (δ : ℝ) : cost p (fun g => x g - δ) = cost p x - δ * ∑ g, p g := by
  simp only [cost, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun g _ => by ring

/-- Bundles within `δ` of each other in every good differ in cost by at most `δ` times the sum of the prices. -/
theorem cost_close {p x y : G → ℝ} (hp : 0 ≤ p) {δ : ℝ} (h : ∀ g, |y g - x g| < δ) :
    cost p y ≤ cost p x + δ * ∑ g, p g := by
  have : cost p y - cost p x ≤ δ * ∑ g, p g := by
    rw [← cost_sub, Finset.mul_sum]
    refine Finset.sum_le_sum fun g _ => ?_
    rw [mul_comm δ]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (h g).le) (hp g)
  linarith

omit [Fintype A] in
/-- If a group's bundles add up to no more of any good than other bundles do, they cost no more in total at
nonnegative prices. -/
theorem sum_cost_le {p : G → ℝ} (hp : 0 ≤ p) {S : Finset A} {x y : A → G → ℝ}
    (h : ∀ g, ∑ i ∈ S, x i g ≤ ∑ i ∈ S, y i g) : ∑ i ∈ S, cost p (x i) ≤ ∑ i ∈ S, cost p (y i) := by
  rw [← cost_sum, ← cost_sum]
  exact cost_mono hp fun g => by simpa only [Finset.sum_apply] using h g

/-- **Local nonsatiation makes budgets bind.** If `x` maximizes a locally nonsatiated utility over the nonnegative
bundles costing at most `w`, then every nonnegative bundle at least as good as `x` costs at least `w`. -/
theorem le_cost_of_lns {u : (G → ℝ) → ℝ} {p : G → ℝ} {w : ℝ} {x : G → ℝ} (hp : 0 ≤ p) (hu : LNS u)
    (hx : ∀ y, 0 ≤ y → cost p y ≤ w → u y ≤ u x) {y : G → ℝ} (hy : 0 ≤ y) (hxy : u x ≤ u y) :
    w ≤ cost p y := by
  by_contra! hlt
  have hP : 0 ≤ ∑ g, p g := Finset.sum_nonneg fun g _ => hp g
  have hεpos : 0 < (w - cost p y) / (∑ g, p g + 1) := div_pos (by linarith) (by linarith)
  obtain ⟨z, hz, hzy, hlt'⟩ := hu y hy _ hεpos
  have h1 := cost_close hp hzy
  have h2 : (w - cost p y) / (∑ g, p g + 1) * (∑ g, p g + 1) = w - cost p y :=
    div_mul_cancel₀ _ (by linarith)
  have h3 : (w - cost p y) / (∑ g, p g + 1) * ∑ g, p g < (w - cost p y) / (∑ g, p g + 1) * (∑ g, p g + 1) :=
    mul_lt_mul_of_pos_left (by linarith) hεpos
  have := hx z hz (by linarith)
  linarith

namespace Economy

variable {E : Economy A G} {p : G → ℝ} {x : A → G → ℝ}

/-- In equilibrium, with local nonsatiation, a bundle an agent likes at least as much as its equilibrium bundle
costs at least as much as its endowment. -/
theorem Equilibrium.le_cost (hE : E.Equilibrium p x) {i : A} (hu : LNS (E.u i)) {y : G → ℝ} (hy : 0 ≤ y)
    (h : E.u i (x i) ≤ E.u i y) : cost p (E.endow i) ≤ cost p y :=
  le_cost_of_lns hE.1 hu (fun z hz hc => (hE.2.2 i).2 z ⟨hz, hc⟩) hy h

/-- In equilibrium, a bundle an agent strictly prefers to its equilibrium bundle costs more than its endowment. -/
theorem Equilibrium.lt_cost (hE : E.Equilibrium p x) {i : A} {y : G → ℝ} (hy : 0 ≤ y)
    (h : E.u i (x i) < E.u i y) : cost p (E.endow i) < cost p y := by
  by_contra! hc
  exact absurd ((hE.2.2 i).2 y ⟨hy, hc⟩) (not_le.2 h)

/-- In equilibrium, with local nonsatiation: bundles that make every member of a group at least as well off, and one
better, are worth more at equilibrium prices than the group's endowments. -/
theorem Equilibrium.sum_lt (hE : E.Equilibrium p x) (hu : ∀ i, LNS (E.u i)) {S : Finset A} {y : A → G → ℝ}
    (hy : ∀ i ∈ S, 0 ≤ y i) (hle : ∀ i ∈ S, E.u i (x i) ≤ E.u i (y i))
    (hlt : ∃ i ∈ S, E.u i (x i) < E.u i (y i)) :
    ∑ i ∈ S, cost p (E.endow i) < ∑ i ∈ S, cost p (y i) := by
  obtain ⟨j, hj, hj'⟩ := hlt
  exact Finset.sum_lt_sum (fun i hi => hE.le_cost (hu i) (hy i hi) (hle i hi)) ⟨j, hj, hE.lt_cost (hy j hj) hj'⟩

/-- **Competitive equilibria are in the core.** With locally nonsatiated utilities, no group of agents, trading only
among themselves from their own endowments, can make each member at least as well off as the market does and one
member better off. -/
theorem Equilibrium.inCore (hE : E.Equilibrium p x) (hu : ∀ i, LNS (E.u i)) : E.InCore x := by
  refine ⟨hE.2.1, fun S ⟨y, hy, hres, hle, hlt⟩ => ?_⟩
  have h1 := hE.sum_lt hu hy hle hlt
  have h2 := sum_cost_le hE.1 hres
  linarith

/-- **The first welfare theorem.** In a finite exchange economy with locally nonsatiated utilities, every competitive
equilibrium allocation is Pareto efficient: no feasible allocation makes every agent at least as well off and some
agent better off. -/
theorem Equilibrium.paretoEfficient (hE : E.Equilibrium p x) (hu : ∀ i, LNS (E.u i)) : E.ParetoEfficient x :=
  ⟨hE.2.1, fun y hy ⟨hle, i, hi⟩ => (hE.inCore hu).2 univ
    ⟨y, fun i _ => hy.1 i, hy.2, fun i _ => hle i, i, mem_univ _, hi⟩⟩

/-- **The first welfare theorem, for strictly increasing utilities.** -/
theorem Equilibrium.paretoEfficient_of_strictlyIncreasing (hE : E.Equilibrium p x)
    (hu : ∀ i, StrictlyIncreasing (E.u i)) : E.ParetoEfficient x :=
  hE.paretoEfficient fun i => (hu i).lns

/-- **Voluntary exchange (1): nobody is forced.** In equilibrium every agent with a nonnegative endowment is at least
as well off as with its endowment: it could always have kept it. -/
theorem Equilibrium.voluntary (hE : E.Equilibrium p x) {i : A} (h : 0 ≤ E.endow i) :
    E.u i (E.endow i) ≤ E.u i (x i) :=
  (hE.2.2 i).2 _ ⟨h, le_rfl⟩

/-- **Voluntary exchange (2): no trade left undone.** In equilibrium, with locally nonsatiated utilities, no group of
agents can re-trade their equilibrium bundles among themselves so that each is at least as well off and one is
better off: the market leaves no mutually beneficial trade untaken. -/
theorem Equilibrium.no_retrade (hE : E.Equilibrium p x) (hu : ∀ i, LNS (E.u i)) (S : Finset A) :
    ¬ ∃ y : A → G → ℝ, (∀ i ∈ S, 0 ≤ y i) ∧ (∀ g, ∑ i ∈ S, y i g ≤ ∑ i ∈ S, x i g) ∧
      (∀ i ∈ S, E.u i (x i) ≤ E.u i (y i)) ∧ ∃ i ∈ S, E.u i (x i) < E.u i (y i) := by
  rintro ⟨y, hy, hres, hle, hlt⟩
  have h1 := hE.sum_lt hu hy hle hlt
  have h2 := sum_cost_le hE.1 hres
  have h3 : ∑ i ∈ S, cost p (x i) ≤ ∑ i ∈ S, cost p (E.endow i) :=
    Finset.sum_le_sum fun i _ => (hE.2.2 i).1.2
  linarith

end Economy

end Economy

/-! ## 2. The second welfare theorem -/

section SecondWelfare

variable {A G : Type} [Fintype A] [Fintype G]

/-- **Convex preferences**: for every level `r`, the nonnegative bundles with utility above `r` form a convex set. -/
def ConvexPrefs (u : (G → ℝ) → ℝ) : Prop :=
  ∀ r : ℝ, Convex ℝ {y : G → ℝ | 0 ≤ y ∧ r < u y}

omit [Fintype G] in
/-- A utility quasiconcave on the nonnegative bundles gives convex preferences. -/
theorem convexPrefs_of_quasiconcaveOn {u : (G → ℝ) → ℝ} (h : QuasiconcaveOn ℝ {y : G → ℝ | 0 ≤ y} u) :
    ConvexPrefs u :=
  fun r => h.convex_gt r

omit [Fintype G] in
/-- A utility concave on the nonnegative bundles gives convex preferences. -/
theorem convexPrefs_of_concaveOn {u : (G → ℝ) → ℝ} (h : ConcaveOn ℝ {y : G → ℝ | 0 ≤ y} u) : ConvexPrefs u :=
  convexPrefs_of_quasiconcaveOn h.quasiconcaveOn

/-- If `a ≤ b + δ K` for every `δ > 0` (with `K ≥ 0`), then `a ≤ b`. -/
theorem le_of_forall_pos_le_add_mul {a b K : ℝ} (hK : 0 ≤ K) (h : ∀ δ > 0, a ≤ b + δ * K) : a ≤ b := by
  by_contra! hab
  have hpos : 0 < (a - b) / (K + 1) := div_pos (by linarith) (by linarith)
  have h1 := h _ hpos
  have h2 : (a - b) / (K + 1) * (K + 1) = a - b := div_mul_cancel₀ _ (by linarith)
  have h3 : (a - b) / (K + 1) * K < (a - b) / (K + 1) * (K + 1) := mul_lt_mul_of_pos_left (by linarith) hpos
  linarith

namespace Economy

variable {E : Economy A G} {x : A → G → ℝ}

/-- **The second welfare theorem (price support).** In a finite exchange economy with at least one agent, locally
nonsatiated utilities and convex preferences, every Pareto-efficient allocation `x` is supported by prices: there
are nonnegative prices `p`, not all zero, at which the allocation is worth exactly the total endowment, and every
bundle an agent likes at least as much as its bundle under `x` costs at least as much. That is, `x` is a
quasi-equilibrium once each agent's wealth is set to the value of its bundle (a redistribution). No continuity is
assumed. -/
theorem ParetoEfficient.supported [Nonempty A] (hx : E.ParetoEfficient x) (hu : ∀ i, LNS (E.u i))
    (hc : ∀ i, ConvexPrefs (E.u i)) :
    ∃ p : G → ℝ, 0 ≤ p ∧ p ≠ 0 ∧ cost p (∑ i, x i) = cost p (∑ i, E.endow i) ∧
      ∀ i y, 0 ≤ y → E.u i (x i) ≤ E.u i y → cost p (x i) ≤ cost p y := by
  classical
  obtain ⟨Ω, hΩ⟩ : ∃ Ω : G → ℝ, Ω = ∑ i, E.endow i := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : G → ℝ, X = ∑ i, x i := ⟨_, rfl⟩
  have hXΩ : ∀ g, X g ≤ Ω g := fun g => by simpa only [hX, hΩ, Finset.sum_apply] using hx.1.2 g
  -- The bundles below the total endowment (open), and the totals that would make every agent better off.
  let S : Set (G → ℝ) := Set.univ.pi fun g => Set.Iio (Ω g)
  let V : Set (G → ℝ) := {z | ∃ y : A → G → ℝ, (∀ i, 0 ≤ y i ∧ E.u i (x i) < E.u i (y i)) ∧ z = ∑ i, y i}
  have hSo : IsOpen S := isOpen_set_pi Set.finite_univ fun g _ => isOpen_Iio
  have hSc : Convex ℝ S := convex_pi fun g _ => convex_Iio _
  have hVc : Convex ℝ V := by
    rintro _ ⟨y₁, h₁, rfl⟩ _ ⟨y₂, h₂, rfl⟩ a b ha hb hab
    refine ⟨fun i => a • y₁ i + b • y₂ i, fun i => ?_, ?_⟩
    · exact hc i (E.u i (x i)) ⟨(h₁ i).1, (h₁ i).2⟩ ⟨(h₂ i).1, (h₂ i).2⟩ ha hb hab
    · simp only [Finset.smul_sum, Finset.sum_add_distrib]
  have hdisj : Disjoint S V := by
    rw [Set.disjoint_left]
    rintro z hzS ⟨y, hy, rfl⟩
    refine hx.2 y ⟨fun i => (hy i).1, fun g => ?_⟩
      ⟨fun i => (hy i).2.le, Classical.arbitrary A, (hy _).2⟩
    have h1 : (∑ i, y i) g < Ω g := (Set.mem_univ_pi.1 hzS) g
    rw [Finset.sum_apply, hΩ, Finset.sum_apply] at h1
    exact h1.le
  obtain ⟨f, c, hfS, hfV⟩ := geometric_hahn_banach_open hSc hSo hVc hdisj
  -- The separating functional is a price vector.
  obtain ⟨p, hp⟩ : ∃ p : G → ℝ, ∀ g, p g = f (fun j => if g = j then 1 else 0) := ⟨_, fun _ => rfl⟩
  have hf : ∀ z, f z = cost p z := fun z => by
    have h := LinearMap.pi_apply_eq_sum_univ (f : (G → ℝ) →ₗ[ℝ] ℝ) z
    simp only [ContinuousLinearMap.coe_coe, smul_eq_mul] at h
    rw [h, cost]
    exact Finset.sum_congr rfl fun g _ => by rw [hp g, mul_comm]
  have hS : ∀ z : G → ℝ, (∀ g, z g < Ω g) → cost p z < c := fun z hz => by
    rw [← hf]; exact hfS z (Set.mem_univ_pi.2 hz)
  have hV : ∀ y : A → G → ℝ, (∀ i, 0 ≤ y i ∧ E.u i (x i) < E.u i (y i)) → c ≤ ∑ i, cost p (y i) :=
    fun y hy => by rw [← cost_sum, ← hf]; exact hfV _ ⟨y, hy, rfl⟩
  -- Prices are nonnegative: the bundles below the endowment are unbounded below in every good.
  have hP : 0 ≤ p := by
    intro g
    by_contra! hneg
    replace hneg : p g < 0 := hneg
    let e : G → ℝ := fun j => if g = j then 1 else 0
    let z₀ : G → ℝ := fun h => Ω h - 1
    have hfe : f e = p g := (hp g).symm
    have he : ∀ j, 0 ≤ e j := fun j => by simp only [e]; split_ifs <;> norm_num
    obtain ⟨t, ht, htp⟩ : ∃ t : ℝ, 0 ≤ t ∧ t * p g = -(|c - f z₀| + 1) := by
      refine ⟨(|c - f z₀| + 1) / (-p g), div_nonneg (by positivity) (by linarith), ?_⟩
      rw [div_mul_eq_mul_div, div_eq_iff (by linarith : -p g ≠ 0)]
      ring
    have hz : z₀ - t • e ∈ S := Set.mem_univ_pi.2 fun h => by
      show Ω h - 1 - t * e h < Ω h
      have := mul_nonneg ht (he h)
      linarith
    have h1 := hfS _ hz
    rw [map_sub, map_smul, smul_eq_mul, hfe] at h1
    have := le_abs_self (c - f z₀)
    linarith
  -- Local nonsatiation gives every agent a strictly better bundle.
  have hV0 : ∃ y : A → G → ℝ, ∀ i, 0 ≤ y i ∧ E.u i (x i) < E.u i (y i) := by
    choose y hy using fun i => hu i (x i) (hx.1.1 i) 1 one_pos
    exact ⟨y, fun i => ⟨(hy i).1, (hy i).2.2⟩⟩
  have hpne : p ≠ 0 := by
    intro h0
    have hc0 : ∀ z, cost p z = 0 := fun z => by simp [cost, h0]
    obtain ⟨y, hy⟩ := hV0
    have h1 := hV y hy
    have h2 := hS (fun g => Ω g - 1) (fun g => by linarith)
    simp only [hc0, Finset.sum_const_zero] at h1 h2
    linarith
  -- Allocations at least as good for everyone are worth at least `c` (local nonsatiation, in the limit).
  have hL : ∀ t : A → G → ℝ, (∀ i, 0 ≤ t i ∧ E.u i (x i) ≤ E.u i (t i)) → c ≤ ∑ i, cost p (t i) := by
    intro t ht
    have hK : 0 ≤ (Fintype.card A : ℝ) * ∑ g, p g :=
      mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun g _ => hP g)
    refine le_of_forall_pos_le_add_mul hK fun δ hδ => ?_
    choose v hv using fun i => hu i (t i) (ht i).1 δ hδ
    have h1 := hV v fun i => ⟨(hv i).1, (ht i).2.trans_lt (hv i).2.2⟩
    have h2 : ∑ i, cost p (v i) ≤ ∑ i, (cost p (t i) + δ * ∑ g, p g) :=
      Finset.sum_le_sum fun i _ => cost_close hP (hv i).2.1
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
    have h3 : (Fintype.card A : ℝ) * (δ * ∑ g, p g) = δ * ((Fintype.card A : ℝ) * ∑ g, p g) := by ring
    linarith
  have hPs : 0 ≤ ∑ g, p g := Finset.sum_nonneg fun g _ => hP g
  have hcX : cost p X ≤ c := by
    refine le_of_forall_pos_le_add_mul hPs fun δ hδ => ?_
    have := hS (fun g => X g - δ) (fun g => by linarith [hXΩ g])
    rw [cost_sub_const] at this
    linarith
  have hcΩ : cost p Ω ≤ c := by
    refine le_of_forall_pos_le_add_mul hPs fun δ hδ => ?_
    have := hS (fun g => Ω g - δ) (fun g => by linarith)
    rw [cost_sub_const] at this
    linarith
  have hXc : c ≤ cost p X := by
    have := hL x fun i => ⟨hx.1.1 i, le_rfl⟩
    rwa [← cost_sum, ← hX] at this
  have hXΩc : cost p X ≤ cost p Ω := cost_mono hP hXΩ
  refine ⟨p, hP, hpne, by rw [← hX, ← hΩ]; linarith, fun i y hy hle => ?_⟩
  -- Replace agent `i`'s bundle by `y`.
  have ht : ∀ j, 0 ≤ Function.update x i y j ∧ E.u j (x j) ≤ E.u j (Function.update x i y j) := by
    intro j
    by_cases hj : j = i
    · subst hj; simp only [Function.update_self]; exact ⟨hy, hle⟩
    · simp only [Function.update_of_ne hj]; exact ⟨hx.1.1 j, le_rfl⟩
  have h1 := hL _ ht
  have h2 : ∑ j, cost p (Function.update x i y j) = ∑ j, cost p (x j) - cost p (x i) + cost p y := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
      ← Finset.sum_erase_add (f := fun j => cost p (x j)) _ (Finset.mem_univ i)]
    have : ∑ j ∈ univ.erase i, cost p (Function.update x i y j) = ∑ j ∈ univ.erase i, cost p (x j) :=
      Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [this, Function.update_self]
    ring
  have h3 : ∑ j, cost p (x j) = cost p X := by rw [hX, cost_sum]
  linarith

/-- **The second welfare theorem (equilibrium form).** In a finite exchange economy with at least one agent, locally
nonsatiated utilities, convex preferences, and utilities continuous on the nonnegative bundles, every Pareto-efficient
allocation `x` in which every agent has a positive amount of every good is a competitive equilibrium after a
redistribution of the endowments: there are endowments `ω` with the same total of every good, and prices, at which
`x` is a competitive equilibrium. The redistribution gives each agent its bundle under `x` (and the unused goods, all
of price zero, to one agent). The positivity of `x` is what makes every agent's wealth positive at the supporting
prices (the cheaper-point condition); it is assumed, not derived. -/
theorem ParetoEfficient.equilibrium_after_redistribution [Nonempty A] (hx : E.ParetoEfficient x)
    (hu : ∀ i, LNS (E.u i)) (hc : ∀ i, ConvexPrefs (E.u i)) (hcont : ∀ i, ContinuousOn (E.u i) {y | 0 ≤ y})
    (hint : ∀ i g, 0 < x i g) :
    ∃ ω : A → G → ℝ, (∀ g, ∑ i, ω i g = ∑ i, E.endow i g) ∧ ∃ p, (E.withEndow ω).Equilibrium p x := by
  classical
  obtain ⟨p, hp, hpne, hval, hsup⟩ := hx.supported hu hc
  obtain ⟨i₀⟩ := ‹Nonempty A›
  let d : G → ℝ := fun g => ∑ i, E.endow i g - ∑ i, x i g
  let ω : A → G → ℝ := fun i g => x i g + if i = i₀ then d g else 0
  have hd : ∑ g, p g * d g = 0 := by
    have h := hval
    simp only [cost, Finset.sum_apply] at h
    simp only [d, mul_sub, Finset.sum_sub_distrib]
    linarith
  have hω : ∀ i, cost p (ω i) = cost p (x i) := fun i => by
    simp only [cost, ω, mul_add, Finset.sum_add_distrib]
    by_cases hi : i = i₀
    · simp only [ite_eq_left hi, hd, add_zero]
    · simp only [ite_eq_right hi, mul_zero, Finset.sum_const_zero, add_zero]
  have hωsum : ∀ g, ∑ i, ω i g = ∑ i, E.endow i g := fun g => by
    simp only [ω, d, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  -- Some good has a positive price, so every agent's bundle has positive value.
  obtain ⟨g₀, hg₀⟩ : ∃ g, p g ≠ 0 := by
    by_contra! h
    exact hpne (funext h)
  have hpos : ∀ i, 0 < cost p (x i) := fun i => by
    have h1 : 0 < p g₀ * x i g₀ := mul_pos (lt_of_le_of_ne (hp g₀) (Ne.symm hg₀)) (hint i g₀)
    have h2 : p g₀ * x i g₀ ≤ cost p (x i) :=
      Finset.single_le_sum (f := fun g => p g * x i g) (fun g _ => mul_nonneg (hp g) (hx.1.1 i g))
        (Finset.mem_univ g₀)
    linarith
  refine ⟨ω, hωsum, p, hp, ⟨hx.1.1, fun g => ?_⟩, fun i => ⟨⟨hx.1.1 i, (hω i).ge⟩, fun y hy => ?_⟩⟩
  · show ∑ i, x i g ≤ ∑ i, ω i g
    rw [hωsum]
    exact hx.1.2 g
  · show E.u i y ≤ E.u i (x i)
    by_contra! hlt
    have hcy : cost p y ≤ cost p (x i) := (hω i) ▸ hy.2
    -- Scale `y` down a little: still better than `x i` (continuity), and strictly cheaper.
    have hcw : ContinuousWithinAt (E.u i) {z : G → ℝ | 0 ≤ z} ((1 : ℝ) • y) := by
      rw [one_smul]
      exact hcont i y hy.1
    have hpath : ContinuousWithinAt (fun t : ℝ => E.u i (t • y)) (Set.Ici 0) 1 :=
      ContinuousWithinAt.comp (g := E.u i) (f := fun t : ℝ => t • y) hcw
        (continuous_id.smul continuous_const).continuousWithinAt
        (by intro t ht; exact fun g => mul_nonneg ht (hy.1 g))
    have hca : ContinuousAt (fun t : ℝ => E.u i (t • y)) 1 := hpath.continuousAt (Ici_mem_nhds zero_lt_one)
    have hev : ∀ᶠ t in nhds (1 : ℝ), E.u i (x i) < E.u i (t • y) :=
      continuousAt_const.eventually_lt hca (show E.u i (x i) < E.u i ((1 : ℝ) • y) by rwa [one_smul])
    obtain ⟨t, ht, htI⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT zero_lt_one)).exists
    have h5 := hsup i (t • y) (fun g => mul_nonneg htI.1.le (hy.1 g)) ht.le
    rw [cost_smul] at h5
    have h6 : t * cost p y ≤ t * cost p (x i) := mul_le_mul_of_nonneg_left hcy htI.1.le
    have h7 : t * cost p (x i) < 1 * cost p (x i) := mul_lt_mul_of_pos_right htI.2 (hpos i)
    linarith

end Economy

end SecondWelfare

/-! ## 3. The veil and the market

A contract over a world with finitely many beings, and an economy in every state whose agents are the beings. A law
brings about an allocation of the goods in every state (`alloc`). -/

section Veil

variable {W : World} [Fintype W.Being] {G : Type} [Fintype G] (C : Contract W)
  (E : C.State → Economy W.Being G) (alloc : C.Law → C.State → W.Being → G → ℝ)

/-- **Premise M1 (no externalities).** Under every law, in every state, a being's welfare is its own utility of its
own bundle: nobody's welfare depends on what others consume. (Utility here is what the being maximizes when it
chooses, so it is also its self-interest, premise I.) -/
def OwnBundle : Prop :=
  ∀ l s b, C.welfare l s b = (E s).u b (alloc l s b)

/-- **Premise M2 (scarcity).** Every feasible law brings about a feasible allocation, in every state: no law creates
goods that are not there. -/
def Scarce : Prop :=
  ∀ l ∈ C.feasible, ∀ s, (E s).Feasible (alloc l s)

/-- **Premise M3 (nonsatiation).** Every being's utility is locally nonsatiated, in every state. -/
def Nonsatiated : Prop :=
  ∀ s b, LNS ((E s).u b)

/-- **Premise M4 (richness).** Laws can bring about any feasible allocation: for every choice of a feasible allocation
in each state, some feasible law brings it about. -/
def Rich : Prop :=
  ∀ Y : C.State → W.Being → G → ℝ, (∀ s, (E s).Feasible (Y s)) → ∃ l ∈ C.feasible, ∀ s, alloc l s = Y s

/-- The law `l` is a **free market**: in every state its allocation is a competitive equilibrium of that state's
economy, from the beings' own endowments. -/
def MarketLaw (l : C.Law) : Prop :=
  ∀ s, ∃ p, (E s).Equilibrium p (alloc l s)

/-- The law `l` is a **free market after a redistribution**: in every state there are endowments with the same total
of every good from which its allocation is a competitive equilibrium. -/
def MarketAfterRedistribution (l : C.Law) : Prop :=
  ∀ s, ∃ ω : W.Being → G → ℝ, (∀ g, ∑ b, ω b g = ∑ b, (E s).endow b g) ∧
    ∃ p, ((E s).withEndow ω).Equilibrium p (alloc l s)

variable {C E alloc}

/-- **The veil never rejects a free market on grounds of efficiency (the first welfare theorem in Lex).** Under
premises M1 (no externalities), M2 (scarcity) and M3 (nonsatiation), a law that is a free market is efficient
(principle P6): no feasible law is better for some being in some state and worse for none. This uses no chooser at
all, so it holds whichever chooser is behind the veil. -/
theorem market_efficient (h1 : OwnBundle C E alloc) (h2 : Scarce C E alloc) (h3 : Nonsatiated C E) {l : C.Law}
    (hl : MarketLaw C E alloc l) : C.Efficient l := by
  rintro ⟨l', hl', hle, s, b, hlt⟩
  obtain ⟨p, hp⟩ := hl s
  refine (hp.paretoEfficient (h3 s)).2 (alloc l' s) (h2 l' hl' s) ⟨fun b' => ?_, b, ?_⟩
  · have := hle s b'
    rwa [h1, h1] at this
  · rwa [h1, h1] at hlt

/-- **The veil can reject a free market only on grounds of distribution.** Under premises M1–M3, every feasible law
that the veil ranks above a free market (`Superior`: every chooser weakly prefers it, some chooser strictly) makes
some being worse off in some state. -/
theorem superior_to_market (h1 : OwnBundle C E alloc) (h2 : Scarce C E alloc) (h3 : Nonsatiated C E) {l l' : C.Law}
    (hl : MarketLaw C E alloc l) (hl' : l' ∈ C.feasible) (hs : C.Superior l' l) :
    ∃ s b, C.welfare l' s b < C.welfare l s b := by
  by_contra! hge
  by_cases hstrict : ∃ s b, C.welfare l s b < C.welfare l' s b
  · exact market_efficient h1 h2 h3 hl ⟨l', hl', hge, hstrict⟩
  · simp only [not_exists, not_lt] at hstrict
    exact Contract.not_superior_of_le hstrict hs

omit [Fintype G] in
/-- **A justified law wastes nothing (allocative efficiency derived from the veil).** Under premises M1, M2 and M4
(laws can bring about any feasible allocation), in every state the allocation of a justified law is Pareto efficient:
no feasible allocation makes every being at least as well off and one better off. -/
theorem Justified.allocation_efficient {l : C.Law} (h : C.Justified l) (h1 : OwnBundle C E alloc)
    (h2 : Scarce C E alloc) (h4 : Rich C E alloc) (s : C.State) : (E s).ParetoEfficient (alloc l s) := by
  classical
  refine ⟨h2 l h.1 s, fun y hy ⟨hle, b, hlt⟩ => ?_⟩
  obtain ⟨l', hl', hl'Y⟩ := h4 (fun s' => if s' = s then y else alloc l s') fun s' => by
    by_cases hs : s' = s
    · simp only [ite_eq_left hs]; exact hs ▸ hy
    · simp only [ite_eq_right hs]; exact h2 l h.1 s'
  have hY : ∀ s', alloc l' s' = if s' = s then y else alloc l s' := hl'Y
  refine h.efficient ⟨l', hl', fun s' b' => ?_, s, b, ?_⟩
  · rw [h1, h1, hY]
    by_cases hs : s' = s
    · subst hs; simp only [ite_true]; exact hle b'
    · simp only [ite_eq_right hs]; exact le_rfl
  · rw [h1, h1, hY]
    simp only [ite_true]
    exact hlt

omit [Fintype G] in
/-- **A justified law curtails no trade both sides want (voluntary exchange).** Under premises M1, M2 and M4, in
every state, no group of beings can re-trade among themselves the bundles a justified law gives them so that each is
at least as well off and one is better off, everyone else keeping their bundles. Equivalently: a law that leaves such
a trade untaken, for instance by forbidding it, is not justified. -/
theorem Justified.no_retrade {l : C.Law} (h : C.Justified l) (h1 : OwnBundle C E alloc) (h2 : Scarce C E alloc)
    (h4 : Rich C E alloc) (s : C.State) (S : Finset W.Being) :
    ¬ ∃ y : W.Being → G → ℝ, (∀ b ∈ S, 0 ≤ y b) ∧ (∀ g, ∑ b ∈ S, y b g ≤ ∑ b ∈ S, alloc l s b g) ∧
      (∀ b ∈ S, C.welfare l s b ≤ (E s).u b (y b)) ∧ ∃ b ∈ S, C.welfare l s b < (E s).u b (y b) := by
  classical
  rintro ⟨y, hy0, hres, hle, b, hb, hlt⟩
  have hx := Justified.allocation_efficient h h1 h2 h4 s
  let z : W.Being → G → ℝ := fun c => if c ∈ S then y c else alloc l s c
  refine hx.2 z ⟨fun c => ?_, fun g => ?_⟩ ⟨fun c => ?_, b, ?_⟩
  · by_cases hc : c ∈ S
    · simp only [z, ite_eq_left hc]; exact hy0 c hc
    · simp only [z, ite_eq_right hc]; exact hx.1.1 c
  · have hz : ∀ c, z c g = alloc l s c g + if c ∈ S then y c g - alloc l s c g else 0 := fun c => by
      by_cases hc : c ∈ S
      · simp only [z, ite_eq_left hc]; ring
      · simp only [z, ite_eq_right hc, add_zero]
    have hsum : ∑ c, z c g = ∑ c, alloc l s c g + ∑ c ∈ S, (y c g - alloc l s c g) := by
      simp only [hz, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter]
    have hS : ∑ c ∈ S, (y c g - alloc l s c g) ≤ 0 := by
      rw [Finset.sum_sub_distrib]
      linarith [hres g]
    linarith [hx.1.2 g]
  · by_cases hc : c ∈ S
    · simp only [z, ite_eq_left hc]; rw [← h1]; exact hle c hc
    · simp only [z, ite_eq_right hc]; exact le_rfl
  · simp only [z, ite_eq_left hb]; rw [← h1]; exact hlt

omit [Fintype G] in
/-- **Forbidding a trade both sides want is not justified.** Under premises M1, M2 and M4, if under the law `l`, in
some state, a group of beings could re-trade their bundles so that each is at least as well off and one is better
off, everyone else keeping theirs, then `l` is not justified: the veil rejects every law that leaves such a trade
untaken. -/
theorem not_justified_of_retrade {l : C.Law} (h1 : OwnBundle C E alloc) (h2 : Scarce C E alloc)
    (h4 : Rich C E alloc) {s : C.State} {S : Finset W.Being}
    (htrade : ∃ y : W.Being → G → ℝ, (∀ b ∈ S, 0 ≤ y b) ∧ (∀ g, ∑ b ∈ S, y b g ≤ ∑ b ∈ S, alloc l s b g) ∧
      (∀ b ∈ S, C.welfare l s b ≤ (E s).u b (y b)) ∧ ∃ b ∈ S, C.welfare l s b < (E s).u b (y b)) :
    ¬ C.Justified l :=
  fun h => Justified.no_retrade h h1 h2 h4 s S htrade

/-- **The veil chooses a market, after a redistribution (price-support form).** Under premises M1–M4 and convex
preferences, in every state the allocation of a justified law is supported by prices: nonnegative prices, not all
zero, at which the allocation is worth the total endowment and every bundle a being likes at least as much as its own
costs at least as much. Each being, given the value of its bundle as its wealth, could not buy anything it likes
more for less. -/
theorem Justified.supported [Nonempty W.Being] {l : C.Law} (h : C.Justified l) (h1 : OwnBundle C E alloc)
    (h2 : Scarce C E alloc) (h3 : Nonsatiated C E) (h4 : Rich C E alloc) (hc : ∀ s b, ConvexPrefs ((E s).u b))
    (s : C.State) :
    ∃ p : G → ℝ, 0 ≤ p ∧ p ≠ 0 ∧ cost p (∑ b, alloc l s b) = cost p (∑ b, (E s).endow b) ∧
      ∀ b y, 0 ≤ y → (E s).u b (alloc l s b) ≤ (E s).u b y → cost p (alloc l s b) ≤ cost p y :=
  (Justified.allocation_efficient h h1 h2 h4 s).supported (h3 s) (hc s)

/-- **The veil chooses a free market after a redistribution.** Under premises M1–M4, convex preferences and
utilities continuous on the nonnegative bundles, a justified law whose allocation gives every being a positive amount
of every good is, in every state, a free market after a redistribution of the endowments: its allocation is a
competitive equilibrium from redistributed endowments with the same totals. -/
theorem Justified.marketAfterRedistribution [Nonempty W.Being] {l : C.Law} (h : C.Justified l)
    (h1 : OwnBundle C E alloc) (h2 : Scarce C E alloc) (h3 : Nonsatiated C E) (h4 : Rich C E alloc)
    (hc : ∀ s b, ConvexPrefs ((E s).u b)) (hcont : ∀ s b, ContinuousOn ((E s).u b) {y | 0 ≤ y})
    (hint : ∀ s b g, 0 < alloc l s b g) : MarketAfterRedistribution C E alloc l :=
  fun s => (Justified.allocation_efficient h h1 h2 h4 s).equilibrium_after_redistribution (h3 s) (hc s) (hcont s) (hint s)

end Veil

/-! ## 4. Models

Every model below is a `Contract` over `twoWorld`, so every axiom of `Lex.Axioms` holds in it. Laws are
state-contingent allocations (`Profile`): `l s b g` is the amount of good `g` that being `b` gets in state `s`. -/

section Models

/-- Two individuals of the present generation on Earth, both actors: the smallest world in which premise G (in every
state some actor is bad and some good) can hold. -/
abbrev twoWorld : World where
  Being := Fin 2
  Entity := Unit
  kind _ := .human
  substrate _ := .body
  place _ := .earth
  gen _ := 0
  sentient _ := True
  party _ := True
  actor _ := True
  members _ := Set.univ
  Right := Unit
  capable _ _ := True
  Liberty := Unit
  Lineage := Fin 2
  lineage b := b
  lives := fun _ => by simp [Kind.Lives]
  entity_backed := fun _ => ⟨0, trivial⟩
  animal_sentient := fun _ _ => trivial
  animal_not_party := fun _ h => absurd h (by decide)
  earth_now := fun _ _ => rfl
  finite_upto := fun _ => Set.toFinite _
  lineage_kind := fun _ _ _ => rfl
  finite_lineage := fun _ => Set.toFinite _
  lineage_single := fun _ _ h _ => h

/-- State-contingent allocations of two goods to the two beings. -/
abbrev Profile := Fin 2 → Fin 2 → Fin 2 → ℝ

/-- A law's allocation is the law itself. -/
abbrev idAlloc : Profile → Fin 2 → Fin 2 → Fin 2 → ℝ := fun l s => l s

/-- A contract over `twoWorld` whose laws are profiles, with feasible laws `feas` and welfare `w`. In each of the two
states one of the two beings is the bad actor. Welfare is split into a share (its positive part) and suffering (its
negative part); the environment holds exactly what the shares use and regrows to double. Every other provision is
trivial. -/
noncomputable abbrev econContract (feas : Set Profile) (w : Profile → Fin 2 → Fin 2 → ℝ) : Contract twoWorld where
  Law := Profile
  feasible := feas
  State := Fin 2
  states := univ
  mem_states := mem_univ
  prob _ := 1
  prob_pos _ := one_pos
  bad s b := b = s
  bad_actor := fun _ _ _ => trivial
  some_bad := fun s => ⟨s, rfl⟩
  some_good := fun s => by
    fin_cases s
    exacts [⟨1, trivial, by decide⟩, ⟨0, trivial, by decide⟩]
  bad_possible := fun b _ => by
    fin_cases b
    exacts [⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩, ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩]
  bad_chance_eq := fun b b' _ _ => by
    rw [Finset.sum_filter, Finset.sum_filter]
    fin_cases b <;> fin_cases b' <;> simp [Fin.sum_univ_two]
  chance _ := 1
  chance_pos _ := one_pos
  standing _ := 1
  standing_split := fun L => by
    rw [show (twoWorld.finite_lineage L).toFinset = {L} by ext; simp]
    simp
  copies_equal := fun _ _ _ => rfl
  persons_equal := fun _ _ _ _ => rfl
  animal_lower := fun _ _ h _ => absurd h (by simp)
  welfare l s b := w l s b
  suffering l s b := max (-w l s b) 0
  share l s b := max (w l s b) 0
  good _ x _ := x
  env l s _ _ := ∑ b, max (w l s b) 0
  use l s _ _ := ∑ b, max (w l s b) 0
  regen _ x := 2 * x
  suffering_nonneg := fun _ _ _ => le_max_right _ _
  suffering_sentient := fun _ _ _ h => absurd trivial h
  consents _ _ _ := False
  consents_party := fun _ _ _ h => h.elim
  welfare_eq := fun l s b => (max_zero_sub_eq_self (w l s b)).symm
  good_mono_share := fun _ _ => monotone_id
  good_mono_env := fun _ _ => monotone_const
  use_nonneg := fun _ _ _ _ => Finset.sum_nonneg fun _ _ => le_max_right _ _
  env_nonneg := fun _ _ _ _ => Finset.sum_nonneg fun _ _ => le_max_right _ _
  env_step := fun _ _ _ _ => by ring
  regen_mono := fun _ a b h => by show 2 * a ≤ 2 * b; linarith
  share_nonneg := fun _ _ _ => le_max_right _ _
  budget := fun _ _ _ _ g _ =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ g) fun _ _ _ => le_max_right _ _
  Action := Unit
  act _ _ _ := ()
  payoffIf l s b _ := w l s b
  malice _ _ _ := 0
  malice_nonneg := fun _ _ _ => le_rfl
  malice_good := fun _ _ _ _ => rfl
  payoff_act := fun _ _ _ => (add_zero _).symm
  selfish _ _ := True
  self_interest := fun _ _ _ _ _ _ => le_rfl
  mostly_selfish := fun _ _ => by norm_num
  holds _ _ _ := True
  free _ _ _ := True
  Measure := Unit
  inForce _ _ := False
  without l _ := l
  without_feasible := fun _ _ _ h => h.elim
  Office := Fin 2
  Act := Unit
  coercive _ := False
  checks _ o' o := o' ≠ o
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
  able_scope := fun _ _ _ => Set.subset_univ _

variable {feas : Set Profile} {w : Profile → Fin 2 → Fin 2 → ℝ}

/-- In the model contracts, welfare is the given welfare function. -/
theorem econ_welfare (l : Profile) (s b : Fin 2) : (econContract feas w).welfare l s b = w l s b := rfl

/-- Both beings of `twoWorld` are behind the veil over every horizon. -/
theorem two_upto (T : ℕ) : twoWorld.upto T = univ := by
  ext b
  simp only [mem_univ, iff_true]
  exact (World.mem_upto twoWorld).2 (Nat.zero_le T)

/-- What a law is worth to a chooser in the model contracts: the sum over states and beings of the chooser's value
of each welfare (every state and every being has weight one). -/
theorem econ_value (T : ℕ) (φ : ℝ → ℝ) (l : Profile) :
    (econContract feas w).value T φ l = ∑ s : Fin 2, ∑ b : Fin 2, φ (w l s b) := by
  simp [Contract.value, two_upto]

/-- **A test for justification in the models.** If a feasible law gives every being welfare `a` in every state, and
no feasible law gives the two beings more than `2a` together in any state, the law is justified. (The chooser
`min · a`, a maximin chooser capped at `a`, already rules out every rival.) -/
theorem econ_justified {l : Profile} (a : ℝ) (hl : l ∈ feas) (hw : ∀ s b, w l s b = a)
    (hcap : ∀ l' ∈ feas, ∀ s, w l' s 0 + w l' s 1 ≤ 2 * a) : (econContract feas w).Justified l := by
  refine ⟨hl, fun l' hl' hsup => ?_⟩
  obtain ⟨T, hT⟩ := (hsup.1 _ (chooser_min a)).exists
  rw [econ_value, econ_value] at hT
  simp only [Fin.sum_univ_two, hw, min_self] at hT
  have m00 := min_le_right (w l' 0 0) a
  have m01 := min_le_right (w l' 0 1) a
  have m10 := min_le_right (w l' 1 0) a
  have m11 := min_le_right (w l' 1 1) a
  have hge : ∀ s b, a ≤ w l' s b := by
    intro s b
    have key : a ≤ min (w l' s b) a := by
      fin_cases s <;> fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one] <;> linarith
    exact (le_min_iff.1 key).1
  refine Contract.not_superior_of_le (fun s b => ?_) hsup
  rw [econ_welfare, econ_welfare, hw]
  have hc := hcap l' hl' s
  have h0 := hge s 0
  have h1 := hge s 1
  fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one] <;> linarith

/-- Premise M1 holds in a model contract whose welfare is the economy's utility. -/
theorem econ_own (E : Economy (Fin 2) (Fin 2)) (feas : Set Profile) :
    OwnBundle (econContract feas fun l s b => E.u b (l s b)) (fun _ => E) idAlloc :=
  fun _ _ _ => rfl

/-- Premise M2 holds in a model contract whose feasible laws are the feasible allocations. -/
theorem econ_scarce (E : Economy (Fin 2) (Fin 2)) (w : Profile → Fin 2 → Fin 2 → ℝ) :
    Scarce (econContract {l | ∀ s, E.Feasible (l s)} w) (fun _ => E) idAlloc :=
  fun _ hl s => hl s

/-- Premise M4 holds in a model contract whose feasible laws are the feasible allocations. -/
theorem econ_rich (E : Economy (Fin 2) (Fin 2)) (w : Profile → Fin 2 → Fin 2 → ℝ) :
    Rich (econContract {l | ∀ s, E.Feasible (l s)} w) (fun _ => E) idAlloc :=
  fun Y hY => ⟨Y, hY, fun _ => rfl⟩

/-- The cost of a bundle of two goods, written out. -/
theorem cost_two (p z : Fin 2 → ℝ) : cost p z = p 0 * z 0 + p 1 * z 1 := by
  simp [cost, Fin.sum_univ_two]

/-- A bundle of two goods is nonnegative when both amounts are. -/
theorem nonneg_two {z : Fin 2 → ℝ} (h0 : 0 ≤ z 0) (h1 : 0 ≤ z 1) : 0 ≤ z :=
  Pi.le_def.2 (Fin.forall_fin_two.2 ⟨h0, h1⟩)

/-- Feasibility of an allocation of two goods to two agents, written out. -/
theorem feasible_two {E : Economy (Fin 2) (Fin 2)} {z : Fin 2 → Fin 2 → ℝ} :
    E.Feasible z ↔ (0 ≤ z 0 0 ∧ 0 ≤ z 0 1 ∧ 0 ≤ z 1 0 ∧ 0 ≤ z 1 1) ∧
      z 0 0 + z 1 0 ≤ E.endow 0 0 + E.endow 1 0 ∧ z 0 1 + z 1 1 ≤ E.endow 0 1 + E.endow 1 1 := by
  simp only [Economy.Feasible, Fin.forall_fin_two, Pi.le_def, Pi.zero_apply, Fin.sum_univ_two]
  tauto

/-! ### 4a. A market where the veil endorses the market outcome, and one where it does not -/

/-- Linear utilities: agent 0 values good 0 twice as much as good 1, agent 1 the reverse. -/
def uLin : Fin 2 → (Fin 2 → ℝ) → ℝ := ![fun z => 2 * z 0 + z 1, fun z => z 0 + 2 * z 1]

/-- Equal endowments: each agent owns one unit of the good the other prefers. -/
def eEq : Economy (Fin 2) (Fin 2) := ⟨![![0, 1], ![1, 0]], uLin⟩

/-- Unequal endowments: agent 0 owns everything. -/
def eUneq : Economy (Fin 2) (Fin 2) := ⟨![![1, 1], ![0, 0]], uLin⟩

/-- Each agent gets the good it prefers. -/
def xStar : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 1]]

/-- Agent 0 keeps everything. -/
def xLF : Fin 2 → Fin 2 → ℝ := ![![1, 1], ![0, 0]]

/-- Agent 0's linear utility, written out. -/
theorem uLin_zero (z : Fin 2 → ℝ) : uLin 0 z = 2 * z 0 + z 1 := by simp [uLin]
/-- Agent 1's linear utility, written out. -/
theorem uLin_one (z : Fin 2 → ℝ) : uLin 1 z = z 0 + 2 * z 1 := by simp [uLin]

/-- The linear utilities are strictly increasing. -/
theorem uLin_strict (i : Fin 2) : StrictlyIncreasing (uLin i) := by
  intro x y _ h
  have h0 := h 0
  have h1 := h 1
  fin_cases i
  · simp only [Fin.zero_eta, uLin_zero]; linarith
  · simp only [Fin.mk_one, uLin_one]; linarith

/-- The linear utilities are continuous. -/
theorem uLin_cont (i : Fin 2) : ContinuousOn (uLin i) {y | 0 ≤ y} := by
  fin_cases i
  · simp only [Fin.zero_eta, uLin, Matrix.cons_val_zero]
    exact (by fun_prop : Continuous fun z : Fin 2 → ℝ => 2 * z 0 + z 1).continuousOn
  · simp only [Fin.mk_one, uLin, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact (by fun_prop : Continuous fun z : Fin 2 → ℝ => z 0 + 2 * z 1).continuousOn

/-- **The equilibrium from equal endowments.** At prices (1, 1) each agent sells the good it owns and buys the one it
prefers. -/
theorem eEq_equilibrium : eEq.Equilibrium ![1, 1] xStar := by
  refine ⟨nonneg_two (by simp) (by simp), feasible_two.2 ⟨by simp [xStar], by simp [xStar, eEq],
    by simp [xStar, eEq]⟩, fun i => ⟨⟨?_, ?_⟩, fun y hy => ?_⟩⟩
  · fin_cases i <;> exact nonneg_two (by simp [xStar]) (by simp [xStar])
  · fin_cases i <;> simp [cost_two, xStar, eEq]
  · have h0 : 0 ≤ y 0 := hy.1 0
    have h1 : 0 ≤ y 1 := hy.1 1
    have hb := hy.2
    fin_cases i <;> simp [cost_two, xStar, eEq, uLin_zero, uLin_one] at hb ⊢ <;> linarith

/-- **The equilibrium from unequal endowments.** At prices (2, 1) agent 0 keeps everything, and agent 1, with nothing
to sell, gets nothing. -/
theorem eUneq_equilibrium : eUneq.Equilibrium ![2, 1] xLF := by
  refine ⟨nonneg_two (by simp) (by simp), feasible_two.2 ⟨by simp [xLF], by simp [xLF, eUneq],
    by simp [xLF, eUneq]⟩, fun i => ⟨⟨?_, ?_⟩, fun y hy => ?_⟩⟩
  · fin_cases i <;> exact nonneg_two (by simp [xLF]) (by simp [xLF])
  · fin_cases i <;> simp [cost_two, xLF, eUneq]
  · have h0 : 0 ≤ y 0 := hy.1 0
    have h1 : 0 ≤ y 1 := hy.1 1
    have hb := hy.2
    fin_cases i <;> simp [cost_two, xLF, eUneq, uLin_zero, uLin_one] at hb ⊢ <;> linarith

/-- The market contract: laws are state-contingent allocations of the one unit of each good there is, and a being's
welfare is its linear utility of its bundle. -/
noncomputable abbrev marketC : Contract twoWorld :=
  econContract {l | ∀ s, eEq.Feasible (l s)} fun l s b => uLin b (l s b)

/-- The free market from equal endowments. -/
def lStar : Profile := fun _ => xStar

/-- The free market from unequal endowments (laissez-faire when agent 0 owns everything). -/
def lLF : Profile := fun _ => xLF

/-- Both endowments have the same totals, so they allow the same allocations. -/
theorem eEq_feasible_iff_eUneq (z : Fin 2 → Fin 2 → ℝ) : eEq.Feasible z ↔ eUneq.Feasible z := by
  rw [feasible_two, feasible_two]
  simp [eEq, eUneq]

/-- The premises M1–M4 hold in the market contract, for both endowments. -/
theorem marketC_premises :
    OwnBundle marketC (fun _ => eEq) idAlloc ∧ Scarce marketC (fun _ => eEq) idAlloc ∧
      Nonsatiated marketC (fun _ => eEq) ∧ Rich marketC (fun _ => eEq) idAlloc ∧
    OwnBundle marketC (fun _ => eUneq) idAlloc ∧ Scarce marketC (fun _ => eUneq) idAlloc ∧
      Nonsatiated marketC (fun _ => eUneq) ∧ Rich marketC (fun _ => eUneq) idAlloc :=
  ⟨fun _ _ _ => rfl, econ_scarce _ _, fun _ b => (uLin_strict b).lns, econ_rich _ _,
    fun _ _ _ => rfl, fun _ hl s => (eEq_feasible_iff_eUneq _).1 (hl s), fun _ b => (uLin_strict b).lns,
    fun Y hY => ⟨Y, fun s => (eEq_feasible_iff_eUneq _).2 (hY s), fun _ => rfl⟩⟩

/-- The equal-endowment law is a free market. -/
theorem lStar_market : MarketLaw marketC (fun _ => eEq) idAlloc lStar := fun _ => ⟨_, eEq_equilibrium⟩

/-- The laissez-faire law is a free market from the unequal endowments. -/
theorem lLF_market : MarketLaw marketC (fun _ => eUneq) idAlloc lLF := fun _ => ⟨_, eUneq_equilibrium⟩

/-- In the market contract no feasible allocation gives the two beings more than 4 together. -/
theorem marketC_cap : ∀ l' ∈ ({l | ∀ s, eEq.Feasible (l s)} : Set Profile), ∀ s,
    uLin 0 (l' s 0) + uLin 1 (l' s 1) ≤ 2 * 2 := by
  intro l' hl' s
  obtain ⟨⟨a, b, c, d⟩, e, f⟩ := feasible_two.1 (hl' s)
  simp only [uLin_zero, uLin_one, eEq] at *
  simp at e f
  linarith

/-- **In the market contract the free market from equal endowments is justified:** no feasible law is superior to
it. -/
theorem lStar_justified : marketC.Justified lStar :=
  econ_justified 2 (fun _ => eEq_equilibrium.2.1)
    (fun s b => by fin_cases b <;> norm_num [lStar, xStar, uLin_zero, uLin_one]) marketC_cap

/-- Every increasing concave chooser weakly prefers the welfare pair (2, 2) to (3, 0). -/
theorem chooser_spread {φ : ℝ → ℝ} (hφ : Chooser φ) : φ 3 + φ 0 ≤ 2 * φ 2 := by
  have h := hφ.2.2 (Set.mem_univ (3 : ℝ)) (Set.mem_univ (0 : ℝ)) (by norm_num : (0 : ℝ) ≤ 2 / 3)
    (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num)
  have hm := hφ.1 (by norm_num : (0 : ℝ) ≤ 3)
  simp only [smul_eq_mul] at h
  rw [show (2 / 3 : ℝ) * 3 + 1 / 3 * 0 = 2 by norm_num] at h
  linarith

/-- **The veil prefers the market from equal endowments to laissez-faire from unequal ones.** Every increasing
concave chooser weakly prefers it, and the utilitarian chooser strictly. -/
theorem lStar_superior_lLF : marketC.Superior lStar lLF := by
  refine ⟨fun φ hφ => Filter.Eventually.of_forall fun T => ?_, id, chooser_id, Filter.Eventually.of_forall
    fun T => ?_⟩
  · rw [econ_value, econ_value]
    norm_num [Fin.sum_univ_two, lStar, lLF, xStar, xLF, uLin_zero, uLin_one]
    linarith [chooser_spread hφ]
  · rw [econ_value, econ_value]
    norm_num [Fin.sum_univ_two, lStar, lLF, xStar, xLF, uLin_zero, uLin_one]

/-- **Laissez-faire is efficient but not justified: the veil rejects it on grounds of distribution alone.** In the
market contract, with all of M1–M4: the free market from unequal endowments is efficient (the first welfare theorem),
yet it is not justified, because the free market from equal endowments is superior to it, and that one is justified.
The justified law is a free market after a redistribution of the endowments. -/
theorem laissezFaire_rejected :
    MarketLaw marketC (fun _ => eUneq) idAlloc lLF ∧ marketC.Efficient lLF ∧ ¬ marketC.Justified lLF ∧
      marketC.Superior lStar lLF ∧ marketC.Justified lStar ∧
      MarketAfterRedistribution marketC (fun _ => eUneq) idAlloc lStar := by
  obtain ⟨-, -, -, -, h1, h2, h3, -⟩ := marketC_premises
  refine ⟨lLF_market, market_efficient h1 h2 h3 lLF_market,
    fun h => h.2 lStar (fun _ => eEq_equilibrium.2.1) lStar_superior_lLF, lStar_superior_lLF, lStar_justified,
    fun _ => ⟨eEq.endow, fun g => by fin_cases g <;> simp [eEq, eUneq], ![1, 1], eEq_equilibrium⟩⟩

/-- The law that forbids all trade: each being keeps its equal endowment. -/
def lAutarky : Profile := fun _ => eEq.endow

/-- **A ban on trade is rejected by the veil (voluntary exchange).** In the market contract, the law under which each
being keeps its endowment, forbidding the trade that both want, is not justified. -/
theorem autarky_not_justified : ¬ marketC.Justified lAutarky := by
  obtain ⟨h1, h2, -, h4, -⟩ := marketC_premises
  refine not_justified_of_retrade h1 h2 h4 (s := 0) (S := univ)
    ⟨xStar, fun b _ => eEq_equilibrium.2.1.1 b, fun g => ?_, fun b _ => ?_, 0, mem_univ _, ?_⟩
  · rw [Fin.sum_univ_two, Fin.sum_univ_two]
    fin_cases g <;> norm_num [xStar, lAutarky, eEq, idAlloc]
  · rw [econ_welfare]
    fin_cases b <;> norm_num [lAutarky, eEq, xStar, uLin_zero, uLin_one]
  · rw [econ_welfare]
    norm_num [lAutarky, eEq, xStar, uLin_zero, uLin_one]

/-! ### 4b. Each premise is needed -/

/-- Utility that sums the two goods. -/
def uSum (z : Fin 2 → ℝ) : ℝ := z 0 + z 1

/-- Summing the goods is strictly increasing. -/
theorem uSum_strict : StrictlyIncreasing uSum := fun _ _ _ h => by
  have := h 0
  have := h 1
  simp only [uSum]
  linarith

/-- One unit of each good for each agent. -/
def xOne : Fin 2 → Fin 2 → ℝ := fun _ _ => 1

/-- The law that gives every being one unit of each good, in every state. -/
def lOne : Profile := fun _ => xOne

/-- Agent 0 is satiated (it values nothing); agent 1 sums the goods; agent 0 owns everything. -/
def eSat : Economy (Fin 2) (Fin 2) := ⟨![![1, 1], ![0, 0]], ![fun _ => 0, uSum]⟩

/-- In the satiation economy, at prices (1, 1), agent 0 keeps everything and agent 1 gets nothing. -/
theorem eSat_equilibrium : eSat.Equilibrium ![1, 1] xLF := by
  refine ⟨nonneg_two (by simp) (by simp), feasible_two.2 ⟨by simp [xLF], by simp [xLF, eSat],
    by simp [xLF, eSat]⟩, fun i => ⟨⟨?_, ?_⟩, fun y hy => ?_⟩⟩
  · fin_cases i <;> exact nonneg_two (by simp [xLF]) (by simp [xLF])
  · fin_cases i <;> simp [cost_two, xLF, eSat]
  · have hb := hy.2
    fin_cases i <;> simp [cost_two, xLF, eSat, uSum] at hb ⊢
    linarith

/-- The contract of the satiation model. -/
noncomputable abbrev satC : Contract twoWorld :=
  econContract {l | ∀ s, eSat.Feasible (l s)} fun l s b => eSat.u b (l s b)

/-- **Premise M3 (nonsatiation) is needed.** In a model of every axiom where M1, M2 and M4 hold but one being is
satiated, a free market is not efficient: giving the satiated being's goods to the other is better for one being and
worse for none. So the free market is not justified either. -/
theorem nonsatiation_needed :
    OwnBundle satC (fun _ => eSat) idAlloc ∧ Scarce satC (fun _ => eSat) idAlloc ∧
      Rich satC (fun _ => eSat) idAlloc ∧ MarketLaw satC (fun _ => eSat) idAlloc lLF ∧
      ¬ Nonsatiated satC (fun _ => eSat) ∧ ¬ satC.Efficient lLF ∧ ¬ satC.Justified lLF := by
  have hne : ¬ satC.Efficient lLF := by
    refine fun h => h ⟨fun _ => ![![0, 0], ![1, 1]], fun _ => feasible_two.2 ⟨by simp, by simp [eSat],
      by simp [eSat]⟩, fun s b => ?_, 0, 1, ?_⟩
    · rw [econ_welfare, econ_welfare]
      fin_cases b <;> norm_num [lLF, xLF, eSat, uSum]
    · rw [econ_welfare, econ_welfare]
      norm_num [lLF, xLF, eSat, uSum]
  refine ⟨fun _ _ _ => rfl, econ_scarce _ _, econ_rich _ _, fun _ => ⟨_, eSat_equilibrium⟩, fun h => ?_, hne,
    fun h => hne h.efficient⟩
  obtain ⟨y, -, -, hlt⟩ := h 0 0 0 le_rfl 1 one_pos
  simp [eSat] at hlt

/-- Both agents sum the goods; each owns one unit of each. -/
def eSum : Economy (Fin 2) (Fin 2) := ⟨fun _ _ => 1, fun _ => uSum⟩

/-- In the summing economy, at prices (1, 1), each agent keeps its endowment. -/
theorem eSum_equilibrium : eSum.Equilibrium ![1, 1] xOne := by
  refine ⟨nonneg_two (by simp) (by simp), feasible_two.2 ⟨by simp [xOne], by simp [xOne, eSum],
    by simp [xOne, eSum]⟩, fun i => ⟨⟨nonneg_two (by simp [xOne]) (by simp [xOne]), by simp [cost_two, xOne, eSum]⟩,
    fun y hy => ?_⟩⟩
  have hb := hy.2
  simp [cost_two, xOne, eSum, uSum] at hb ⊢
  linarith

/-- The contract of the externality model: a being's welfare is its own consumption less twice the other's (each
being's consumption pollutes the other's air). -/
noncomputable abbrev extC : Contract twoWorld :=
  econContract {l | ∀ s, eSum.Feasible (l s)} fun l s b => uSum (l s b) - 2 * uSum (l s (b + 1))

/-- **Premise M1 (no externalities) is needed.** In a model of every axiom where M2, M3 and M4 hold but consumption
harms the other being, the free market is not efficient: consuming nothing is better for both. -/
theorem externality_needed :
    Scarce extC (fun _ => eSum) idAlloc ∧ Nonsatiated extC (fun _ => eSum) ∧ Rich extC (fun _ => eSum) idAlloc ∧
      MarketLaw extC (fun _ => eSum) idAlloc lOne ∧ ¬ OwnBundle extC (fun _ => eSum) idAlloc ∧
      ¬ extC.Efficient lOne ∧ ¬ extC.Justified lOne := by
  have hne : ¬ extC.Efficient lOne := by
    refine fun h => h ⟨fun _ _ _ => 0, fun _ => feasible_two.2 ⟨by simp, by simp [eSum], by simp [eSum]⟩,
      fun s b => ?_, 0, 0, ?_⟩
    · rw [econ_welfare, econ_welfare]
      norm_num [lOne, xOne, uSum]
    · rw [econ_welfare, econ_welfare]
      norm_num [lOne, xOne, uSum]
  refine ⟨econ_scarce _ _, fun _ _ => uSum_strict.lns, econ_rich _ _, fun _ => ⟨_, eSum_equilibrium⟩,
    fun h => ?_, hne, fun h => hne h.efficient⟩
  have := h lOne 0 0
  rw [econ_welfare] at this
  norm_num [lOne, xOne, uSum, eSum] at this

/-- The contract of the abundance model: any nonnegative allocation is a feasible law, as if goods could be made
from nothing. -/
noncomputable abbrev freeC : Contract twoWorld :=
  econContract {l | ∀ s b, 0 ≤ l s b} fun l s b => uLin b (l s b)

/-- **Premise M2 (scarcity) is needed.** In a model of every axiom where M1, M3 and M4 hold but a feasible law may
hand out more than there is, the free market is not efficient. -/
theorem scarcity_needed :
    OwnBundle freeC (fun _ => eEq) idAlloc ∧ Nonsatiated freeC (fun _ => eEq) ∧ Rich freeC (fun _ => eEq) idAlloc ∧
      MarketLaw freeC (fun _ => eEq) idAlloc lStar ∧ ¬ Scarce freeC (fun _ => eEq) idAlloc ∧
      ¬ freeC.Efficient lStar := by
  refine ⟨fun _ _ _ => rfl, fun _ b => (uLin_strict b).lns, fun Y hY => ⟨Y, fun s b => (hY s).1 b, fun _ => rfl⟩,
    fun _ => ⟨_, eEq_equilibrium⟩, fun h => ?_, fun h => h ⟨fun _ _ _ => 2,
      fun _ _ => nonneg_two (by norm_num) (by norm_num), fun s b => ?_, 0, 0, ?_⟩⟩
  · obtain ⟨-, h2, -⟩ := feasible_two.1 (h (fun _ _ _ => 2) (fun _ _ => nonneg_two (by norm_num) (by norm_num)) 0)
    norm_num [eEq, idAlloc] at h2
  · rw [econ_welfare, econ_welfare]
    fin_cases b <;> norm_num [lStar, xStar, uLin_zero, uLin_one]
  · rw [econ_welfare, econ_welfare]
    norm_num [lStar, xStar, uLin_zero, uLin_one]

/-- The law that gives nobody anything. -/
def lZero : Profile := fun _ _ _ => 0

/-- The contract of the poor-laws model: the only feasible law gives nobody anything. -/
noncomputable abbrev poorC : Contract twoWorld :=
  econContract {lZero} fun l s b => uLin b (l s b)

/-- **Premise M4 (richness) is needed** for the derivation from the veil. In a model of every axiom where M1, M2 and
M3 hold but the laws cannot bring about every feasible allocation, a justified law wastes everything: its
allocation is not Pareto efficient. -/
theorem richness_needed :
    OwnBundle poorC (fun _ => eEq) idAlloc ∧ Scarce poorC (fun _ => eEq) idAlloc ∧
      Nonsatiated poorC (fun _ => eEq) ∧ poorC.Justified lZero ∧ ¬ Rich poorC (fun _ => eEq) idAlloc ∧
      ¬ eEq.ParetoEfficient (idAlloc lZero 0) := by
  refine ⟨fun _ _ _ => rfl, fun l hl s => ?_, fun _ b => (uLin_strict b).lns,
    ⟨rfl, fun l' hl' => ?_⟩, fun h => ?_, fun h => ?_⟩
  · rw [Set.mem_singleton_iff] at hl
    subst hl
    exact feasible_two.2 ⟨by simp [lZero], by norm_num [lZero, eEq], by norm_num [lZero, eEq]⟩
  · rw [Set.mem_singleton_iff] at hl'
    subst hl'
    exact Contract.not_superior_of_le fun _ _ => le_rfl
  · obtain ⟨l, hl, hY⟩ := h (fun _ => xStar) fun _ => eEq_equilibrium.2.1
    rw [Set.mem_singleton_iff] at hl
    subst hl
    have := congrFun (congrFun (hY 0) 0) 0
    norm_num [lZero, xStar] at this
  · refine h.2 xStar eEq_equilibrium.2.1 ⟨fun b => ?_, 0, ?_⟩
    · fin_cases b <;> norm_num [lZero, xStar, eEq, uLin_zero, uLin_one]
    · norm_num [lZero, xStar, eEq, uLin_zero, uLin_one]

/-! ### 4c. The derivation from the veil is not vacuous; convexity is needed -/

/-- Leontief utility: the goods are perfect complements. -/
def uLeo (z : Fin 2 → ℝ) : ℝ := min (z 0) (z 1)

/-- A utility for which the goods are perfect substitutes in the extreme: only the larger amount counts. Its
preferences are not convex. -/
def uMax (z : Fin 2 → ℝ) : ℝ := max (z 0) (z 1)

/-- Leontief utility is strictly increasing. -/
theorem uLeo_strict : StrictlyIncreasing uLeo := fun _ _ _ h =>
  lt_min (lt_of_le_of_lt (min_le_left _ _) (h 0)) (lt_of_le_of_lt (min_le_right _ _) (h 1))

/-- The utility `max` is strictly increasing. -/
theorem uMax_strict : StrictlyIncreasing uMax := fun _ _ _ h =>
  max_lt (lt_of_lt_of_le (h 0) (le_max_left _ _)) (lt_of_lt_of_le (h 1) (le_max_right _ _))

/-- Leontief utility is continuous. -/
theorem uLeo_cont : ContinuousOn uLeo {y | 0 ≤ y} :=
  ((continuous_apply 0).min (continuous_apply 1)).continuousOn

/-- The utility `max` is continuous. -/
theorem uMax_cont : ContinuousOn uMax {y | 0 ≤ y} :=
  ((continuous_apply 0).max (continuous_apply 1)).continuousOn

/-- Leontief preferences are convex. -/
theorem uLeo_convex : ConvexPrefs uLeo := by
  intro r y hy y' hy' a b ha hb hab
  refine ⟨Pi.le_def.2 fun g => ?_, ?_⟩
  · have h1 : 0 ≤ y g := hy.1 g
    have h2 : 0 ≤ y' g := hy'.1 g
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    exact add_nonneg (mul_nonneg ha h1) (mul_nonneg hb h2)
  · obtain ⟨h1, h2⟩ := lt_min_iff.1 hy.2
    obtain ⟨h3, h4⟩ := lt_min_iff.1 hy'.2
    have key : ∀ c d : ℝ, r < c → r < d → r < a * c + b * d := fun c d hc hd => by
      have hr : a * r + b * r = r := by rw [← add_mul, hab, one_mul]
      rcases ha.lt_or_eq with ha' | ha'
      · linarith [mul_lt_mul_of_pos_left hc ha', mul_le_mul_of_nonneg_left hd.le hb]
      · have hb' : 0 < b := by linarith
        linarith [mul_le_mul_of_nonneg_left hc.le ha, mul_lt_mul_of_pos_left hd hb']
    show r < min ((a • y + b • y') 0) ((a • y + b • y') 1)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact lt_min (key _ _ h1 h3) (key _ _ h2 h4)

/-- The preferences of `max` are not convex: (2, 0) and (0, 2) are both better than their midpoint (1, 1). -/
theorem uMax_not_convex : ¬ ConvexPrefs uMax := by
  intro h
  have hA : (![2, 0] : Fin 2 → ℝ) ∈ {y : Fin 2 → ℝ | 0 ≤ y ∧ 1 < uMax y} :=
    ⟨nonneg_two (by norm_num) (by norm_num), by norm_num [uMax]⟩
  have hB : (![0, 2] : Fin 2 → ℝ) ∈ {y : Fin 2 → ℝ | 0 ≤ y ∧ 1 < uMax y} :=
    ⟨nonneg_two (by norm_num) (by norm_num), by norm_num [uMax]⟩
  have := (h 1 hA hB (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).2
  norm_num [uMax] at this

/-- Both agents' goods are perfect complements; each owns one unit of each. -/
def eLeo : Economy (Fin 2) (Fin 2) := ⟨fun _ _ => 1, fun _ => uLeo⟩

/-- Agent 0's preferences are not convex; agent 1's goods are perfect complements; each owns one unit of each. -/
def eMM : Economy (Fin 2) (Fin 2) := ⟨fun _ _ => 1, ![uMax, uLeo]⟩

/-- The contract of the Leontief model. -/
noncomputable abbrev leoC : Contract twoWorld :=
  econContract {l | ∀ s, eLeo.Feasible (l s)} fun l s b => eLeo.u b (l s b)

/-- The contract of the non-convex model. -/
noncomputable abbrev mmC : Contract twoWorld :=
  econContract {l | ∀ s, eMM.Feasible (l s)} fun l s b => eMM.u b (l s b)

/-- With one unit of each good per agent, the equal split is feasible. -/
theorem lOne_feasible {E : Economy (Fin 2) (Fin 2)} (hE : ∀ i g, E.endow i g = 1) (s : Fin 2) :
    E.Feasible (lOne s) :=
  feasible_two.2 ⟨by simp [lOne, xOne], by simp [lOne, xOne, hE], by simp [lOne, xOne, hE]⟩

/-- **The premises of the derivation are consistent, and its conclusion is met.** In the Leontief model every axiom,
premises M1–M4, convex preferences, continuity and positivity hold; the equal split is justified, and it is a free
market after a redistribution. -/
theorem leontief_consistent :
    OwnBundle leoC (fun _ => eLeo) idAlloc ∧ Scarce leoC (fun _ => eLeo) idAlloc ∧
      Nonsatiated leoC (fun _ => eLeo) ∧ Rich leoC (fun _ => eLeo) idAlloc ∧ (∀ b, ConvexPrefs (eLeo.u b)) ∧
      (∀ b, ContinuousOn (eLeo.u b) {y | 0 ≤ y}) ∧ (∀ s b g, 0 < lOne s b g) ∧ leoC.Justified lOne ∧
      MarketAfterRedistribution leoC (fun _ => eLeo) idAlloc lOne := by
  have hJ : leoC.Justified lOne := by
    refine econ_justified 1 (lOne_feasible (fun _ _ => rfl)) (fun s b => by simp [eLeo, uLeo, lOne, xOne])
      fun l' hl' s => ?_
    obtain ⟨-, e, -⟩ := feasible_two.1 (hl' s)
    simp only [eLeo] at e
    show min (l' s 0 0) (l' s 0 1) + min (l' s 1 0) (l' s 1 1) ≤ 2 * 1
    linarith [min_le_left (l' s 0 0) (l' s 0 1), min_le_left (l' s 1 0) (l' s 1 1)]
  refine ⟨fun _ _ _ => rfl, econ_scarce _ _, fun _ _ => uLeo_strict.lns, econ_rich _ _, fun _ => uLeo_convex,
    fun _ => uLeo_cont, fun _ _ _ => one_pos, hJ, ?_⟩
  exact Justified.marketAfterRedistribution hJ (fun _ _ _ => rfl) (econ_scarce _ _) (fun _ _ => uLeo_strict.lns)
    (econ_rich _ _) (fun _ _ => uLeo_convex) (fun _ _ => uLeo_cont) fun _ _ _ => one_pos

/-- **Convex preferences are needed.** In a model of every axiom where M1–M4, continuity and positivity hold but one
being's preferences are not convex, the equal split is justified, yet it is a free market after no redistribution at
all: at any prices the non-convex being can afford a bundle it prefers. -/
theorem convexity_needed :
    OwnBundle mmC (fun _ => eMM) idAlloc ∧ Scarce mmC (fun _ => eMM) idAlloc ∧ Nonsatiated mmC (fun _ => eMM) ∧
      Rich mmC (fun _ => eMM) idAlloc ∧ (∀ b, ContinuousOn (eMM.u b) {y | 0 ≤ y}) ∧ (∀ s b g, 0 < lOne s b g) ∧
      ConvexPrefs (eMM.u 1) ∧ ¬ ConvexPrefs (eMM.u 0) ∧ mmC.Justified lOne ∧
      ¬ MarketAfterRedistribution mmC (fun _ => eMM) idAlloc lOne := by
  have hJ : mmC.Justified lOne := by
    refine econ_justified 1 (lOne_feasible (fun _ _ => rfl)) (fun s b => ?_) fun l' hl' s => ?_
    · fin_cases b <;> simp [eMM, uMax, uLeo, lOne, xOne]
    · obtain ⟨-, e, f⟩ := feasible_two.1 (hl' s)
      simp only [eMM] at e f
      show max (l' s 0 0) (l' s 0 1) + min (l' s 1 0) (l' s 1 1) ≤ 2 * 1
      rcases le_total (l' s 0 0) (l' s 0 1) with h | h
      · rw [max_eq_right h]; linarith [min_le_right (l' s 1 0) (l' s 1 1)]
      · rw [max_eq_left h]; linarith [min_le_left (l' s 1 0) (l' s 1 1)]
  have hu : ∀ b, StrictlyIncreasing (eMM.u b) := fun b => by
    fin_cases b
    exacts [uMax_strict, uLeo_strict]
  refine ⟨fun _ _ _ => rfl, econ_scarce _ _, fun _ b => (hu b).lns, econ_rich _ _, fun b => ?_,
    fun _ _ _ => one_pos, uLeo_convex, uMax_not_convex, hJ, fun h => ?_⟩
  · fin_cases b
    exacts [uMax_cont, uLeo_cont]
  obtain ⟨ω, -, p, hp0, -, hag⟩ := h 0
  have hb : cost p (xOne 0) ≤ cost p (ω 0) := (hag 0).1.2
  rw [cost_two p (xOne 0)] at hb
  simp only [xOne, mul_one] at hb
  have e0 : 0 ≤ p 0 := hp0 0
  have e1 : 0 ≤ p 1 := hp0 1
  rcases le_total (p 0) (p 1) with hle | hle
  · have := (hag 0).2 ![2, 0] ⟨nonneg_two (by norm_num) (by norm_num), by
      show cost p ![2, 0] ≤ cost p (ω 0)
      rw [cost_two]
      norm_num
      linarith⟩
    change uMax ![2, 0] ≤ uMax (xOne 0) at this
    norm_num [uMax, xOne] at this
  · have := (hag 0).2 ![0, 2] ⟨nonneg_two (by norm_num) (by norm_num), by
      show cost p ![0, 2] ≤ cost p (ω 0)
      rw [cost_two]
      norm_num
      linarith⟩
    change uMax ![0, 2] ≤ uMax (xOne 0) at this
    norm_num [uMax, xOne] at this

end Models

end Lex.Markets
