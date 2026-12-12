/-
Lex.Suffering: protection from pain and suffering (P5).

**Target.** P5, protection from pain and suffering, in the qualified form adopted: a being may be made to suffer
only with its consent, for its own greater good (judged ex ante), or to spare others at least equal suffering. Two
forms: `Contract.Protects` (third clause compared state by state), and `ProtectsExAnte` (third
clause compared in expected suffering), the restatement adopted after `Lex.Existence.P5_no_choice`.
Where suffering does not depend on the state they agree (`protects_iff_exAnte`).

**Derived from the veil (V), for every chooser.**
- (a) The weak form, with no premise: a justified law causes no suffering that a feasible law could spare at no
  being's cost (`justified_weakProtects`, `justified_relief_costs`, `justified_no_free_relief`).
- (b) The qualified form, both forms, in a **triage among equals** (`protects_of_triage`,
  `protectsExAnte_of_triage`). Premises (`Triage`): `GoodsFixed` (suffering is all a law changes: suffering weighs
  lexically), `Stateless`, `OneVictim` (at most one sufferer per law and state), `VictimsEqual` (whoever may be made
  to suffer has the same chance behind the veil) and `SufferingFirst` (whoever suffers more is worse off than whoever
  suffers less: suffering outweighs every difference in other goods, so the sufferer is the worse-off). Each premise
  is needed: worlds 1, 3, 4, 5, 6 meet the other four and have a justified law violating both forms
  (`goodsFixed_needed`, `stateless_needed`, `oneVictim_needed`, `victimsEqual_needed`, `sufferingFirst_needed`).
  They are consistent together, and the target is not vacuous (world 7, `triage_consistent`).

**Derived for maximin choosers only.** A law that maximin choosers pick (`MaxFloor`, the worst-off position as high
as possible; `maxFloor_of_threshold` links it to the threshold choosers `min · m`) protects in both forms under
`SufferingFirst` and `Stateless` alone (`maxFloor_protects`, `maxFloor_protectsExAnte`): no premise on goods, on the
number of victims, or on standing. Both premises are needed (worlds 6 and 3). Utilitarian choosers disagree where
suffering is spread thinly over many (world 4) and where it falls on a being of lower standing (world 5); there a
maximin-like chooser prefers the protecting law (`w4_maximin`, `w5_maximin`).

**Compatibility.** Where suffering comes first and is stateless, with finitely many feasible laws, some justified law
protects in both forms (`exists_justified_protects`): there P5 and the veil do not conflict.

**Not derivable.** P5 does not follow from V alone (`independence`, world 1: a justified law makes one being suffer,
without its consent and against its own good, for large gains to another). Without `SufferingFirst` the two can
conflict outright (`conflict`, world 2: the one justified law makes a being suffer to relieve another's deprivation,
and the one protecting law is beaten by it for every chooser; `Lex.Existence.σP5` is the compensated companion).

**Rank.** P5 does NOT rank above the veil. It stays a target (in the version-2 principles,
`Contract.ProtectsExAnte` in `PrinciplesV2`), derived where its premises hold: the weak form always (a), the qualified
form in a triage among equals, or for maximin choosers under `SufferingFirst` (b). This module had proposed ranking P5
(ex ante) above the veil, the contract choosing within the laws that protect (`Contract.JustifiedWithin {l |
Contract.ProtectsExAnte C l}`), because in world 2 (`conflict`) a tie-break below the veil lets the violating law stand.
That analysis stands, but the proposal is not adopted. The facts behind it remain: with finitely many
feasible laws, at least one, some law protects ex ante and a law justified within them exists
(`exists_protectsExAnte`, `exists_justifiedWithin_protectsExAnte`); the state-by-state form can leave none
(`Lex.Existence.P5_no_choice`).

**Standing does not discount suffering**: P5 compares (expected) suffering unweighted by the
beings' chances behind the veil, as `Contract.ProtectsExAnte` does.

**(e) Animals** cannot consent (`consents_party`, W4), so only the own-good and equal-suffering clauses protect them
(`animal_not_consents`, `protects_animal`, `protectsExAnte_animal`). P5 compares suffering unweighted by standing,
while the veil weighs each position by its chance: in world 5 the utilitarian accepts a dolphin's greater suffering
to spare a person a lesser one, which P5 forbids. Where P5 is derived, it gives animals with standing protection from
suffering that their lower standing does not discount, and closes the consent route that persons have.

**Tools in the core.** `expSuffering` and `ProtectsExAnte` are the core's (`Contract.expSuffering`,
`Contract.ProtectsExAnte`), and so are the veil's order lemmas, the finite-maximum lemma, existence within a priority
rule (`Contract.superior_irrefl`, `Contract.superior_trans`, `Lex.exists_maximal_above`,
`Contract.exists_justifiedWithin_of_finite`), `Contract.not_superior_of_lt` and
`Contract.justifiedWithin_of_justified`.

**The local triage premise (for `Lex.Joint`).** `Triage` is global: it asks every pair
of feasible laws to give every being the same goods, so in a model of it no two feasible laws differ in goods, and
the premises of P3 (`Checks.CheckPremiseH`) and of E4 for good then hold of every feasible law, vacuously
(`Lex.Joint`, section 2). `TriageAt C l` asks the five conditions only of the law `l` itself and of the feasible laws
that would spare one of its beings some suffering in some state (`Spares C l' l`), which are all the pairs the
derivation uses: those laws give every being, in every state, the goods `l` gives it; suffering under `l` and under
them does not depend on the state; under `l` and under each of them at most one being suffers in a state; a victim of
`l` and a victim of such a law in the same state have the same chance behind the veil; and in every state whoever
suffers more under `l` is worse off than whoever suffers less under such a law (the same state: the global form also
compares across states). Feasible laws that spare none of `l`'s beings anything (a check, an environmental law, a
law that only wastes) are not constrained. The global premise gives the local one (`Triage.triageAt`); the local one
gives P5 in both forms for every chooser (`protects_of_triageAt`, `protectsExAnte_of_triageAt`); and it is strictly
weaker (world 8, `triageAt_weaker`, `triageAt_consistent`: a feasible law that wastes goods and spares nobody breaks
`GoodsFixed`, hence `Triage`, and leaves `TriageAt` and the derivation intact).
-/
import Lex.Axioms

open Finset

namespace Lex.Suffering

open Contract (expSuffering ProtectsExAnte superior_irrefl superior_trans exists_justifiedWithin_of_finite
  not_superior_of_lt)

variable {W : World}

/-! ## 1. Vocabulary -/

/-- The goods a law gives a being in a state: what the being makes of its share in its place's environment, before
its pain and suffering are subtracted. -/
noncomputable def goods (C : Contract W) (l : C.Law) (s : C.State) (b : W.Being) : ℝ :=
  C.good b (C.share l s b) (C.env l s (W.place b) (W.gen b))

/-- A being's welfare is its goods less its suffering (E1). -/
theorem welfare_eq_goods (C : Contract W) (l : C.Law) (s : C.State) (b : W.Being) :
    C.welfare l s b = goods C l s b - C.suffering l s b :=
  C.welfare_eq l s b

/-- `l'` rescues `b` from `l` in state `s`: a feasible law spares `b` some of its suffering there, `b` does not
consent to that suffering, `b` is better off under `l'` ex ante, and no being suffers under `l'` in `s` as much as `b`
suffers under `l`. P5 (the state-by-state form) forbids exactly this. -/
def Rescues (C : Contract W) (l' l : C.Law) (s : C.State) (b : W.Being) : Prop :=
  l' ∈ C.feasible ∧ C.suffering l' s b < C.suffering l s b ∧ ¬ C.consents l s b ∧
    C.expWelfare l b < C.expWelfare l' b ∧ ∀ b', C.suffering l' s b' < C.suffering l s b

variable {C : Contract W}

/-- A law protects (P5, the state-by-state form) exactly when no feasible law rescues any being from it. -/
theorem protects_iff (l : C.Law) : C.Protects l ↔ ∀ l' s b, ¬ Rescues C l' l s b := by
  constructor
  · rintro h l' s b ⟨hl', hlt, hc, he, hall⟩
    rcases h s b l' hl' hlt with hc' | he' | ⟨b', hb'⟩
    · exact hc hc'
    · exact absurd he' (not_le.2 he)
    · exact absurd hb' (not_le.2 (hall b'))
  · intro h s b l' hl' hlt
    by_contra hne
    push Not at hne
    exact h l' s b ⟨hl', hlt, hne.1, hne.2.1, hne.2.2⟩

/-- A law under which no being suffers protects, in both forms. -/
theorem protects_of_zero {l : C.Law} (h : ∀ s b, C.suffering l s b = 0) :
    C.Protects l ∧ ProtectsExAnte C l := by
  refine ⟨fun s b l' _ hlt => ?_, fun s b l' _ hlt => ?_⟩ <;>
  · rw [h s b] at hlt
    exact absurd hlt (not_lt.2 (C.suffering_nonneg l' s b))

/-! ## 2. The premises about the world -/

/-- **Suffering is all a law changes** (suffering weighs lexically): each being's goods in each state are the same
under every feasible law. -/
def GoodsFixed (C : Contract W) : Prop :=
  ∀ l ∈ C.feasible, ∀ l' ∈ C.feasible, ∀ s b, goods C l s b = goods C l' s b

/-- **Suffering does not depend on the state of the world** under any feasible law. -/
def Stateless (C : Contract W) : Prop :=
  ∀ l ∈ C.feasible, ∀ s s' b, C.suffering l s b = C.suffering l s' b

/-- **One victim at a time:** under any feasible law, in any state, at most one being suffers. -/
def OneVictim (C : Contract W) : Prop :=
  ∀ l ∈ C.feasible, ∀ s b b', 0 < C.suffering l s b → 0 < C.suffering l s b' → b = b'

/-- **Equal standing among those who may suffer:** any two beings that feasible laws may make suffer in the same
state have the same chance behind the veil. -/
def VictimsEqual (C : Contract W) : Prop :=
  ∀ l ∈ C.feasible, ∀ l' ∈ C.feasible, ∀ s b b', 0 < C.suffering l s b → 0 < C.suffering l' s b' →
    C.chance b = C.chance b'

/-- **Suffering first** (suffering weighs more than any difference in other goods): whoever suffers more, under
any feasible law in any state, is worse off than whoever suffers less, under any feasible law in any state. With
welfare = goods − suffering, differences in goods are smaller than differences in suffering; in particular no
compensation lifts a greater sufferer above a lesser one. -/
def SufferingFirst (C : Contract W) : Prop :=
  ∀ l ∈ C.feasible, ∀ l' ∈ C.feasible, ∀ s b s' c,
    C.suffering l' s' c < C.suffering l s b → C.welfare l s b < C.welfare l' s' c

/-- Every feasible law has a worst-off position (as it does when there are finitely many beings). -/
def FloorAttained (C : Contract W) : Prop :=
  ∀ l ∈ C.feasible, ∃ s b, ∀ s' c, C.welfare l s b ≤ C.welfare l s' c

/-- The premises of a **triage among equals**, under which every chooser derives P5. -/
structure Triage (C : Contract W) : Prop where
  goods_fixed : GoodsFixed C
  stateless : Stateless C
  one_victim : OneVictim C
  victims_equal : VictimsEqual C
  suffering_first : SufferingFirst C

/-- Where every feasible law gives every being the same goods, suffering comes first. -/
theorem sufferingFirst_of_goods_const (g : ℝ) (h : ∀ l ∈ C.feasible, ∀ s b, goods C l s b = g) :
    SufferingFirst C := by
  intro l hl l' hl' s b s' c hlt
  rw [welfare_eq_goods, welfare_eq_goods, h l hl, h l' hl']
  linarith

/-- Where suffering is stateless, expected suffering is suffering in any one state times the total weight of the
states. -/
theorem expSuffering_of_stateless (hst : Stateless C) {l : C.Law} (hl : l ∈ C.feasible) (s : C.State)
    (b : W.Being) : expSuffering C l b = (∑ s' ∈ C.states, C.prob s') * C.suffering l s b := by
  rw [expSuffering, Finset.sum_mul]
  exact Finset.sum_congr rfl fun s' _ => by rw [hst l hl s' s b]

/-- **Where suffering is stateless, P5 ex ante is P5 state by state.** -/
theorem protects_iff_exAnte (hst : Stateless C) {l : C.Law} (hl : l ∈ C.feasible) :
    C.Protects l ↔ ProtectsExAnte C l := by
  have key : ∀ s, ∀ l' ∈ C.feasible, ∀ b b',
      (C.suffering l s b ≤ C.suffering l' s b' ↔ expSuffering C l b ≤ expSuffering C l' b') := by
    intro s l' hl' b b'
    have hP : 0 < ∑ s' ∈ C.states, C.prob s' := Finset.sum_pos (fun s' _ => C.prob_pos s') ⟨s, C.mem_states s⟩
    rw [expSuffering_of_stateless hst hl s, expSuffering_of_stateless hst hl' s]
    exact (mul_le_mul_iff_of_pos_left hP).symm
  constructor
  · intro h s b l' hl' hlt
    rcases h s b l' hl' hlt with hc | he | ⟨b', hb'⟩
    · exact Or.inl hc
    · exact Or.inr (Or.inl he)
    · exact Or.inr (Or.inr ⟨b', (key s l' hl' b b').1 hb'⟩)
  · intro h s b l' hl' hlt
    rcases h s b l' hl' hlt with hc | he | ⟨b', hb'⟩
    · exact Or.inl hc
    · exact Or.inr (Or.inl he)
    · exact Or.inr (Or.inr ⟨b', (key s l' hl' b b').2 hb'⟩)

/-! ## 3. (a) The weak form, derived from the veil for every chooser -/

/-- `l'` spares `b` some suffering in state `s` at no being's cost: `b` suffers less, has no fewer goods there, and no
being in any state is worse off. -/
def SparesFreely (C : Contract W) (l' l : C.Law) (s : C.State) (b : W.Being) : Prop :=
  C.suffering l' s b < C.suffering l s b ∧ goods C l s b ≤ goods C l' s b ∧
    ∀ s' c, C.welfare l s' c ≤ C.welfare l' s' c

/-- **P5, the weak form:** no feasible law spares a being suffering at no being's cost. -/
def WeakProtects (C : Contract W) (l : C.Law) : Prop :=
  ∀ l' ∈ C.feasible, ∀ s b, ¬ SparesFreely C l' l s b

/-- Sparing a being suffering at no being's cost is a Pareto improvement. -/
theorem SparesFreely.paretoBetter {l l' : C.Law} {s : C.State} {b : W.Being} (h : SparesFreely C l' l s b) :
    C.ParetoBetter l' l :=
  ⟨h.2.2, s, b, by rw [welfare_eq_goods, welfare_eq_goods]; linarith [h.1, h.2.1]⟩

/-- **(a) The weak form of P5 derived from V, for every chooser.** A justified law causes no suffering that a
feasible law could spare at no being's cost. -/
theorem justified_weakProtects {l : C.Law} (h : C.Justified l) : WeakProtects C l :=
  fun l' hl' _ _ hs => h.2 l' hl' (Contract.superior_of_paretoBetter hs.paretoBetter)

/-- **(a), in P5's shape.** Under a justified law, a feasible law that spares a being some suffering without taking
any of its other goods makes some being, in some state, worse off. -/
theorem justified_relief_costs {l l' : C.Law} (h : C.Justified l) (hl' : l' ∈ C.feasible) {s : C.State}
    {b : W.Being} (hlt : C.suffering l' s b < C.suffering l s b) (hg : goods C l s b ≤ goods C l' s b) :
    ∃ s' c, C.welfare l' s' c < C.welfare l s' c := by
  by_contra hne
  push Not at hne
  exact justified_weakProtects h l' hl' s b ⟨hlt, hg, hne⟩

/-- **(a), relief at nobody's cost.** If a feasible law gives every being at least the goods and at most the
suffering a justified law gives it, in every state, it gives every being exactly the same suffering: a justified law
leaves no suffering that could be lifted for free. -/
theorem justified_no_free_relief {l l' : C.Law} (h : C.Justified l) (hl' : l' ∈ C.feasible)
    (hg : ∀ s c, goods C l s c ≤ goods C l' s c) (hs : ∀ s c, C.suffering l' s c ≤ C.suffering l s c) :
    ∀ s c, C.suffering l' s c = C.suffering l s c := by
  intro s c
  by_contra hne
  refine justified_weakProtects h l' hl' s c ⟨lt_of_le_of_ne (hs s c) hne, hg s c, fun s' c' => ?_⟩
  rw [welfare_eq_goods, welfare_eq_goods]
  linarith [hg s' c', hs s' c']

/-! ## 4. The veil's order, and priority to the worst-off

The order lemmas (`Contract.superior_irrefl`, `Contract.superior_trans`), the finite-maximum lemma
(`Lex.exists_maximal_above`) and existence within a priority rule (`Contract.exists_justifiedWithin_of_finite`) are
the core's. So is the strict-preference
lemma (`Contract.not_superior_of_lt`: a law some chooser strictly prefers over every long enough horizon is not beaten
by the other). -/

/-- **Priority to the worst-off (the maximin veto).** If every being in every state has welfare at least `m` under
`l'`, and some being in some state has less than `m` under `l`, the threshold chooser `min · m` (a concave chooser,
maximin in the limit) strictly prefers `l'` over every horizon that includes that being. -/
theorem value_min_lt {l l' : C.Law} {m : ℝ} (hfl : ∀ s c, m ≤ C.welfare l' s c) {s : C.State} {b : W.Being}
    (hb : C.welfare l s b < m) {T : ℕ} (hT : W.gen b ≤ T) :
    C.value T (fun x => min x m) l < C.value T (fun x => min x m) l' := by
  have hle : ∀ s' c, min (C.welfare l s' c) m ≤ min (C.welfare l' s' c) m := fun s' c =>
    (min_le_right _ _).trans (min_eq_right (hfl s' c)).symm.le
  refine Finset.sum_lt_sum (fun s' _ => Finset.sum_le_sum fun c _ =>
    mul_le_mul_of_nonneg_left (hle s' c) (Contract.weight_pos s' c).le) ⟨s, C.mem_states s, ?_⟩
  refine Finset.sum_lt_sum (fun c _ => mul_le_mul_of_nonneg_left (hle s c) (Contract.weight_pos s c).le)
    ⟨b, W.mem_upto.2 hT, mul_lt_mul_of_pos_left ?_ (Contract.weight_pos s b)⟩
  show min (C.welfare l s b) m < min (C.welfare l' s b) m
  rw [min_eq_right (hfl s b), min_eq_left hb.le]
  exact hb

/-- A law that leaves some position below a floor another law guarantees everyone is never superior to it. -/
theorem not_superior_of_floor {l l' : C.Law} {m : ℝ} (hfl : ∀ s c, m ≤ C.welfare l' s c) {s : C.State}
    {b : W.Being} (hb : C.welfare l s b < m) : ¬ C.Superior l l' :=
  not_superior_of_lt (chooser_min m)
    (Filter.eventually_atTop.2 ⟨W.gen b, fun _ hT => value_min_lt hfl hb hT⟩)

/-- For a concave function, the same rise is worth at least as much from a lower start. -/
theorem concave_incr {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ Set.univ φ) {x y d : ℝ} (hxy : x ≤ y) (hd : 0 ≤ d) :
    φ (y + d) - φ y ≤ φ (x + d) - φ x := by
  rcases hxy.eq_or_lt with rfl | hxy
  · exact le_rfl
  rcases hd.eq_or_lt with rfl | hd
  · simp
  have hL : 0 < y + d - x := by linarith
  have ha : 0 ≤ (y - x) / (y + d - x) := div_nonneg (by linarith) hL.le
  have hb : 0 ≤ d / (y + d - x) := div_nonneg hd.le hL.le
  have hab : (y - x) / (y + d - x) + d / (y + d - x) = 1 := by field_simp; ring
  have hba : d / (y + d - x) + (y - x) / (y + d - x) = 1 := by rw [add_comm]; exact hab
  have h1 := hφ.2 (Set.mem_univ x) (Set.mem_univ (y + d)) ha hb hab
  have h2 := hφ.2 (Set.mem_univ x) (Set.mem_univ (y + d)) hb ha hba
  have hne : y + d - x ≠ 0 := hL.ne'
  have e1 : ((y - x) / (y + d - x)) • x + (d / (y + d - x)) • (y + d) = x + d := by
    simp only [smul_eq_mul]; field_simp; ring
  have e2 : (d / (y + d - x)) • x + ((y - x) / (y + d - x)) • (y + d) = y := by
    simp only [smul_eq_mul]; field_simp; ring
  rw [e1] at h1
  rw [e2] at h2
  simp only [smul_eq_mul] at h1 h2
  have k1 : (y - x) / (y + d - x) * φ x + d / (y + d - x) * φ x = φ x := by rw [← add_mul, hab, one_mul]
  have k2 : (y - x) / (y + d - x) * φ (y + d) + d / (y + d - x) * φ (y + d) = φ (y + d) := by
    rw [← add_mul, hab, one_mul]
  linarith

/-- **Two positions, every chooser.** Raising the worse-off position `x` by `σ` is worth at least as much to every
chooser as lowering a position `y ≥ x` by `σ' ≤ σ` costs. -/
theorem two_point {φ : ℝ → ℝ} (hφ : Chooser φ) {x y σ σ' : ℝ} (hxy : x ≤ y) (h0 : 0 ≤ σ') (hσ : σ' ≤ σ) :
    φ (y + σ') - φ y ≤ φ (x + σ) - φ x :=
  (concave_incr hφ.2 hxy h0).trans (by linarith [hφ.1 (show x + σ' ≤ x + σ by linarith)])

/-- Two sums over the same set that differ only at `b` and `v` differ by the two differences there. -/
theorem sum_two {ι : Type*} {U : Finset ι} {b v : ι} (hb : b ∈ U) (hv : v ∈ U) (hbv : b ≠ v)
    (g g' : ι → ℝ) (h : ∀ c, c ≠ b → c ≠ v → g' c = g c) :
    U.sum g' - U.sum g = (g' b - g b) + (g' v - g v) := by
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_eq_add_of_mem b v hb hv hbv fun c _ hc => by rw [h c hc.1 hc.2, sub_self]

/-! ## 5. (b) The qualified form derived: every chooser, in a triage among equals -/

/-- **(b) P5 derived from V for every chooser, in a triage among equals.** Suppose suffering is all a law changes
(`GoodsFixed`), it does not depend on the state (`Stateless`), each feasible law makes at most one being suffer
(`OneVictim`), whoever may be made to suffer has the same chance behind the veil (`VictimsEqual`), and whoever suffers
more is worse off (`SufferingFirst`). Then every justified law protects, in the qualified form. The proof: a rescue
either spares the victim at nobody's cost (Pareto), or moves less suffering from a worse-off being onto a better-off
one, which every concave chooser weakly prefers and the utilitarian strictly. -/
theorem protects_of_triage {l : C.Law} (h : C.Justified l) (hp : Triage C) : C.Protects l := by
  rw [protects_iff]
  rintro l' s b ⟨hl', hlt, -, -, hall⟩
  have hl := h.1
  have hσpos : 0 < C.suffering l s b := lt_of_le_of_lt (C.suffering_nonneg l' s b) hlt
  have hσ : ∀ s', C.suffering l s' b = C.suffering l s b := fun s' => (hp.stateless l hl s s' b).symm
  have hlz : ∀ s' c, c ≠ b → C.suffering l s' c = 0 := by
    intro s' c hc
    by_contra hne
    have hpos : 0 < C.suffering l s' c := lt_of_le_of_ne (C.suffering_nonneg l s' c) (Ne.symm hne)
    exact hc (hp.one_victim l hl s' c b hpos (by rw [hσ s']; exact hσpos))
  have hG : ∀ s' c, goods C l' s' c = goods C l s' c := fun s' c =>
    (hp.goods_fixed l hl l' hl' s' c).symm
  by_cases hv : ∃ v, v ≠ b ∧ 0 < C.suffering l' s v
  · obtain ⟨v, hvb, hvpos⟩ := hv
    have hσ' : ∀ s', C.suffering l' s' v = C.suffering l' s v := fun s' =>
      (hp.stateless l' hl' s s' v).symm
    have hl'z : ∀ s' c, c ≠ v → C.suffering l' s' c = 0 := by
      intro s' c hc
      by_contra hne
      have hpos : 0 < C.suffering l' s' c := lt_of_le_of_ne (C.suffering_nonneg l' s' c) (Ne.symm hne)
      exact hc (hp.one_victim l' hl' s' c v hpos (by rw [hσ' s']; exact hvpos))
    have hσ'lt : C.suffering l' s v < C.suffering l s b := hall v
    have hWo : ∀ s' c, c ≠ b → c ≠ v → C.welfare l' s' c = C.welfare l s' c := by
      intro s' c hcb hcv
      rw [welfare_eq_goods, welfare_eq_goods, hG, hl'z s' c hcv, hlz s' c hcb]
    have hWb : ∀ s', C.welfare l' s' b = C.welfare l s' b + C.suffering l s b := by
      intro s'
      rw [welfare_eq_goods, welfare_eq_goods, hG, hl'z s' b (Ne.symm hvb), hσ s']
      ring
    have hWv : ∀ s', C.welfare l s' v = C.welfare l' s' v + C.suffering l' s v := by
      intro s'
      rw [welfare_eq_goods, welfare_eq_goods, hG, hlz s' v hvb, hσ' s']
      ring
    have hbv : ∀ s', C.welfare l s' b < C.welfare l' s' v := fun s' =>
      hp.suffering_first l hl l' hl' s' b s' v (by rw [hσ' s', hσ s']; exact hσ'lt)
    have hch : C.chance b = C.chance v := hp.victims_equal l hl l' hl' s b v hσpos hvpos
    have hstate : ∀ φ : ℝ → ℝ, ∀ s' (U : Finset W.Being), b ∈ U → v ∈ U →
        U.sum (fun c => C.prob s' * C.chance c * φ (C.welfare l' s' c)) -
          U.sum (fun c => C.prob s' * C.chance c * φ (C.welfare l s' c)) =
        C.prob s' * C.chance b * ((φ (C.welfare l s' b + C.suffering l s b) - φ (C.welfare l s' b)) -
          (φ (C.welfare l' s' v + C.suffering l' s v) - φ (C.welfare l' s' v))) := by
      intro φ s' U hbU hvU
      rw [sum_two hbU hvU (Ne.symm hvb) _ _ fun c hcb hcv => by simp only [hWo s' c hcb hcv]]
      simp only [hWb s', hWv s', ← hch]
      ring
    have hev : ∀ᶠ T in Filter.atTop, b ∈ W.upto T ∧ v ∈ W.upto T :=
      Filter.eventually_atTop.2 ⟨max (W.gen b) (W.gen v), fun T hT =>
        ⟨W.mem_upto.2 ((le_max_left _ _).trans hT), W.mem_upto.2 ((le_max_right _ _).trans hT)⟩⟩
    refine h.2 l' hl' ⟨fun φ hφ => hev.mono fun T hT => ?_, id, chooser_id, hev.mono fun T hT => ?_⟩
    · refine Finset.sum_le_sum fun s' _ => ?_
      have e := hstate φ s' _ hT.1 hT.2
      have k : 0 ≤ C.prob s' * C.chance b * ((φ (C.welfare l s' b + C.suffering l s b) -
          φ (C.welfare l s' b)) - (φ (C.welfare l' s' v + C.suffering l' s v) - φ (C.welfare l' s' v))) :=
        mul_nonneg (Contract.weight_pos s' b).le (sub_nonneg.2 (two_point hφ (hbv s').le
          (C.suffering_nonneg l' s v) hσ'lt.le))
      linarith
    · refine Finset.sum_lt_sum_of_nonempty ⟨s, C.mem_states s⟩ fun s' _ => ?_
      have e := hstate id s' _ hT.1 hT.2
      have k : 0 < C.prob s' * C.chance b * ((id (C.welfare l s' b + C.suffering l s b) -
          id (C.welfare l s' b)) - (id (C.welfare l' s' v + C.suffering l' s v) - id (C.welfare l' s' v))) :=
        mul_pos (Contract.weight_pos s' b) (by simp only [id]; linarith)
      linarith
  · push Not at hv
    refine h.2 l' hl' (Contract.superior_of_paretoBetter ⟨fun s' c => ?_, s, b, ?_⟩)
    · rw [welfare_eq_goods, welfare_eq_goods, hG]
      by_cases hcb : c = b
      · rw [hcb, hσ s', ← hp.stateless l' hl' s s' b]
        linarith
      · have h1 : C.suffering l' s' c = 0 := by
          rw [← hp.stateless l' hl' s s' c]
          exact le_antisymm (hv c hcb) (C.suffering_nonneg _ _ _)
        rw [h1]
        linarith [C.suffering_nonneg l s' c]
    · rw [welfare_eq_goods, welfare_eq_goods, hG]
      linarith

/-- **(b) P5 ex ante derived from V for every chooser, in a triage among equals.** -/
theorem protectsExAnte_of_triage {l : C.Law} (h : C.Justified l) (hp : Triage C) : ProtectsExAnte C l :=
  (protects_iff_exAnte hp.stateless h.1).1 (protects_of_triage h hp)

/-! ## 5b. (b) The qualified form derived from a local premise (for `Lex.Joint`)

`Triage` constrains every pair of feasible laws. The derivation above uses only the justified law and the feasible
laws that would spare one of its beings some suffering; `TriageAt` asks the five conditions of those pairs alone. -/

/-- `l'` **spares** a being of `l`: `l'` is feasible, and some being suffers less under `l'` than under `l` in some
state. These are the laws P5 compares `l` with: P5 (in both forms) speaks only of them. -/
def Spares (C : Contract W) (l' l : C.Law) : Prop :=
  l' ∈ C.feasible ∧ ∃ s b, C.suffering l' s b < C.suffering l s b

/-- **The triage premise, asked locally at the law `l`.** Only `l` and the feasible laws `l'` that spare one of its
beings some suffering in some state (`Spares C l' l`) are constrained; every other feasible law is free. Exactly:
- `goods_fixed`: each such `l'` gives every being, in every state, the goods `l` gives it;
- `stateless`, `stateless_sparing`: under `l`, and under each such `l'`, each being's suffering is the same in every
  state;
- `one_victim`, `one_victim_sparing`: under `l`, and under each such `l'`, at most one being suffers in any state;
- `victims_equal`: a being that suffers under `l` and a being that suffers under such an `l'`, in the same state,
  have the same chance behind the veil;
- `suffering_first`: in any state, a being that suffers more under `l` than another being suffers under such an `l'`
  is worse off under `l` than that other being is under `l'` (in the same state; the global `SufferingFirst` also
  compares across states and across all pairs of feasible laws).
`Triage C` gives `TriageAt C l` for every feasible `l` (`Triage.triageAt`), and the converse fails (world 8,
`triageAt_weaker`). -/
structure TriageAt (C : Contract W) (l : C.Law) : Prop where
  /-- The laws that spare a being of `l` give every being, in every state, the goods `l` gives it. -/
  goods_fixed : ∀ l', Spares C l' l → ∀ s b, goods C l' s b = goods C l s b
  /-- Under `l` suffering does not depend on the state. -/
  stateless : ∀ s s' b, C.suffering l s b = C.suffering l s' b
  /-- Under the laws that spare a being of `l` suffering does not depend on the state. -/
  stateless_sparing : ∀ l', Spares C l' l → ∀ s s' b, C.suffering l' s b = C.suffering l' s' b
  /-- Under `l` at most one being suffers in any state. -/
  one_victim : ∀ s b b', 0 < C.suffering l s b → 0 < C.suffering l s b' → b = b'
  /-- Under the laws that spare a being of `l` at most one being suffers in any state. -/
  one_victim_sparing : ∀ l', Spares C l' l → ∀ s b b', 0 < C.suffering l' s b → 0 < C.suffering l' s b' → b = b'
  /-- A victim of `l` and a victim of a law that spares a being of `l`, in the same state, have the same chance. -/
  victims_equal : ∀ l', Spares C l' l → ∀ s b b', 0 < C.suffering l s b → 0 < C.suffering l' s b' →
    C.chance b = C.chance b'
  /-- In any state, whoever suffers more under `l` is worse off than whoever suffers less under a law that spares a
  being of `l`. -/
  suffering_first : ∀ l', Spares C l' l → ∀ s b c, C.suffering l' s c < C.suffering l s b →
    C.welfare l s b < C.welfare l' s c

/-- **The global triage premise gives the local one** at every feasible law. -/
theorem Triage.triageAt {l : C.Law} (hp : Triage C) (hl : l ∈ C.feasible) : TriageAt C l where
  goods_fixed l' h s b := (hp.goods_fixed l hl l' h.1 s b).symm
  stateless := hp.stateless l hl
  stateless_sparing l' h := hp.stateless l' h.1
  one_victim := hp.one_victim l hl
  one_victim_sparing l' h := hp.one_victim l' h.1
  victims_equal l' h := hp.victims_equal l hl l' h.1
  suffering_first l' h s b c := hp.suffering_first l hl l' h.1 s b s c

/-- Where a law's suffering for a being does not depend on the state, the being's expected suffering is its
suffering in any one state times the total weight of the states. -/
theorem expSuffering_of_const {l : C.Law} {b : W.Being} (h : ∀ s s', C.suffering l s b = C.suffering l s' b)
    (s : C.State) : expSuffering C l b = (∑ s' ∈ C.states, C.prob s') * C.suffering l s b := by
  rw [expSuffering, Finset.sum_mul]
  exact Finset.sum_congr rfl fun s' _ => by rw [h s' s]

/-- **Where suffering under `l` and under the laws that spare its beings is stateless, P5 ex ante at `l` is P5 state by
state at `l`** (the local form of `protects_iff_exAnte`). -/
theorem protects_iff_exAnteAt {l : C.Law} (hst : ∀ s s' b, C.suffering l s b = C.suffering l s' b)
    (hst' : ∀ l', Spares C l' l → ∀ s s' b, C.suffering l' s b = C.suffering l' s' b) :
    C.Protects l ↔ ProtectsExAnte C l := by
  have key : ∀ s, ∀ l', Spares C l' l → ∀ b b',
      (C.suffering l s b ≤ C.suffering l' s b' ↔ expSuffering C l b ≤ expSuffering C l' b') := by
    intro s l' hl' b b'
    have hP : 0 < ∑ s' ∈ C.states, C.prob s' := Finset.sum_pos (fun s' _ => C.prob_pos s') ⟨s, C.mem_states s⟩
    rw [expSuffering_of_const (hst · · b) s, expSuffering_of_const (hst' l' hl' · · b') s]
    exact (mul_le_mul_iff_of_pos_left hP).symm
  constructor
  · intro h s b l' hl' hlt
    rcases h s b l' hl' hlt with hc | he | ⟨b', hb'⟩
    · exact Or.inl hc
    · exact Or.inr (Or.inl he)
    · exact Or.inr (Or.inr ⟨b', (key s l' ⟨hl', s, b, hlt⟩ b b').1 hb'⟩)
  · intro h s b l' hl' hlt
    rcases h s b l' hl' hlt with hc | he | ⟨b', hb'⟩
    · exact Or.inl hc
    · exact Or.inr (Or.inl he)
    · exact Or.inr (Or.inr ⟨b', (key s l' ⟨hl', s, b, hlt⟩ b b').2 hb'⟩)

/-- **(b) P5 derived from V for every chooser, under the local triage premise.** If `l` is justified and the
triage premise holds at `l` (`TriageAt C l`: only `l` and the feasible laws that would spare one of its beings some
suffering are constrained), `l` protects, in the qualified form. The proof is `protects_of_triage`'s, which uses only
those pairs: a rescue either spares the victim at nobody's cost (Pareto), or moves less suffering from a worse-off
being onto a better-off one of the same chance, which every concave chooser weakly prefers and the utilitarian
strictly. -/
theorem protects_of_triageAt {l : C.Law} (h : C.Justified l) (hp : TriageAt C l) : C.Protects l := by
  rw [protects_iff]
  rintro l' s b ⟨hl', hlt, -, -, hall⟩
  have hsp : Spares C l' l := ⟨hl', s, b, hlt⟩
  have hσpos : 0 < C.suffering l s b := lt_of_le_of_lt (C.suffering_nonneg l' s b) hlt
  have hσ : ∀ s', C.suffering l s' b = C.suffering l s b := fun s' => (hp.stateless s s' b).symm
  have hlz : ∀ s' c, c ≠ b → C.suffering l s' c = 0 := by
    intro s' c hc
    by_contra hne
    have hpos : 0 < C.suffering l s' c := lt_of_le_of_ne (C.suffering_nonneg l s' c) (Ne.symm hne)
    exact hc (hp.one_victim s' c b hpos (by rw [hσ s']; exact hσpos))
  have hG : ∀ s' c, goods C l' s' c = goods C l s' c := hp.goods_fixed l' hsp
  by_cases hv : ∃ v, v ≠ b ∧ 0 < C.suffering l' s v
  · obtain ⟨v, hvb, hvpos⟩ := hv
    have hσ' : ∀ s', C.suffering l' s' v = C.suffering l' s v := fun s' =>
      (hp.stateless_sparing l' hsp s s' v).symm
    have hl'z : ∀ s' c, c ≠ v → C.suffering l' s' c = 0 := by
      intro s' c hc
      by_contra hne
      have hpos : 0 < C.suffering l' s' c := lt_of_le_of_ne (C.suffering_nonneg l' s' c) (Ne.symm hne)
      exact hc (hp.one_victim_sparing l' hsp s' c v hpos (by rw [hσ' s']; exact hvpos))
    have hσ'lt : C.suffering l' s v < C.suffering l s b := hall v
    have hWo : ∀ s' c, c ≠ b → c ≠ v → C.welfare l' s' c = C.welfare l s' c := by
      intro s' c hcb hcv
      rw [welfare_eq_goods, welfare_eq_goods, hG, hl'z s' c hcv, hlz s' c hcb]
    have hWb : ∀ s', C.welfare l' s' b = C.welfare l s' b + C.suffering l s b := by
      intro s'
      rw [welfare_eq_goods, welfare_eq_goods, hG, hl'z s' b (Ne.symm hvb), hσ s']
      ring
    have hWv : ∀ s', C.welfare l s' v = C.welfare l' s' v + C.suffering l' s v := by
      intro s'
      rw [welfare_eq_goods, welfare_eq_goods, hG, hlz s' v hvb, hσ' s']
      ring
    have hbv : ∀ s', C.welfare l s' b < C.welfare l' s' v := fun s' =>
      hp.suffering_first l' hsp s' b v (by rw [hσ' s', hσ s']; exact hσ'lt)
    have hch : C.chance b = C.chance v := hp.victims_equal l' hsp s b v hσpos hvpos
    have hstate : ∀ φ : ℝ → ℝ, ∀ s' (U : Finset W.Being), b ∈ U → v ∈ U →
        U.sum (fun c => C.prob s' * C.chance c * φ (C.welfare l' s' c)) -
          U.sum (fun c => C.prob s' * C.chance c * φ (C.welfare l s' c)) =
        C.prob s' * C.chance b * ((φ (C.welfare l s' b + C.suffering l s b) - φ (C.welfare l s' b)) -
          (φ (C.welfare l' s' v + C.suffering l' s v) - φ (C.welfare l' s' v))) := by
      intro φ s' U hbU hvU
      rw [sum_two hbU hvU (Ne.symm hvb) _ _ fun c hcb hcv => by simp only [hWo s' c hcb hcv]]
      simp only [hWb s', hWv s', ← hch]
      ring
    have hev : ∀ᶠ T in Filter.atTop, b ∈ W.upto T ∧ v ∈ W.upto T :=
      Filter.eventually_atTop.2 ⟨max (W.gen b) (W.gen v), fun T hT =>
        ⟨W.mem_upto.2 ((le_max_left _ _).trans hT), W.mem_upto.2 ((le_max_right _ _).trans hT)⟩⟩
    refine h.2 l' hl' ⟨fun φ hφ => hev.mono fun T hT => ?_, id, chooser_id, hev.mono fun T hT => ?_⟩
    · refine Finset.sum_le_sum fun s' _ => ?_
      have e := hstate φ s' _ hT.1 hT.2
      have k : 0 ≤ C.prob s' * C.chance b * ((φ (C.welfare l s' b + C.suffering l s b) -
          φ (C.welfare l s' b)) - (φ (C.welfare l' s' v + C.suffering l' s v) - φ (C.welfare l' s' v))) :=
        mul_nonneg (Contract.weight_pos s' b).le (sub_nonneg.2 (two_point hφ (hbv s').le
          (C.suffering_nonneg l' s v) hσ'lt.le))
      linarith
    · refine Finset.sum_lt_sum_of_nonempty ⟨s, C.mem_states s⟩ fun s' _ => ?_
      have e := hstate id s' _ hT.1 hT.2
      have k : 0 < C.prob s' * C.chance b * ((id (C.welfare l s' b + C.suffering l s b) -
          id (C.welfare l s' b)) - (id (C.welfare l' s' v + C.suffering l' s v) - id (C.welfare l' s' v))) :=
        mul_pos (Contract.weight_pos s' b) (by simp only [id]; linarith)
      linarith
  · push Not at hv
    refine h.2 l' hl' (Contract.superior_of_paretoBetter ⟨fun s' c => ?_, s, b, ?_⟩)
    · rw [welfare_eq_goods, welfare_eq_goods, hG]
      by_cases hcb : c = b
      · rw [hcb, hσ s', ← hp.stateless_sparing l' hsp s s' b]
        linarith
      · have h1 : C.suffering l' s' c = 0 := by
          rw [← hp.stateless_sparing l' hsp s s' c]
          exact le_antisymm (hv c hcb) (C.suffering_nonneg _ _ _)
        rw [h1]
        linarith [C.suffering_nonneg l s' c]
    · rw [welfare_eq_goods, welfare_eq_goods, hG]
      linarith

/-- **(b) P5 ex ante derived from V for every chooser, under the local triage premise.** -/
theorem protectsExAnte_of_triageAt {l : C.Law} (h : C.Justified l) (hp : TriageAt C l) : ProtectsExAnte C l :=
  (protects_iff_exAnteAt hp.stateless hp.stateless_sparing).1 (protects_of_triageAt h hp)

/-! ## 6. (b) The qualified form derived: maximin choosers -/

/-- `l` is what **maximin choosers** pick: it is feasible and guarantees every floor that any feasible law
guarantees (it maximizes the welfare of the worst-off position). -/
def MaxFloor (C : Contract W) (l : C.Law) : Prop :=
  l ∈ C.feasible ∧ ∀ l' ∈ C.feasible, ∀ m : ℝ, (∀ s c, m ≤ C.welfare l' s c) → ∀ s c, m ≤ C.welfare l s c

/-- A law that no threshold chooser `min · m` (the concave choosers that tend to maximin) strictly prefers any
feasible law to has a maximal floor. -/
theorem maxFloor_of_threshold {l : C.Law} (hl : l ∈ C.feasible)
    (h : ∀ l' ∈ C.feasible, ∀ m : ℝ,
      ¬ ∀ᶠ T in Filter.atTop, C.value T (fun x => min x m) l < C.value T (fun x => min x m) l') :
    MaxFloor C l := by
  refine ⟨hl, fun l' hl' m hm s c => ?_⟩
  by_contra hlt
  push Not at hlt
  exact h l' hl' m (Filter.eventually_atTop.2 ⟨W.gen c, fun T hT => value_min_lt hm hlt hT⟩)

/-- **(b) P5 derived for maximin choosers.** Where suffering comes first (`SufferingFirst`), does not depend on the
state (`Stateless`), and every feasible law has a worst-off position, a law with a maximal floor protects: a rescue
would lift every position above the sufferer, and so the floor. No premise on standing, goods or the number of
victims is needed. Maximin only: utilitarian choosers disagree (worlds 4 and 5). -/
theorem maxFloor_protects {l : C.Law} (h : MaxFloor C l) (hsf : SufferingFirst C) (hfa : FloorAttained C)
    (hst : Stateless C) : C.Protects l := by
  rw [protects_iff]
  rintro l' s b ⟨hl', -, -, -, hall⟩
  obtain ⟨s₀, c₀, hmin⟩ := hfa l' hl'
  have h1 := h.2 l' hl' (C.welfare l' s₀ c₀) hmin s b
  have h2 := hsf l h.1 l' hl' s b s₀ c₀ (by rw [← hst l' hl' s s₀ c₀]; exact hall c₀)
  linarith

/-- **(b) P5 ex ante derived for maximin choosers**, under the same premises. -/
theorem maxFloor_protectsExAnte {l : C.Law} (h : MaxFloor C l) (hsf : SufferingFirst C) (hfa : FloorAttained C)
    (hst : Stateless C) : ProtectsExAnte C l :=
  (protects_iff_exAnte hst h.1).1 (maxFloor_protects h hsf hfa hst)

/-! ## 7. (d) The priority rule: existence and compatibility

A law justified by the veil that satisfies a rule is justified within the laws that satisfy it: that is the core's
`Contract.justifiedWithin_of_justified`. -/

/-- **The least-dominated law.** On a finite nonempty set of laws, for any measure `f` of what a law imposes on each
position, some law `l` in the set imposes on every position no more than every law of the set imposes on some
position. (`l ≼ l'` when every position under `l` is matched by one under `l'` at least as high is a total preorder,
so a finite set has a least element.) No bound on the positions is needed: there may be infinitely many. -/
theorem exists_least_dominated {L P : Type*} (F : Set L) (hfin : F.Finite) (hne : F.Nonempty) (f : L → P → ℝ) :
    ∃ l ∈ F, ∀ l' ∈ F, ∀ p, ∃ p', f l p ≤ f l' p' := by
  let le : L → L → Prop := fun a b => ∀ p, ∃ p', f a p ≤ f b p'
  have total : ∀ a b, le a b ∨ le b a := by
    intro a b
    by_contra h
    simp only [le, not_or, not_forall, not_exists, not_le] at h
    obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := h
    linarith [hp q, hq p]
  have tr : ∀ a b c, le a b → le b c → le a c := by
    intro a b c hab hbc p
    obtain ⟨p', hp'⟩ := hab p
    obtain ⟨p'', hp''⟩ := hbc p'
    exact ⟨p'', hp'.trans hp''⟩
  obtain ⟨m, hm, -, hmin⟩ := exists_maximal_above (fun a b => le a b ∧ ¬ le b a)
    (fun a h => h.2 h.1) (fun a b c hab hbc => ⟨tr a b c hab.1 hbc.1, fun hca => hab.2 (tr b c a hbc.1 hca)⟩)
    hfin hne.some_mem
  refine ⟨m, hm, fun l' hl' => ?_⟩
  rcases total m l' with h | h
  · exact h
  · by_contra hn
    exact hmin l' hl' ⟨h, hn⟩

/-- **(d) P5 ex ante can always be met.** With finitely many feasible laws, at least one, some feasible law protects
in the ex ante form: a law whose greatest expected suffering is least (in the sense of `exists_least_dominated`). No
other premise is needed, not even finitely many beings. -/
theorem exists_protectsExAnte (hfin : C.feasible.Finite) (hne : C.feasible.Nonempty) :
    ∃ l ∈ C.feasible, ProtectsExAnte C l := by
  obtain ⟨l, hl, h⟩ := exists_least_dominated C.feasible hfin hne (expSuffering C)
  exact ⟨l, hl, fun _ b l' hl' _ => Or.inr (Or.inr (h l' hl' b))⟩

/-- **(d) P5 ex ante as a priority rule never leaves the contract without a law.** With finitely many feasible
laws, at least one, a law justified within the laws that protect ex ante exists. -/
theorem exists_justifiedWithin_protectsExAnte (hfin : C.feasible.Finite) (hne : C.feasible.Nonempty) :
    ∃ l, C.JustifiedWithin {l | ProtectsExAnte C l} l :=
  let ⟨l, hl, hp⟩ := exists_protectsExAnte hfin hne
  exists_justifiedWithin_of_finite _ hfin ⟨l, hp, hl⟩

/-- With finitely many feasible laws, each with a worst-off position, some feasible law has a maximal floor. -/
theorem exists_maxFloor (hfin : C.feasible.Finite) (hne : C.feasible.Nonempty) (hfa : FloorAttained C) :
    ∃ l, MaxFloor C l := by
  classical
  choose fs fb hf using hfa
  let F : C.Law → ℝ := fun l => if h : l ∈ C.feasible then C.welfare l (fs l h) (fb l h) else 0
  obtain ⟨l, hl, hmax⟩ := Set.exists_max_image C.feasible F hfin hne
  refine ⟨l, hl, fun l' hl' m hm s c => ?_⟩
  have h1 := hmax l' hl'
  simp only [F, hl, hl', ↓reduceDIte] at h1
  linarith [hm (fs l' hl') (fb l' hl'), hf l hl s c]

/-- **(d) Compatibility where suffering comes first, every chooser.** With finitely many feasible laws, each with a
worst-off position, and suffering first and stateless, some law is both justified by the veil and protecting. A law
with a maximal floor that no other such law beats is justified, since a law with a lower floor is vetoed by a
threshold chooser; and it protects by `maxFloor_protects`. So in such worlds P5 can be met by choosing among the
laws the veil justifies: a tie-break below the veil would suffice, and the veil and P5 do not conflict. -/
theorem exists_justified_protects (hfin : C.feasible.Finite) (hne : C.feasible.Nonempty)
    (hsf : SufferingFirst C) (hfa : FloorAttained C) (hst : Stateless C) :
    ∃ l, C.Justified l ∧ C.Protects l ∧ ProtectsExAnte C l := by
  obtain ⟨l₀, hl₀⟩ := exists_maxFloor hfin hne hfa
  obtain ⟨l, hl, hS, hbest⟩ := exists_justifiedWithin_of_finite {l | MaxFloor C l} hfin ⟨l₀, hl₀, hl₀.1⟩
  refine ⟨l, ⟨hl, fun l'' hl'' hsup => ?_⟩, maxFloor_protects hS hsf hfa hst,
    maxFloor_protectsExAnte hS hsf hfa hst⟩
  by_cases h'' : MaxFloor C l''
  · exact hbest l'' hl'' h'' hsup
  · unfold MaxFloor at h''
    push Not at h''
    obtain ⟨l₁, hl₁, m, hm, s, c, hlt⟩ := h'' hl''
    exact not_superior_of_floor (fun s' c' => hS.2 l₁ hl₁ m hm s' c') hlt hsup

/-! ## 8. (e) Animals -/

/-- Animals never consent: only parties to the contract can, and animals are not parties (W4). -/
theorem animal_not_consents {l : C.Law} {s : C.State} {b : W.Being} (hb : W.kind b = .animal) :
    ¬ C.consents l s b :=
  fun h => W.animal_not_party b hb (C.consents_party l s b h)

/-- **(e) P5 for an animal.** An animal may be made to suffer only for its own greater good (ex ante) or to spare
some being at least equal suffering; the consent clause never applies. -/
theorem protects_animal {l : C.Law} (h : C.Protects l) {s : C.State} {b : W.Being} (hb : W.kind b = .animal)
    {l' : C.Law} (hl' : l' ∈ C.feasible) (hlt : C.suffering l' s b < C.suffering l s b) :
    C.expWelfare l' b ≤ C.expWelfare l b ∨ ∃ b', C.suffering l s b ≤ C.suffering l' s b' :=
  (h s b l' hl' hlt).resolve_left (animal_not_consents hb)

/-- **(e) P5 ex ante for an animal:** the same, with the third clause judged ex ante. -/
theorem protectsExAnte_animal {l : C.Law} (h : ProtectsExAnte C l) {s : C.State} {b : W.Being}
    (hb : W.kind b = .animal) {l' : C.Law} (hl' : l' ∈ C.feasible) (hlt : C.suffering l' s b < C.suffering l s b) :
    C.expWelfare l' b ≤ C.expWelfare l b ∨ ∃ b', expSuffering C l b ≤ expSuffering C l' b' :=
  (h s b l' hl' hlt).resolve_left (animal_not_consents hb)

/-! ## 9. Small worlds: independence, the need for each premise, consistency

Every world below meets every axiom of `Lex.Axioms` (it is a `Contract`). Its beings are two AI bystanders in
cyberspace, which act (one of them is the bad actor in each of two states), feel nothing and get nothing, and the
beings of interest `B`. Every law is feasible; welfare is goods less suffering; nobody consents. -/

/-- The data of a small world: the kinds of the beings of interest, the laws (all feasible), the goods and the
suffering each law gives each of them in each of the two states, an animal's chance behind the veil (a person's is
1), and a bound on a state's goods. -/
structure Spec (B : Type) [Fintype B] where
  kind : B → Kind
  Law : Type
  goods : Law → Fin 2 → B → ℝ
  suffering : Law → Fin 2 → B → ℝ
  animalChance : ℝ
  cap : ℝ
  goods_nonneg : ∀ l s x, 0 ≤ goods l s x
  suffering_nonneg : ∀ l s x, 0 ≤ suffering l s x
  animalChance_pos : 0 < animalChance
  animalChance_lt : animalChance < 1
  budget : ∀ l s, ∑ x, goods l s x ≤ cap

variable {B : Type} [Fintype B]

/-- Kinds in a small world: the bystanders are AIs. -/
def kindX (κ : B → Kind) : Fin 2 ⊕ B → Kind
  | .inl _ => .ai
  | .inr x => κ x

/-- AIs live in cyberspace, every other kind in a body. -/
def substrateOf : Kind → Substrate
  | .ai => .cyber
  | _ => .body

/-- The state in which an actor is bad: bystander `i` in state `i`, every other actor in state 0. -/
def sideX : Fin 2 ⊕ B → Fin 2
  | .inl i => i
  | .inr _ => 0

/-- A quantity of the beings of interest, extended by 0 to the bystanders. -/
def extX {L : Type} (f : L → Fin 2 → B → ℝ) (l : L) (s : Fin 2) : Fin 2 ⊕ B → ℝ
  | .inl _ => 0
  | .inr x => f l s x

/-- Chances behind the veil: 1 for persons, `α` for animals. -/
def chanceX (κ : B → Kind) (α : ℝ) : Fin 2 ⊕ B → ℝ
  | .inl _ => 1
  | .inr x => if κ x = .animal then α else 1

omit [Fintype B] in
/-- Bystanders get 0. -/
@[simp] theorem extX_inl {L : Type} (f : L → Fin 2 → B → ℝ) (l : L) (s i : Fin 2) :
    extX f l s (Sum.inl i : Fin 2 ⊕ B) = 0 := rfl
omit [Fintype B] in
/-- The beings of interest get what the `Spec` gives them. -/
@[simp] theorem extX_inr {L : Type} (f : L → Fin 2 → B → ℝ) (l : L) (s : Fin 2) (x : B) :
    extX f l s (Sum.inr x : Fin 2 ⊕ B) = f l s x := rfl
omit [Fintype B] in
/-- Bystanders have chance 1. -/
@[simp] theorem chanceX_inl (κ : B → Kind) (α : ℝ) (i : Fin 2) : chanceX κ α (Sum.inl i : Fin 2 ⊕ B) = 1 := rfl
omit [Fintype B] in
/-- A being of interest has chance 1, or `α` if an animal. -/
@[simp] theorem chanceX_inr (κ : B → Kind) (α : ℝ) (x : B) :
    chanceX κ α (Sum.inr x : Fin 2 ⊕ B) = if κ x = .animal then α else 1 := rfl

/-- In `Fin 2`, adding 1 changes the value. -/
theorem fin2_ne_succ : ∀ i : Fin 2, i ≠ i + 1 := by decide

/-- Every element of `Fin 2` is 0 or 1. -/
theorem fin2_cases : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide

/-- The world of a small world: all beings on Earth, of the present generation, each its own lineage. -/
abbrev world (κ : B → Kind) : World where
  Being := Fin 2 ⊕ B
  Entity := Unit
  kind := kindX κ
  substrate b := substrateOf (kindX κ b)
  place _ := .earth
  gen _ := 0
  sentient b := b.isRight = true
  party b := kindX κ b ≠ .animal
  actor b := kindX κ b ≠ .animal
  members _ := Set.univ
  Right := Unit
  capable _ _ := True
  Liberty := Unit
  Lineage := Fin 2 ⊕ B
  lineage b := b
  lives b := by
    show (kindX κ b).Lives (substrateOf (kindX κ b))
    cases kindX κ b <;> simp [substrateOf, Kind.Lives]
  entity_backed _ := ⟨.inl 0, trivial⟩
  animal_sentient b hb := by
    cases b with
    | inl i => simp [kindX] at hb
    | inr x => rfl
  animal_not_party _ hb h := h hb
  earth_now _ _ := rfl
  finite_upto _ := Set.toFinite _
  lineage_kind b b' h := by rw [show b = b' from h]
  finite_lineage _ := Set.toFinite _
  lineage_single b b' h _ := h

/-- The contract of a small world. -/
noncomputable abbrev contract (S : Spec B) : Contract (world S.kind) where
  Law := S.Law
  feasible := Set.univ
  State := Fin 2
  states := Finset.univ
  mem_states := Finset.mem_univ
  prob _ := 1
  prob_pos _ := one_pos
  bad s b := kindX S.kind b ≠ .animal ∧ sideX b = s
  bad_actor _ _ h := h.1
  some_bad s := ⟨.inl s, by simp [kindX], rfl⟩
  some_good s := ⟨.inl (s + 1), by simp [kindX], fun h => fin2_ne_succ s h.2.symm⟩
  bad_possible b hb := ⟨⟨sideX b, hb, rfl⟩, ⟨sideX b + 1, fun h => fin2_ne_succ _ h.2⟩⟩
  bad_chance_eq b b' hb hb' := by
    have hb : kindX S.kind b ≠ .animal := hb
    have hb' : kindX S.kind b' ≠ .animal := hb'
    simp only [Finset.sum_filter, Fin.sum_univ_two]
    rcases fin2_cases (sideX b) with h | h <;> rcases fin2_cases (sideX b') with h' | h' <;>
      simp [h, h', hb, hb']
  chance := chanceX S.kind S.animalChance
  chance_pos b := by
    cases b with
    | inl _ => exact one_pos
    | inr x =>
      show 0 < (if S.kind x = .animal then S.animalChance else 1)
      split_ifs
      · exact S.animalChance_pos
      · exact one_pos
  standing := chanceX S.kind S.animalChance
  standing_split L := by simp
  copies_equal b b' h := by rw [show b = b' from h]
  persons_equal b b' hb hb' := by
    cases b <;> cases b' <;> simp_all [chanceX, kindX]
  animal_lower b b' hb hb' := by
    cases b <;> cases b' <;> simp_all [chanceX, kindX]
    exact S.animalChance_lt
  welfare l s b := extX S.goods l s b + 0 - extX S.suffering l s b
  suffering l s b := extX S.suffering l s b
  share l s b := extX S.goods l s b
  good _ x e := x + e
  env _ _ _ _ := 0
  use _ _ _ _ := S.cap
  regen _ x := x + S.cap
  suffering_nonneg l s b := by cases b <;> simp [extX, S.suffering_nonneg]
  suffering_sentient l s b hb := by
    cases b with
    | inl _ => rfl
    | inr x => exact absurd rfl hb
  consents _ _ _ := False
  consents_party _ _ _ h := h.elim
  welfare_eq _ _ _ := rfl
  good_mono_share _ _ _ _ h := by simpa using h
  good_mono_env _ _ _ _ h := by simpa using h
  use_nonneg l s _ _ := (Finset.sum_nonneg fun x _ => S.goods_nonneg l s x).trans (S.budget l s)
  env_nonneg _ _ _ _ := le_rfl
  env_step _ _ _ _ := by simp
  regen_mono _ _ _ h := by simpa using h
  share_nonneg l s b := by cases b <;> simp [extX, S.goods_nonneg]
  budget l s _ _ g _ := by
    calc ∑ b ∈ g, extX S.goods l s b ≤ ∑ b, extX S.goods l s b :=
          Finset.sum_le_univ_sum_of_nonneg fun b => by cases b <;> simp [extX, S.goods_nonneg]
      _ = ∑ x, S.goods l s x := by simp [Fintype.sum_sum_type, extX]
      _ ≤ S.cap := S.budget l s
  Action := Unit
  act _ _ _ := ()
  payoffIf l s b _ := extX S.goods l s b + 0 - extX S.suffering l s b
  malice _ _ _ := 0
  malice_nonneg _ _ _ := le_rfl
  malice_good _ _ _ _ := rfl
  payoff_act _ _ _ := (add_zero _).symm
  selfish _ _ := True
  self_interest _ _ _ _ _ _ := le_rfl
  mostly_selfish _ _ := by norm_num [Finset.sum_filter, Fin.sum_univ_two]
  holds _ _ _ := True
  free _ _ _ := True
  Measure := Empty
  inForce _ _ := False
  without l _ := l
  without_feasible _ _ _ _ := Set.mem_univ _
  Office := Unit
  Act := Empty
  coercive _ := False
  checks _ _ _ := True
  needs _ _ := ∅
  power _ _ _ _ := 0
  power_nonneg _ _ _ _ := le_rfl
  power_total _ _ _ _ := by simp
  Level := Unit
  Task := Empty
  smaller _ _ := False
  scope _ := Set.univ
  affected _ := ∅
  able _ _ := True
  assigned _ _ := ()
  smaller_scope _ _ h := h.elim
  smaller_irrefl _ h := h
  able_scope _ _ _ := Set.empty_subset _

section Facts

variable (S : Spec B)

/-- Every being is of the present generation, so every horizon holds them all. -/
theorem upto_univ (T : ℕ) : (world S.kind).upto T = Finset.univ := by
  ext b
  simp only [Finset.mem_univ, iff_true]
  exact (World.mem_upto (world S.kind)).2 (Nat.zero_le T)

/-- The states of a small world are both states. -/
@[simp] theorem states_eq : (contract S).states = (Finset.univ : Finset (Fin 2)) := rfl
/-- Each state has weight 1. -/
@[simp] theorem prob_eq (s : Fin 2) : (contract S).prob s = 1 := rfl
/-- Bystanders do not suffer. -/
@[simp] theorem suffering_inl (l : S.Law) (s i : Fin 2) : (contract S).suffering l s (Sum.inl i) = 0 := rfl
/-- The suffering of a being of interest is the `Spec`'s. -/
@[simp] theorem suffering_inr (l : S.Law) (s : Fin 2) (x : B) :
    (contract S).suffering l s (Sum.inr x) = S.suffering l s x := rfl
/-- Bystanders have welfare 0. -/
@[simp] theorem welfare_inl (l : S.Law) (s i : Fin 2) : (contract S).welfare l s (Sum.inl i) = 0 := by
  show (0 : ℝ) + 0 - 0 = 0
  ring
/-- A being of interest's welfare is its goods less its suffering. -/
@[simp] theorem welfare_inr (l : S.Law) (s : Fin 2) (x : B) :
    (contract S).welfare l s (Sum.inr x) = S.goods l s x - S.suffering l s x := by
  show S.goods l s x + 0 - S.suffering l s x = _
  ring
/-- Bystanders have no goods. -/
@[simp] theorem goods_inl (l : S.Law) (s i : Fin 2) : goods (contract S) l s (Sum.inl i) = 0 := by
  show (0 : ℝ) + 0 = 0
  ring
/-- A being of interest's goods are the `Spec`'s. -/
@[simp] theorem goods_inr (l : S.Law) (s : Fin 2) (x : B) : goods (contract S) l s (Sum.inr x) = S.goods l s x := by
  show S.goods l s x + 0 = _
  ring
/-- Bystanders have chance 1. -/
@[simp] theorem chance_inl (i : Fin 2) : (contract S).chance (Sum.inl i) = 1 := rfl
/-- A being of interest has chance 1, or `α` if an animal. -/
@[simp] theorem chance_inr (x : B) :
    (contract S).chance (Sum.inr x) = if S.kind x = .animal then S.animalChance else 1 := rfl
/-- Nobody consents. -/
@[simp] theorem consents_iff (l : S.Law) (s : Fin 2) (b : Fin 2 ⊕ B) : (contract S).consents l s b ↔ False :=
  Iff.rfl

/-- What a chooser `φ` makes of a law over both states and the beings of interest (the bystanders add the same to
every law). -/
noncomputable def val (φ : ℝ → ℝ) (l : S.Law) : ℝ :=
  ∑ s : Fin 2, ∑ x : B, (if S.kind x = .animal then S.animalChance else 1) * φ (S.goods l s x - S.suffering l s x)

/-- The veil's value of a law over any horizon: the bystanders' part plus `val`. -/
theorem value_eq (T : ℕ) (φ : ℝ → ℝ) (l : S.Law) : (contract S).value T φ l = 4 * φ 0 + val S φ l := by
  simp only [Contract.value, upto_univ, Fintype.sum_sum_type, val, Fin.sum_univ_two, extX_inl, extX_inr,
    chanceX_inl, chanceX_inr, sub_self, add_zero, one_mul]
  ring

/-- If a chooser's `val` is higher for `l`, `l'` is not superior to `l`. -/
theorem not_superior_of_val {l l' : S.Law} {φ : ℝ → ℝ} (hφ : Chooser φ) (h : val S φ l' < val S φ l) :
    ¬ (contract S).Superior l' l :=
  not_superior_of_lt hφ (Filter.Eventually.of_forall fun T => by rw [value_eq, value_eq]; linarith)

/-- If every chooser's `val` is at least as high for `l`, and one chooser's higher, `l` is superior to `l'`. -/
theorem superior_of_val {l l' : S.Law} (h : ∀ φ, Chooser φ → val S φ l' ≤ val S φ l) {φ : ℝ → ℝ}
    (hφ : Chooser φ) (hlt : val S φ l' < val S φ l) : (contract S).Superior l l' :=
  ⟨fun ψ hψ => Filter.Eventually.of_forall fun T => by rw [value_eq, value_eq]; linarith [h ψ hψ],
    φ, hφ, Filter.Eventually.of_forall fun T => by rw [value_eq, value_eq]; linarith⟩

/-- A law is justified in a two-law small world when some chooser strictly prefers it to the other law. -/
theorem justified_of_val (l : S.Law) (hL : ∀ l' : S.Law, l' ≠ l → ∃ φ, Chooser φ ∧ val S φ l' < val S φ l) :
    (contract S).Justified l := by
  refine ⟨Set.mem_univ _, fun l' _ hsup => ?_⟩
  by_cases h : l' = l
  · subst h
    exact superior_irrefl (C := contract S) l' hsup
  · obtain ⟨φ, hφ, hlt⟩ := hL l' h
    exact not_superior_of_val S hφ hlt hsup

/-- A being's expected welfare is the sum over both states. -/
@[simp] theorem expWelfare_inr (l : S.Law) (x : B) :
    (contract S).expWelfare l (Sum.inr x) = ∑ t : Fin 2, (S.goods l t x - S.suffering l t x) := by
  simp [Contract.expWelfare]

/-- A being's expected suffering is the sum over both states. -/
@[simp] theorem expSuffering_inr (l : S.Law) (x : B) :
    expSuffering (contract S) l (Sum.inr x) = ∑ t : Fin 2, S.suffering l t x := by
  simp [expSuffering]

/-- Bystanders have no expected suffering. -/
@[simp] theorem expSuffering_inl (l : S.Law) (i : Fin 2) : expSuffering (contract S) l (Sum.inl i) = 0 := by
  simp [expSuffering]

/-- **A rescue breaks P5.** If `l'` spares the being `x` some suffering in state `s`, `x` is better off under `l'`
ex ante, and nobody suffers under `l'` in `s` as much, `l` violates P5 (the state-by-state form). -/
theorem not_protects {l l' : S.Law} {s : Fin 2} {x : B} (hlt : S.suffering l' s x < S.suffering l s x)
    (he : ∑ t : Fin 2, (S.goods l t x - S.suffering l t x) < ∑ t : Fin 2, (S.goods l' t x - S.suffering l' t x))
    (hall : ∀ y, S.suffering l' s y < S.suffering l s x) : ¬ (contract S).Protects l := by
  intro h
  rcases h s (Sum.inr x) l' (Set.mem_univ _) hlt with hc | hw | ⟨b', hb'⟩
  · exact hc
  · rw [expWelfare_inr, expWelfare_inr] at hw
    linarith
  · rcases b' with i | y
    · rw [suffering_inl, suffering_inr] at hb'
      linarith [S.suffering_nonneg l' s x]
    · rw [suffering_inr, suffering_inr] at hb'
      linarith [hall y]

/-- **An ex ante rescue breaks P5 ex ante.** As `not_protects`, with every being's expected suffering under `l'`
below `x`'s under `l`. -/
theorem not_protectsExAnte {l l' : S.Law} {s : Fin 2} {x : B} (hlt : S.suffering l' s x < S.suffering l s x)
    (he : ∑ t : Fin 2, (S.goods l t x - S.suffering l t x) < ∑ t : Fin 2, (S.goods l' t x - S.suffering l' t x))
    (hall : ∀ y, ∑ t : Fin 2, S.suffering l' t y < ∑ t : Fin 2, S.suffering l t x) :
    ¬ ProtectsExAnte (contract S) l := by
  intro h
  rcases h s (Sum.inr x) l' (Set.mem_univ _) hlt with hc | hw | ⟨b', hb'⟩
  · exact hc
  · rw [expWelfare_inr, expWelfare_inr] at hw
    linarith
  · rcases b' with i | y
    · rw [expSuffering_inl, expSuffering_inr] at hb'
      have := Finset.single_le_sum (fun t _ => S.suffering_nonneg l t x) (Finset.mem_univ s)
      linarith [S.suffering_nonneg l' s x]
    · rw [expSuffering_inr, expSuffering_inr] at hb'
      linarith [hall y]

/-- Suffering is stateless in a small world when the `Spec`'s is. -/
theorem stateless_of (h : ∀ l s s' x, S.suffering l s x = S.suffering l s' x) : Stateless (contract S) := by
  intro l _ s s' b
  cases b with
  | inl _ => rfl
  | inr x => exact h l s s' x

/-- Goods are fixed in a small world when the `Spec`'s are. -/
theorem goodsFixed_of (h : ∀ l l' s x, S.goods l s x = S.goods l' s x) : GoodsFixed (contract S) := by
  intro l _ l' _ s b
  cases b with
  | inl _ => simp
  | inr x => simp [h l l' s x]

/-- One victim at a time in a small world when the `Spec` has one (bystanders never suffer). -/
theorem oneVictim_of (h : ∀ l s x y, 0 < S.suffering l s x → 0 < S.suffering l s y → x = y) :
    OneVictim (contract S) := by
  intro l _ s b b' hb hb'
  cases b with
  | inl _ => simp at hb
  | inr x =>
    cases b' with
    | inl _ => simp at hb'
    | inr y => rw [h l s x y (by simpa using hb) (by simpa using hb')]

/-- In a small world of persons every being has chance 1, so victims are equal. -/
theorem victimsEqual_of_persons (h : ∀ x, S.kind x ≠ .animal) : VictimsEqual (contract S) := by
  intro l _ l' _ s b b' _ _
  cases b <;> cases b' <;> simp [h]

/-- Suffering comes first in a small world when the `Spec`'s beings meet it among themselves and every sufferer is
worse off than the bystanders. -/
theorem sufferingFirst_of
    (h1 : ∀ l l' s x s' y, S.suffering l' s' y < S.suffering l s x →
      S.goods l s x - S.suffering l s x < S.goods l' s' y - S.suffering l' s' y)
    (h2 : ∀ l s x, 0 < S.suffering l s x → S.goods l s x - S.suffering l s x < 0) :
    SufferingFirst (contract S) := by
  intro l _ l' _ s b s' c hlt
  cases b with
  | inl _ =>
    rw [suffering_inl] at hlt
    exact absurd hlt (not_lt.2 ((contract S).suffering_nonneg _ _ _))
  | inr x =>
    cases c with
    | inl _ =>
      rw [suffering_inl, suffering_inr] at hlt
      rw [welfare_inl, welfare_inr]
      exact h2 l s x hlt
    | inr y =>
      rw [suffering_inr, suffering_inr] at hlt
      rw [welfare_inr, welfare_inr]
      exact h1 l l' s x s' y hlt

/-- Where the `Spec` gives nobody any goods, suffering comes first. -/
theorem sufferingFirst_of_zero (h : ∀ l s x, S.goods l s x = 0) : SufferingFirst (contract S) :=
  sufferingFirst_of_goods_const 0 fun l _ s b => by
    cases b with
    | inl _ => simp
    | inr x => simp [h]

/-- Every law of a small world has a worst-off position (finitely many beings). -/
theorem floorAttained : FloorAttained (contract S) := by
  intro l _
  obtain ⟨⟨s, b⟩, h⟩ := Finite.exists_min (fun p : Fin 2 × (Fin 2 ⊕ B) => (contract S).welfare l p.1 p.2)
  exact ⟨s, b, fun s' c => h (s', c)⟩

end Facts

/-! ### World 1: sacrifice for others' goods (independence; `GoodsFixed` is needed) -/

/-- **World 1.** Two individuals. Law `true` makes the first suffer 1, without its consent, and gives the second goods
10; law `false` makes nobody suffer and gives nobody anything. -/
noncomputable abbrev w1 : Spec (Fin 2) where
  kind _ := .human
  Law := Bool
  goods l _ x := if l = true ∧ x = 1 then 10 else 0
  suffering l _ x := if l = true ∧ x = 0 then 1 else 0
  animalChance := 1 / 2
  cap := 10
  goods_nonneg _ _ _ := by split_ifs <;> norm_num
  suffering_nonneg _ _ _ := by split_ifs <;> norm_num
  animalChance_pos := by norm_num
  animalChance_lt := by norm_num
  budget l _ := by cases l <;> norm_num [Fin.sum_univ_two]

/-- In world 1 both laws are justified: the utilitarian prefers the sacrifice, a maximin-like chooser the other. -/
theorem w1_justified (l : Bool) : (contract w1).Justified l := by
  refine justified_of_val w1 l (fun l' h => ?_)
  cases l <;> cases l'
  · exact absurd rfl h
  · exact ⟨fun x => min x 0, chooser_min 0, by norm_num [val, w1, Fin.sum_univ_two]⟩
  · exact ⟨id, chooser_id, by norm_num [val, w1, Fin.sum_univ_two]⟩
  · exact absurd rfl h

/-- In world 1 the sacrifice violates P5, in both forms. -/
theorem w1_not_protects : ¬ (contract w1).Protects true ∧ ¬ ProtectsExAnte (contract w1) true :=
  ⟨not_protects w1 (l' := false) (s := 0) (x := 0) (by norm_num [w1]) (by norm_num [w1, Fin.sum_univ_two])
      (fun y => by fin_cases y <;> norm_num [w1]),
    not_protectsExAnte w1 (l' := false) (s := 0) (x := 0) (by norm_num [w1]) (by norm_num [w1, Fin.sum_univ_two])
      (fun y => by fin_cases y <;> norm_num [w1, Fin.sum_univ_two])⟩

/-- World 1 meets every premise of the triage except `GoodsFixed`. -/
theorem w1_premises : Stateless (contract w1) ∧ OneVictim (contract w1) ∧ VictimsEqual (contract w1) ∧
    SufferingFirst (contract w1) ∧ ¬ GoodsFixed (contract w1) := by
  refine ⟨stateless_of w1 fun _ _ _ _ => rfl, oneVictim_of w1 fun l s x y hx hy => ?_,
    victimsEqual_of_persons w1 fun _ => by simp, sufferingFirst_of w1 (fun l l' s x s' y h => ?_)
      (fun l s x h => ?_), fun h => ?_⟩
  · fin_cases x <;> fin_cases y <;> cases l <;> (revert hx hy; norm_num)
  · cases l <;> cases l' <;> fin_cases x <;> fin_cases y <;> (revert h; norm_num)
  · cases l <;> fin_cases x <;> (revert h; norm_num)
  · have := h true (Set.mem_univ _) false (Set.mem_univ _) 0 (Sum.inr 1)
    rw [goods_inr, goods_inr] at this
    norm_num at this

/-- **(c) Independence: V alone does not give P5.** In a world where every axiom holds, a justified law makes one
being suffer, without its consent and against its own good, for large gains to another; it violates P5 in both
forms. -/
theorem independence : ∃ (W : World) (C : Contract W) (l : C.Law),
    C.Justified l ∧ ¬ C.Protects l ∧ ¬ ProtectsExAnte C l :=
  ⟨_, contract w1, true, w1_justified true, w1_not_protects⟩

/-! ### World 2: suffering imposed to relieve another's deprivation (P5 and the veil conflict) -/

/-- **World 2.** Two individuals. Law `true` makes the first suffer 1 (its goods stay 2) and gives the second goods
3; law `false` makes nobody suffer, and leaves the second with nothing. The sufferer stays better off than the being
it relieves, so `SufferingFirst` fails. -/
noncomputable abbrev w2 : Spec (Fin 2) where
  kind _ := .human
  Law := Bool
  goods l _ x := if x = 0 then 2 else (if l = true then 3 else 0)
  suffering l _ x := if l = true ∧ x = 0 then 1 else 0
  animalChance := 1 / 2
  cap := 5
  goods_nonneg _ _ _ := by split_ifs <;> norm_num
  suffering_nonneg _ _ _ := by split_ifs <;> norm_num
  animalChance_pos := by norm_num
  animalChance_lt := by norm_num
  budget l _ := by cases l <;> norm_num [Fin.sum_univ_two]

/-- In world 2 every chooser weakly prefers `true` to `false`, and the utilitarian strictly: behind the veil, ending
at 1 or 3 beats ending at 2 or 0. -/
theorem w2_superior : (contract w2).Superior true false :=
  superior_of_val w2 (fun φ hφ => by
      have h1 := hφ.1 (show (0 : ℝ) ≤ 1 by norm_num)
      have h2 := hφ.1 (show (2 : ℝ) ≤ 3 by norm_num)
      norm_num [val, w2, Fin.sum_univ_two]
      linarith)
    chooser_id (by norm_num [val, w2, Fin.sum_univ_two])

/-- **(d) The conflict: the rank of P5 matters.** In world 2 (every axiom holds, two feasible laws) the one justified
law, `true`, violates P5 in both forms, and the one protecting law, `false`, is beaten by it for every chooser; yet
`false` is justified within the protecting laws. Ranked above the veil, P5 overrides the veil here; as a tie-break
below it, P5 would let `true` stand. P5 does not rank above the veil, so here the
veil's verdict stands. (`Lex.Existence.σP5` is a companion world, where the suffering is compensated.) -/
theorem conflict : (contract w2).Justified true ∧ ¬ (contract w2).Justified false ∧
    ¬ (contract w2).Protects true ∧ ¬ ProtectsExAnte (contract w2) true ∧
    (contract w2).JustifiedWithin {l | (contract w2).Protects l} false ∧
    (contract w2).JustifiedWithin {l | ProtectsExAnte (contract w2) l} false := by
  have hz : ∀ s b, (contract w2).suffering false s b = 0 := by
    intro s b
    rcases b with i | x
    · rfl
    · fin_cases x <;> norm_num
  have hnp : ¬ (contract w2).Protects true :=
    not_protects w2 (l' := false) (s := 0) (x := 0) (by norm_num) (by norm_num [Fin.sum_univ_two])
      (fun y => by fin_cases y <;> norm_num)
  have hne : ¬ ProtectsExAnte (contract w2) true :=
    not_protectsExAnte w2 (l' := false) (s := 0) (x := 0) (by norm_num) (by norm_num [Fin.sum_univ_two])
      (fun y => by fin_cases y <;> norm_num [Fin.sum_univ_two])
  refine ⟨justified_of_val w2 true (fun l' h => ?_), fun h => h.2 true (Set.mem_univ _) w2_superior, hnp, hne,
    ⟨Set.mem_univ _, (protects_of_zero hz).1, fun l' _ hl' => ?_⟩,
    ⟨Set.mem_univ _, (protects_of_zero hz).2, fun l' _ hl' => ?_⟩⟩
  · cases l'
    · exact ⟨id, chooser_id, by norm_num [val, w2, Fin.sum_univ_two]⟩
    · exact absurd rfl h
  · cases l'
    · exact superior_irrefl _
    · exact absurd hl' hnp
  · cases l'
    · exact superior_irrefl _
    · exact absurd hl' hne

/-! ### World 3: suffering that depends on the state (`Stateless` is needed) -/

/-- **World 3.** Two individuals. Law `true` makes the first suffer 2 in both states; law `false` makes the second
suffer 3 in state 0 and nobody suffer in state 1. -/
noncomputable abbrev w3 : Spec (Fin 2) where
  kind _ := .human
  Law := Bool
  goods _ _ _ := 0
  suffering l s x := if l = true then (if x = 0 then 2 else 0) else (if s = 0 ∧ x = 1 then 3 else 0)
  animalChance := 1 / 2
  cap := 0
  goods_nonneg _ _ _ := le_rfl
  suffering_nonneg _ _ _ := by split_ifs <;> norm_num
  animalChance_pos := by norm_num
  animalChance_lt := by norm_num
  budget _ _ := by simp

/-- In world 3 law `true` is justified: a maximin-like chooser prefers it (its worst-off suffer 2, not 3). -/
theorem w3_justified : (contract w3).Justified true := by
  refine justified_of_val w3 true (fun l' h => ?_)
  cases l'
  · exact ⟨fun x => min x (-2), chooser_min (-2), by norm_num [val, w3, Fin.sum_univ_two]⟩
  · exact absurd rfl h

/-- In world 3 law `true` has the maximal floor (maximin choosers pick it). -/
theorem w3_maxFloor : MaxFloor (contract w3) true := by
  have hlow : ∀ s c, -2 ≤ (contract w3).welfare true s c := by
    intro s c
    rcases c with i | x
    · norm_num
    · fin_cases x <;> norm_num [w3]
  refine ⟨Set.mem_univ _, fun l' _ m hm s c => ?_⟩
  cases l'
  · have := hm 0 (Sum.inr 1)
    norm_num [w3] at this
    linarith [hlow s c]
  · exact hm s c

/-- In world 3 law `true` violates P5 in both forms. -/
theorem w3_not_protects : ¬ (contract w3).Protects true ∧ ¬ ProtectsExAnte (contract w3) true :=
  ⟨not_protects w3 (l' := false) (s := 1) (x := 0) (by norm_num [w3]) (by norm_num [w3, Fin.sum_univ_two])
      (fun y => by fin_cases y <;> norm_num [w3]),
    not_protectsExAnte w3 (l' := false) (s := 1) (x := 0) (by norm_num [w3]) (by norm_num [w3, Fin.sum_univ_two])
      (fun y => by fin_cases y <;> norm_num [w3, Fin.sum_univ_two])⟩

/-- World 3 meets every premise of the triage except `Stateless`. -/
theorem w3_premises : GoodsFixed (contract w3) ∧ OneVictim (contract w3) ∧ VictimsEqual (contract w3) ∧
    SufferingFirst (contract w3) ∧ ¬ Stateless (contract w3) := by
  refine ⟨goodsFixed_of w3 fun _ _ _ _ => rfl, oneVictim_of w3 fun l s x y hx hy => ?_,
    victimsEqual_of_persons w3 fun _ => by simp, sufferingFirst_of_zero w3 fun _ _ _ => rfl, fun h => ?_⟩
  · fin_cases x <;> fin_cases y <;> cases l <;> fin_cases s <;> (revert hx hy; norm_num)
  · have := h false (Set.mem_univ _) 0 1 (Sum.inr 1)
    rw [suffering_inr, suffering_inr] at this
    norm_num [w3] at this

/-! ### World 4: suffering spread thinly (`OneVictim` is needed; utilitarian against maximin) -/

/-- **World 4.** Three individuals. Law `true` makes the first suffer 3; law `false` makes the other two suffer 2
each. -/
noncomputable abbrev w4 : Spec (Fin 3) where
  kind _ := .human
  Law := Bool
  goods _ _ _ := 0
  suffering l _ x := if l = true then (if x = 0 then 3 else 0) else (if x = 0 then 0 else 2)
  animalChance := 1 / 2
  cap := 0
  goods_nonneg _ _ _ := le_rfl
  suffering_nonneg _ _ _ := by split_ifs <;> norm_num
  animalChance_pos := by norm_num
  animalChance_lt := by norm_num
  budget _ _ := by simp

/-- In world 4 law `true` is justified: the utilitarian prefers it (total suffering 3, not 4). -/
theorem w4_justified : (contract w4).Justified true := by
  refine justified_of_val w4 true (fun l' h => ?_)
  cases l'
  · exact ⟨id, chooser_id, by norm_num [val, w4, Fin.sum_univ_three, Fin.sum_univ_two]⟩
  · exact absurd rfl h

/-- In world 4 law `true` violates P5 in both forms. -/
theorem w4_not_protects : ¬ (contract w4).Protects true ∧ ¬ ProtectsExAnte (contract w4) true :=
  ⟨not_protects w4 (l' := false) (s := 0) (x := 0) (by norm_num [w4]) (by norm_num [w4, Fin.sum_univ_two])
      (fun y => by fin_cases y <;> norm_num [w4]),
    not_protectsExAnte w4 (l' := false) (s := 0) (x := 0) (by norm_num [w4]) (by norm_num [w4, Fin.sum_univ_two])
      (fun y => by fin_cases y <;> norm_num [w4, Fin.sum_univ_two])⟩

/-- In world 4 a maximin-like chooser strictly prefers the protecting law: the derivation holds for maximin choosers
and fails for the utilitarian. -/
theorem w4_maximin : val w4 (fun x => min x (-2)) true < val w4 (fun x => min x (-2)) false := by
  norm_num [val, w4, Fin.sum_univ_three, Fin.sum_univ_two]

/-- World 4 meets every premise of the triage except `OneVictim`. -/
theorem w4_premises : GoodsFixed (contract w4) ∧ Stateless (contract w4) ∧ VictimsEqual (contract w4) ∧
    SufferingFirst (contract w4) ∧ ¬ OneVictim (contract w4) := by
  refine ⟨goodsFixed_of w4 fun _ _ _ _ => rfl, stateless_of w4 fun _ _ _ _ => rfl,
    victimsEqual_of_persons w4 fun _ => by simp, sufferingFirst_of_zero w4 fun _ _ _ => rfl, fun h => ?_⟩
  have := h false (Set.mem_univ _) 0 (Sum.inr 1) (Sum.inr 2) (by norm_num [w4]) (by norm_num [w4])
  simp at this

/-! ### World 5: an animal's suffering, weighted by standing (`VictimsEqual` is needed) -/

/-- **World 5.** A dolphin (chance 1/2) and an individual. Law `true` makes the dolphin suffer 3; law `false` makes
the individual suffer 2. -/
noncomputable abbrev w5 : Spec (Fin 2) where
  kind x := if x = 0 then .animal else .human
  Law := Bool
  goods _ _ _ := 0
  suffering l _ x := if l = true then (if x = 0 then 3 else 0) else (if x = 0 then 0 else 2)
  animalChance := 1 / 2
  cap := 0
  goods_nonneg _ _ _ := le_rfl
  suffering_nonneg _ _ _ := by split_ifs <;> norm_num
  animalChance_pos := by norm_num
  animalChance_lt := by norm_num
  budget _ _ := by simp

/-- Being 0 of world 5 is an animal. -/
theorem w5_animal : (world w5.kind).kind (Sum.inr 0) = .animal := by
  show w5.kind 0 = .animal
  simp

/-- In world 5 law `true` is justified: the utilitarian, weighing the dolphin's suffering by its standing, prefers
it (3 × 1/2 < 2). -/
theorem w5_justified : (contract w5).Justified true := by
  refine justified_of_val w5 true (fun l' h => ?_)
  cases l'
  · exact ⟨id, chooser_id, by norm_num [val, w5, Fin.sum_univ_two]⟩
  · exact absurd rfl h

/-- In world 5 law `true` violates P5 in both forms, at the dolphin. -/
theorem w5_not_protects : ¬ (contract w5).Protects true ∧ ¬ ProtectsExAnte (contract w5) true :=
  ⟨not_protects w5 (l' := false) (s := 0) (x := 0) (by norm_num [w5]) (by norm_num [w5, Fin.sum_univ_two])
      (fun y => by fin_cases y <;> norm_num [w5]),
    not_protectsExAnte w5 (l' := false) (s := 0) (x := 0) (by norm_num [w5]) (by norm_num [w5, Fin.sum_univ_two])
      (fun y => by fin_cases y <;> norm_num [w5, Fin.sum_univ_two])⟩

/-- In world 5 a maximin-like chooser strictly prefers sparing the dolphin. -/
theorem w5_maximin : val w5 (fun x => min x (-2)) true < val w5 (fun x => min x (-2)) false := by
  norm_num [val, w5, Fin.sum_univ_two]

/-- World 5 meets every premise of the triage except `VictimsEqual`. -/
theorem w5_premises : GoodsFixed (contract w5) ∧ Stateless (contract w5) ∧ OneVictim (contract w5) ∧
    SufferingFirst (contract w5) ∧ ¬ VictimsEqual (contract w5) := by
  refine ⟨goodsFixed_of w5 fun _ _ _ _ => rfl, stateless_of w5 fun _ _ _ _ => rfl,
    oneVictim_of w5 fun l s x y hx hy => ?_, sufferingFirst_of_zero w5 fun _ _ _ => rfl, fun h => ?_⟩
  · fin_cases x <;> fin_cases y <;> cases l <;> (revert hx hy; norm_num)
  · have := h true (Set.mem_univ _) false (Set.mem_univ _) 0 (Sum.inr 0) (Sum.inr 1)
      (by norm_num [w5]) (by norm_num [w5])
    norm_num [w5] at this

/-! ### World 6: the greater sufferer is better off (`SufferingFirst` is needed, by every chooser and by maximin) -/

/-- **World 6.** Two individuals; the first has goods 10, the second none, under both laws. Law `true` makes the
first suffer 2; law `false` makes the second suffer 1. -/
noncomputable abbrev w6 : Spec (Fin 2) where
  kind _ := .human
  Law := Bool
  goods _ _ x := if x = 0 then 10 else 0
  suffering l _ x := if l = true then (if x = 0 then 2 else 0) else (if x = 0 then 0 else 1)
  animalChance := 1 / 2
  cap := 10
  goods_nonneg _ _ _ := by split_ifs <;> norm_num
  suffering_nonneg _ _ _ := by split_ifs <;> norm_num
  animalChance_pos := by norm_num
  animalChance_lt := by norm_num
  budget _ _ := by norm_num [Fin.sum_univ_two]

/-- In world 6 law `true` is justified: a maximin-like chooser prefers it (the poor being does not suffer). -/
theorem w6_justified : (contract w6).Justified true := by
  refine justified_of_val w6 true (fun l' h => ?_)
  cases l'
  · exact ⟨fun x => min x 0, chooser_min 0, by norm_num [val, w6, Fin.sum_univ_two]⟩
  · exact absurd rfl h

/-- In world 6 law `true` has the maximal floor: maximin choosers pick it. -/
theorem w6_maxFloor : MaxFloor (contract w6) true := by
  have hlow : ∀ s c, 0 ≤ (contract w6).welfare true s c := by
    intro s c
    rcases c with i | x
    · norm_num
    · fin_cases x <;> norm_num [w6]
  refine ⟨Set.mem_univ _, fun l' _ m hm s c => ?_⟩
  cases l'
  · have := hm 0 (Sum.inr 1)
    norm_num [w6] at this
    linarith [hlow s c]
  · exact hm s c

/-- In world 6 law `true` violates P5 in both forms. -/
theorem w6_not_protects : ¬ (contract w6).Protects true ∧ ¬ ProtectsExAnte (contract w6) true :=
  ⟨not_protects w6 (l' := false) (s := 0) (x := 0) (by norm_num [w6]) (by norm_num [w6, Fin.sum_univ_two])
      (fun y => by fin_cases y <;> norm_num [w6]),
    not_protectsExAnte w6 (l' := false) (s := 0) (x := 0) (by norm_num [w6]) (by norm_num [w6, Fin.sum_univ_two])
      (fun y => by fin_cases y <;> norm_num [w6, Fin.sum_univ_two])⟩

/-- World 6 meets every premise of the triage except `SufferingFirst`. -/
theorem w6_premises : GoodsFixed (contract w6) ∧ Stateless (contract w6) ∧ OneVictim (contract w6) ∧
    VictimsEqual (contract w6) ∧ ¬ SufferingFirst (contract w6) := by
  refine ⟨goodsFixed_of w6 fun _ _ _ _ => rfl, stateless_of w6 fun _ _ _ _ => rfl,
    oneVictim_of w6 fun l s x y hx hy => ?_, victimsEqual_of_persons w6 fun _ => by simp, fun h => ?_⟩
  · fin_cases x <;> fin_cases y <;> cases l <;> (revert hx hy; norm_num)
  · have := h true (Set.mem_univ _) false (Set.mem_univ _) 0 (Sum.inr 0) 0 (Sum.inr 1) (by norm_num [w6])
    norm_num [w6] at this

/-! ### World 7: a triage among equals (the premises are consistent, and the target bites) -/

/-- **World 7.** Two individuals, no goods. Law `true` makes the first suffer 2; law `false` makes the second
suffer 1. -/
noncomputable abbrev w7 : Spec (Fin 2) where
  kind _ := .human
  Law := Bool
  goods _ _ _ := 0
  suffering l _ x := if l = true then (if x = 0 then 2 else 0) else (if x = 0 then 0 else 1)
  animalChance := 1 / 2
  cap := 0
  goods_nonneg _ _ _ := le_rfl
  suffering_nonneg _ _ _ := by split_ifs <;> norm_num
  animalChance_pos := by norm_num
  animalChance_lt := by norm_num
  budget _ _ := by simp

/-- World 7 is a triage among equals. -/
theorem w7_triage : Triage (contract w7) where
  goods_fixed := goodsFixed_of w7 fun _ _ _ _ => rfl
  stateless := stateless_of w7 fun _ _ _ _ => rfl
  one_victim := oneVictim_of w7 fun l s x y hx hy => by
    fin_cases x <;> fin_cases y <;> cases l <;> (revert hx hy; norm_num)
  victims_equal := victimsEqual_of_persons w7 fun _ => by simp
  suffering_first := sufferingFirst_of_zero w7 fun _ _ _ => rfl

/-- In world 7 every chooser weakly prefers `false` to `true`, and the utilitarian strictly. -/
theorem w7_superior : (contract w7).Superior false true :=
  superior_of_val w7 (fun φ hφ => by
      have := hφ.1 (show (-2 : ℝ) ≤ -1 by norm_num)
      norm_num [val, w7, Fin.sum_univ_two]
      linarith)
    chooser_id (by norm_num [val, w7, Fin.sum_univ_two])

/-- In world 7 law `false` is justified, and protects (by `protects_of_triage`); law `true` is neither. -/
theorem w7_laws : (contract w7).Justified false ∧ (contract w7).Protects false ∧
    ¬ (contract w7).Justified true ∧ ¬ (contract w7).Protects true := by
  have hj : (contract w7).Justified false :=
    justified_of_val w7 false (fun l' h => by
      cases l'
      · exact absurd rfl h
      · exact ⟨id, chooser_id, by norm_num [val, w7, Fin.sum_univ_two]⟩)
  exact ⟨hj, protects_of_triage hj w7_triage, fun h => h.2 false (Set.mem_univ _) w7_superior,
    not_protects w7 (l' := false) (s := 0) (x := 0) (by norm_num [w7]) (by norm_num [w7, Fin.sum_univ_two])
      (fun y => by fin_cases y <;> norm_num [w7])⟩

/-! ### Summary: each premise is needed, and they are consistent -/

/-- **`GoodsFixed` is needed** (world 1): the other four premises hold, and a justified law violates P5 in both
forms. -/
theorem goodsFixed_needed : ∃ (W : World) (C : Contract W) (l : C.Law),
    Stateless C ∧ OneVictim C ∧ VictimsEqual C ∧ SufferingFirst C ∧ ¬ GoodsFixed C ∧
    C.Justified l ∧ ¬ C.Protects l ∧ ¬ ProtectsExAnte C l :=
  ⟨_, contract w1, true, w1_premises.1, w1_premises.2.1, w1_premises.2.2.1, w1_premises.2.2.2.1,
    w1_premises.2.2.2.2, w1_justified true, w1_not_protects⟩

/-- **`Stateless` is needed** (world 3), for every chooser and for maximin choosers: the other four premises of the
triage hold, every feasible law has a worst-off position, and a justified law with the maximal floor violates P5 in
both forms. -/
theorem stateless_needed : ∃ (W : World) (C : Contract W) (l : C.Law),
    GoodsFixed C ∧ OneVictim C ∧ VictimsEqual C ∧ SufferingFirst C ∧ FloorAttained C ∧ ¬ Stateless C ∧
    C.Justified l ∧ MaxFloor C l ∧ ¬ C.Protects l ∧ ¬ ProtectsExAnte C l :=
  ⟨_, contract w3, true, w3_premises.1, w3_premises.2.1, w3_premises.2.2.1, w3_premises.2.2.2.1,
    floorAttained w3, w3_premises.2.2.2.2, w3_justified, w3_maxFloor, w3_not_protects⟩

/-- **`OneVictim` is needed** (world 4): the other four premises hold, a justified law violates P5 in both forms,
and only a maximin-like chooser, not the utilitarian, prefers the law that protects. -/
theorem oneVictim_needed : ∃ (W : World) (C : Contract W) (l : C.Law),
    GoodsFixed C ∧ Stateless C ∧ VictimsEqual C ∧ SufferingFirst C ∧ ¬ OneVictim C ∧
    C.Justified l ∧ ¬ C.Protects l ∧ ¬ ProtectsExAnte C l :=
  ⟨_, contract w4, true, w4_premises.1, w4_premises.2.1, w4_premises.2.2.1, w4_premises.2.2.2.1,
    w4_premises.2.2.2.2, w4_justified, w4_not_protects⟩

/-- **`VictimsEqual` is needed** (world 5): the other four premises hold, and a justified law makes an animal suffer
more to spare a person less, violating P5 in both forms. -/
theorem victimsEqual_needed : ∃ (W : World) (C : Contract W) (l : C.Law) (b : W.Being),
    GoodsFixed C ∧ Stateless C ∧ OneVictim C ∧ SufferingFirst C ∧ ¬ VictimsEqual C ∧
    W.kind b = .animal ∧ C.Justified l ∧ ¬ C.Protects l ∧ ¬ ProtectsExAnte C l :=
  ⟨_, contract w5, true, Sum.inr 0, w5_premises.1, w5_premises.2.1, w5_premises.2.2.1, w5_premises.2.2.2.1,
    w5_premises.2.2.2.2, w5_animal, w5_justified, w5_not_protects⟩

/-- **`SufferingFirst` is needed** (world 6), for every chooser and for maximin choosers: the other four premises of
the triage hold, every feasible law has a worst-off position, and a justified law with the maximal floor violates P5
in both forms. -/
theorem sufferingFirst_needed : ∃ (W : World) (C : Contract W) (l : C.Law),
    GoodsFixed C ∧ Stateless C ∧ OneVictim C ∧ VictimsEqual C ∧ FloorAttained C ∧ ¬ SufferingFirst C ∧
    C.Justified l ∧ MaxFloor C l ∧ ¬ C.Protects l ∧ ¬ ProtectsExAnte C l :=
  ⟨_, contract w6, true, w6_premises.1, w6_premises.2.1, w6_premises.2.2.1, w6_premises.2.2.2.1,
    floorAttained w6, w6_premises.2.2.2.2, w6_justified, w6_maxFloor, w6_not_protects⟩

/-- **The premises are consistent, and the target is not vacuous** (world 7): a triage among equals in which every
feasible law has a worst-off position, a law is justified, and another law violates P5. -/
theorem triage_consistent : ∃ (W : World) (C : Contract W), Triage C ∧ FloorAttained C ∧
    (∃ l, C.Justified l ∧ C.Protects l) ∧ ∃ l, ¬ C.Protects l :=
  ⟨_, contract w7, w7_triage, floorAttained w7, ⟨false, w7_laws.1, w7_laws.2.1⟩, true, w7_laws.2.2.2⟩

/-! ### World 8: the local premise is strictly weaker (a wasteful law breaks `Triage`, not `TriageAt`) -/

/-- **World 8.** Two individuals and three laws. Law 1 (the triage) makes the second suffer 2; law 0 makes the first
suffer 3 instead; under both every individual has goods 1. Law 2 wastes: it makes the second suffer 2, as law 1
does, and gives nobody any goods. -/
noncomputable abbrev w8 : Spec (Fin 2) where
  kind _ := .human
  Law := Fin 3
  goods l _ _ := if l = 2 then 0 else 1
  suffering l _ x := if l = 0 then (if x = 0 then 3 else 0) else (if x = 1 then 2 else 0)
  animalChance := 1 / 2
  cap := 2
  goods_nonneg _ _ _ := by split_ifs <;> norm_num
  suffering_nonneg _ _ _ := by split_ifs <;> norm_num
  animalChance_pos := by norm_num
  animalChance_lt := by norm_num
  budget l _ := by simp only [Fin.sum_univ_two]; split_ifs <;> norm_num

/-- In world 8 law 1 is justified: the utilitarian strictly prefers it to law 0 (total welfare 0 against −2 over
the two states) and to the wasteful law 2 (−4). -/
theorem w8_justified : (contract w8).Justified 1 := by
  refine justified_of_val w8 1 (fun (l' : Fin 3) h => ⟨id, chooser_id, ?_⟩)
  fin_cases l'
  · norm_num [val, w8, Fin.sum_univ_two]
  · exact absurd rfl h
  · norm_num [val, w8, Fin.sum_univ_two]

/-- In world 8 the only law that spares a being of law 1 any suffering is law 0 (it spares the second individual). -/
theorem w8_spares {l' : Fin 3} (h : Spares (contract w8) l' 1) : l' = 0 := by
  obtain ⟨-, s, b, hlt⟩ := h
  rcases b with i | x
  · rw [suffering_inl, suffering_inl] at hlt
    exact absurd hlt (lt_irrefl 0)
  · rw [suffering_inr, suffering_inr] at hlt
    revert hlt
    fin_cases l' <;> fin_cases x <;> norm_num [w8]

/-- In world 8 the triage premise holds at law 1: law 0, the one law that spares a being of law 1, gives the same
goods; suffering is stateless with one victim under every law; both individuals have chance 1; and law 1's victim
(welfare −1) is worse off than anyone who suffers less under law 0 (welfare 0 or 1). -/
theorem w8_triageAt : TriageAt (contract w8) 1 := by
  have hst : Stateless (contract w8) := stateless_of w8 fun _ _ _ _ => rfl
  have hov : OneVictim (contract w8) := oneVictim_of w8 fun (l : Fin 3) s x y hx hy => by
    revert hx hy
    fin_cases l <;> fin_cases x <;> fin_cases y <;> norm_num [w8]
  have hve : VictimsEqual (contract w8) := victimsEqual_of_persons w8 fun _ => by simp
  refine ⟨fun l' h s b => ?_, hst 1 (Set.mem_univ _), fun l' h => hst l' h.1, hov 1 (Set.mem_univ _),
    fun l' h => hov l' h.1, fun l' h => hve 1 (Set.mem_univ _) l' h.1, fun l' h s b c hlt => ?_⟩
  · obtain rfl := w8_spares h
    rcases b with i | x
    · simp
    · norm_num [w8]
  · obtain rfl := w8_spares h
    rcases b with i | x
    · rw [suffering_inl] at hlt
      exact absurd hlt (not_lt.2 ((contract w8).suffering_nonneg _ _ _))
    · rcases c with j | y
      · rw [suffering_inl, suffering_inr] at hlt
        rw [welfare_inl, welfare_inr]
        revert hlt
        fin_cases x <;> norm_num [w8]
      · rw [suffering_inr, suffering_inr] at hlt
        rw [welfare_inr, welfare_inr]
        revert hlt
        fin_cases x <;> fin_cases y <;> norm_num [w8]

/-- In world 8 goods are not fixed: the wasteful law 2 gives the first individual nothing, law 1 gives it 1. So the
global triage premise fails. -/
theorem w8_not_goodsFixed : ¬ GoodsFixed (contract w8) := by
  intro h
  have := h 1 (Set.mem_univ _) 2 (Set.mem_univ _) 0 (Sum.inr 0)
  rw [goods_inr, goods_inr] at this
  norm_num [w8] at this

/-- **The local premise is strictly weaker than the global one** (world 8): the triage premise holds at law 1, and
the global `Triage` fails (through `GoodsFixed`, broken by a law that wastes goods and spares nobody). -/
theorem triageAt_weaker : TriageAt (contract w8) 1 ∧ ¬ Triage (contract w8) :=
  ⟨w8_triageAt, fun h => w8_not_goodsFixed h.goods_fixed⟩

/-- In world 8 the justified law 1 protects in both forms, by `protects_of_triageAt` and
`protectsExAnte_of_triageAt` (the global theorems do not apply there); law 0, which spares law 1's victim, violates
P5: law 1 spares law 0's victim more suffering than it imposes on anyone. -/
theorem w8_laws : (contract w8).Protects 1 ∧ ProtectsExAnte (contract w8) 1 ∧ Spares (contract w8) 0 1 ∧
    ¬ (contract w8).Protects 0 :=
  ⟨protects_of_triageAt w8_justified w8_triageAt, protectsExAnte_of_triageAt w8_justified w8_triageAt,
    ⟨Set.mem_univ _, 0, Sum.inr 1, by norm_num [w8]⟩,
    not_protects w8 (l := 0) (l' := 1) (s := 0) (x := 0) (by norm_num [w8]) (by norm_num [w8, Fin.sum_univ_two])
      (fun y => by fin_cases y <;> norm_num [w8])⟩

/-- **The local premise is consistent and not vacuous where the global one fails** (world 8): a justified law `l`
at which the triage premise holds, in a contract where `Triage` (indeed `GoodsFixed`) fails; a feasible law `l'`
spares one of `l`'s beings some suffering, so the local premise constrains a real pair; `l` protects in both forms;
and `l'` violates P5. -/
theorem triageAt_consistent : ∃ (W : World) (C : Contract W) (l l' : C.Law),
    C.Justified l ∧ TriageAt C l ∧ ¬ Triage C ∧ ¬ GoodsFixed C ∧ Spares C l' l ∧
    C.Protects l ∧ ProtectsExAnte C l ∧ ¬ C.Protects l' :=
  ⟨_, contract w8, 1, 0, w8_justified, w8_triageAt, triageAt_weaker.2, w8_not_goodsFixed, w8_laws.2.2.1,
    w8_laws.1, w8_laws.2.1, w8_laws.2.2.2⟩

end Lex.Suffering
