/-
Lex.Environment: when the contract under the veil protects Earth's environment.

Protecting the environment is DERIVED from the veil, which includes later
generations, not set as a hard constraint. This module finds exactly when the veil protects it, and in which form.

What is derived (every theorem is checked by the kernel and uses only Lean's three standard axioms):

1. **Two lemmas about the veil, for every chooser** (general axiom system; now in the core).
   - `superior_of_floor`: a law that guarantees every position a floor `t` is superior to a law whose veil-weighted
     average falls short of `t` (Jensen, through a supergradient of the chooser): Rawls and Harsanyi at once.
   - `not_superior_of_floor` and `justified_of_floor`: no law that leaves some position below `t` is superior to one
     that guarantees `t`. So a law the contract would choose among the laws guaranteeing `t` is justified outright.

2. **(d) No waste** (general axiom system, every chooser): `no_waste`. Premises: `Frugal` (every feasible law has a
   feasible twin that gives every being the same and takes no more from the environment, and less wherever the law
   takes more than it gives out) and `LaterGain` (each later generation at the place has a being who gains from what
   is left). A justified law then takes from the environment exactly what it gives to beings. Both premises are needed
   (`waste_needs_laterGain`, `waste_needs_frugal`) and consistent (`waste_consistent`).

3. **(a) The environment is not run down for good** (general axiom system, in the class of worlds `OneEarth`; every
   chooser). Premises: `OneEarth` (one being per generation, all on Earth, equal chances behind the veil: the
   representative-generation model of Solow 1974, the class in which the dynamics can be followed), `MattersEnough` at
   a level `ê` (welfare and regrowth lie below their tangents at the sustainable point of `ê`, i.e. concavity, and the
   margin `a(ρ - 1) + c` is positive: a unit of environment left in place is worth something to every later
   generation, as amenity `c` plus net regrowth `ρ - 1` valued at `a`), and a feasible law guaranteeing every
   generation the sustainable welfare `t`. Then:
   - `superior_of_runsDown`: every chooser weakly prefers the sustainable law to any law whose expected cumulative
     shortfall below `ê` grows without bound (`RunsDown`), and the utilitarian strictly
     (`utilitarian_rejects_runsDown`);
   - `not_runsDown`: no justified law runs the environment down without bound; in particular
     (`justified_not_below_for_good`) none keeps it below `ê` by a fixed margin, in every state, from some generation
     on;
   - `justified_protectsEnvForGood`: with `ê` the present state (a fact no law changes), **E4 for good**: a justified
     law never runs Earth's environment down for good below its present state (`ProtectsEnvForGood`, implied by E4).
   The premises are consistent (`premises_consistent`). The sustaining law's feasibility is needed (`sustain_needed`).

4. **What is not derivable.** Strong E4 (`ProtectsEnv`: never below the present state in any generation) does NOT
   follow for every chooser, even when every premise above holds: `strong_E4_not_derivable` (the dip economy) has a
   justified law under which the environment dips below its present state for one generation and then ends above it,
   to the gain of all later generations. The utilitarian strictly prefers that law (`dip_utilitarian_prefers_dip`).

5. **(b) The margin is needed.** Where it fails, the veil approves running the environment down for good:
   - `premise_needed_fishery`: the environment matters to every generation (amenity 1/2) but stands at carrying
     capacity, where it does not regrow (margin -1/2 < 0). Drawing it down to the level of maximal regrowth makes every
     generation better off: that law is justified, and the protecting law is NOT justified (the veil rejects it).
     The same world shows the exact threshold (`fishery_protected_down_to_one`): at the golden-rule level 1 the margin
     is positive (3/2), and no justified law runs the environment down for good below 1.
   - `premise_needed_exhaustible`: an exhaustible environment that does not matter at all (margin exactly 0).

6. **(c) Which choosers.**
   - Every chooser (the veil, `Justified`): no run-down for good; not strong E4 (item 4).
   - Utilitarian: strictly rejects run-down for good (`utilitarian_rejects_runsDown`), and prefers the temporary dip
     (`dip_utilitarian_prefers_dip`). In this system later generations carry the same weight as the present one
     (persons have equal standing), which is what makes any positive margin decisive; with discounted weights the
     classical result (Dasgupta and Heal 1974) is that depletion can be optimal. That case is not formalized here.
   - Maximin across generations (Solow 1974): strong E4. `no_floor_above`: no law does better for every generation by
     any margin than the sustainable law, so it is maximin-optimal (`maximinOptimal_of_sustainable`); every
     maximin-optimal law protects the environment in the strong sense (`protectsEnv_of_maximinOptimal`), indeed every
     law that leaves no generation below the sustainable level does (`protectsEnv_of_floor`). The dip is not
     maximin-optimal (`dip_not_maximinOptimal`).

**Suggested priority rule** (strong E4 is not derivable for every chooser): rank Solow's floor BELOW the veil, as a
tie-break: "among the laws the veil does not reject, choose one that leaves no generation below the sustainable
level". It never conflicts with the veil (`justified_of_floor`: every law the contract would choose within the floor is
justified outright), and under the premises above it yields strong E4 (`floor_rule_protects`). Where the margin is not
positive (the fishery), the veil approves drawing the environment down to the golden-rule level, and so does the floor.
Only E4 as a hard constraint ABOVE the veil forbids that, and then the contract chooses a law the veil rejects
(`fishery_E4_constraint_conflicts`).

7. **One Earth, read per generation** (used by `Lex.Joint`; section 6). `OneEarth` gives every being
   the same chance, so with the core's `animal_lower` no world meeting it has both a person and an animal
   (`Lex.Joint.oneEarth_no_animal_with_human`). `OneEarthGen` reads it per generation: every being on Earth, every
   generation nonempty, and every generation carrying the same total weight behind the veil (a representative being
   per generation), whatever beings, of whatever standing, it holds. `OneEarth` implies it (`OneEarth.toGen`). Under
   it, with the same `MattersEnough` and sustaining law, E4 for good is derived for every chooser
   (`justified_protectsEnvForGood_gen`), and a law that leaves no generation below the sustainable level protects
   the environment in the strong sense (`protectsEnv_of_floor_gen`, `floor_rule_protects_gen`). A world in which
   every generation has an individual (chance 2/3) and a dolphin (chance 1/3) meets every premise, and there the
   veil rejects running the environment down (`oneEarthGen_with_animal`). The limit: `MattersEnough`'s tangent is per
   being, so where a generation has two beings and each is guaranteed the sustainable welfare, it leaves no net
   regrowth at the present state when resources matter (`no_regrowth_of_two_gen`). Beside animals the result
   therefore covers environments that do not grow at their present state (exhaustible ones, or ones at carrying
   capacity); a renewable one would need the tangent read per generation as well.
8. **The tangent read per generation**. `TangentsGen`, `MattersEnoughGen`:
   a generation's chance-weighted welfare lies below the tangent in what the generation as a whole takes, so the
   generation shares the net regrowth among its beings. `MattersEnough` implies it (`MattersEnough.toGen`), and every
   E4 result of item 7 holds under it (`justified_protectsEnvForGood_genM`, every chooser; `protectsEnv_of_floor_genM`,
   `floor_rule_protects_genM`). It lifts the restriction of `no_regrowth_of_two_gen`: in a world with an individual
   and a dolphin in every generation and an environment that regrows at its present state, `MattersEnough` fails for
   every `a > 0` while `MattersEnoughGen` holds with `a = 1/3`, and the sustaining law is justified and protects the
   environment for good and in the strong sense (`renewable_with_animal`).
-/
import Lex.Axioms

open Finset Filter

namespace Lex.Environment

variable {W : World} {C : Contract W}

open Contract (prefers_of_floor value_id_lt_of_floor superior_of_floor not_superior_of_floor justified_of_floor
  taken taken_le_use ProtectsEnvForGood)
open World (atGen)

/-! ## 1. Two lemmas about the veil, for every chooser: in the core

`chooser_supergradient` (a supergradient of every chooser), `prefers_of_floor`, `value_id_lt_of_floor`,
`superior_of_floor`, `not_superior_of_floor` and `justified_of_floor` were proved here and moved to the core:
`Lex.chooser_supergradient` and `Lex.Contract.*`. -/

/-! ## 2. (d) No waste

`World.atGen` (the beings of a generation at a place), `Contract.taken` (what the law gives them) and
`Contract.taken_le_use` moved to the core. -/

/-- **Premise (waste is avoidable).** Every feasible law has a feasible frugal twin: it gives every being the same,
burdens every being the same, starts from the same environment, takes no more from any place in any generation, and
takes less wherever the law takes more than it gives out. -/
def Frugal (C : Contract W) : Prop :=
  ∀ l ∈ C.feasible, ∃ l' ∈ C.feasible,
    (∀ s b, C.share l' s b = C.share l s b) ∧ (∀ s b, C.suffering l' s b = C.suffering l s b) ∧
    (∀ s p, C.env l' s p 0 = C.env l s p 0) ∧
    ∀ s p n, C.use l' s p n ≤ C.use l s p n ∧
      (taken C l s p n < C.use l s p n → C.use l' s p n < C.use l s p n)

/-- **Premise (later generations gain from what is left).** Every later generation at the place `p` has a being for
whom more environment is strictly better, whatever its share. -/
def LaterGain (C : Contract W) (p : Place) : Prop :=
  ∀ n, ∃ b, W.place b = p ∧ W.gen b = n + 1 ∧ ∀ x, StrictMono (C.good b x)

/-- Taking no more in any generation leaves at least as much environment in every generation (E2). -/
theorem env_le_of_use_le {l l' : C.Law} {s : C.State} {p : Place}
    (h0 : C.env l s p 0 ≤ C.env l' s p 0) (hu : ∀ n, C.use l' s p n ≤ C.use l s p n) :
    ∀ n, C.env l s p n ≤ C.env l' s p n
  | 0 => h0
  | n + 1 => by
    rw [C.env_step, C.env_step]
    exact sub_le_sub (C.regen_mono p (env_le_of_use_le h0 hu n)) (hu n)

/-- **(d) No waste, derived from the veil for every chooser.** If waste is avoidable (`Frugal`) and the later
generations at `p` gain from what is left (`LaterGain`), a justified law takes from `p`'s environment, in every state
and generation, exactly what it gives out to beings. -/
theorem no_waste {l : C.Law} (h : C.Justified l) (hF : Frugal C) {p : Place} (hG : LaterGain C p)
    (s : C.State) (n : ℕ) : C.use l s p n = taken C l s p n := by
  by_contra hne
  have hlt : taken C l s p n < C.use l s p n := lt_of_le_of_ne (taken_le_use l s p n) (Ne.symm hne)
  obtain ⟨l', hl', hsh, hsu, h0, hu⟩ := hF l h.1
  have henv : ∀ s q m, C.env l s q m ≤ C.env l' s q m := fun s q =>
    env_le_of_use_le (h0 s q).ge fun m => (hu s q m).1
  have hwel : ∀ s b, C.welfare l s b ≤ C.welfare l' s b := fun s b => by
    rw [C.welfare_eq, C.welfare_eq, hsh s b, hsu s b]
    exact sub_le_sub_right (C.good_mono_env b _ (henv s _ _)) _
  obtain ⟨b, hbp, hbg, hbs⟩ := hG n
  have hstrict : C.env l s p (n + 1) < C.env l' s p (n + 1) := by
    rw [C.env_step, C.env_step]
    have h1 := C.regen_mono p (henv s p n)
    have h2 := (hu s p n).2 hlt
    linarith
  refine h.2 l' hl' (Contract.superior_of_paretoBetter ⟨hwel, s, b, ?_⟩)
  rw [C.welfare_eq, C.welfare_eq, hsh s b, hsu s b, hbp, hbg]
  exact sub_lt_sub_right (hbs _ hstrict) _

/-! ## 3. (a) Earth's environment is not run down for good -/

/-- **Premise (one Earth, one being per generation).** Each generation has exactly one being (a representative
being of its generation), every being is on Earth, and every being has the same chance behind the veil (equal
standing across generations); there is a state of the world. -/
structure OneEarth (C : Contract W) : Prop where
  gen_bijective : Function.Bijective W.gen
  on_earth : ∀ b, W.place b = .earth
  chance_eq : ∀ b b', C.chance b = C.chance b'
  nonempty : Nonempty C.State

/-- **Premise (tangents at the sustainable point of `ê`).** At the environment level `ê`, keeping it there lets each
generation take the net regrowth `regen ê - ê`. Welfare and regrowth lie below their tangents at that point
(concavity): `good b x e ≤ t + a (x - (regen ê - ê)) + c (e - ê)` with `a ≥ 0`, and
`regen e ≤ regen ê + ρ (e - ê)`. Here `t` is the welfare of the sustainable point, `a` the marginal value of
resources, `c` the marginal value of the environment itself (its amenity), and `ρ` the marginal regrowth. -/
structure Tangents (C : Contract W) (ê t a c ρ : ℝ) : Prop where
  a_nonneg : 0 ≤ a
  good_le : ∀ b x e, 0 ≤ x → 0 ≤ e → C.good b x e ≤ t + a * (x - (C.regen .earth ê - ê)) + c * (e - ê)
  regen_le : ∀ e, 0 ≤ e → C.regen .earth e ≤ C.regen .earth ê + ρ * (e - ê)

/-- **Premise (the environment matters enough to later generations, at `ê`).** The tangents hold, and the margin
`a (ρ - 1) + c` is positive: a unit of environment left in place is worth something to every later generation, as
amenity `c` plus net regrowth `ρ - 1` valued at `a`. For a concave economy this says `ê` is below the golden-rule
level (the level whose sustainable welfare is highest). -/
structure MattersEnough (C : Contract W) (ê t a c ρ : ℝ) : Prop where
  tangents : Tangents C ê t a c ρ
  margin : 0 < a * (ρ - 1) + c

/-- The being of generation `n` in a world with one being per generation. -/
noncomputable def rep (hE : OneEarth C) (n : ℕ) : W.Being :=
  (Equiv.ofBijective W.gen hE.gen_bijective).symm n

/-- The being of generation `n` belongs to generation `n`. -/
theorem gen_rep (hE : OneEarth C) (n : ℕ) : W.gen (rep hE n) = n :=
  Equiv.ofBijective_apply_symm_apply _ _ n

/-- With one being per generation, a sum over the positions up to the horizon `T` is a sum over the generations
`0, …, T`. -/
theorem sum_upto (hE : OneEarth C) (T : ℕ) (f : W.Being → ℝ) :
    ∑ b ∈ W.upto T, f b = ∑ n ∈ range (T + 1), f (rep hE n) := by
  refine Finset.sum_nbij' W.gen (rep hE) ?_ ?_ ?_ ?_ ?_
  · intro b hb
    exact Finset.mem_range.2 (Nat.lt_succ_of_le (W.mem_upto.1 hb))
  · intro n hn
    exact W.mem_upto.2 (by rw [gen_rep]; exact Nat.le_of_lt_succ (Finset.mem_range.1 hn))
  · intro b _
    exact Equiv.ofBijective_symm_apply_apply _ _ b
  · intro n _
    exact gen_rep hE n
  · intro b _
    rw [rep, Equiv.ofBijective_symm_apply_apply]

/-- **One generation's account.** Under any law, a being's welfare above the sustainable level `t` is at most the
margin times its generation's environment above `ê`, plus `a` times what that generation runs the environment down.
-/
theorem step_bound (hE : OneEarth C) {ê t a c ρ : ℝ} (hT : Tangents C ê t a c ρ) (l : C.Law) (s : C.State)
    (b : W.Being) :
    C.welfare l s b - t ≤ (a * (ρ - 1) + c) * (C.env l s .earth (W.gen b) - ê) +
      a * ((C.env l s .earth (W.gen b) - ê) - (C.env l s .earth (W.gen b + 1) - ê)) := by
  have hx0 := C.share_nonneg l s b
  have he0 := C.env_nonneg l s .earth (W.gen b)
  have hxu : C.share l s b ≤ C.use l s .earth (W.gen b) := by
    have := C.budget l s .earth (W.gen b) {b} (by
      intro b' hb'
      rw [Finset.mem_singleton] at hb'
      subst hb'
      exact ⟨hE.on_earth _, rfl⟩)
    simpa using this
  have hstep := C.env_step l s .earth (W.gen b)
  have hg := hT.good_le b _ _ hx0 he0
  have hr := hT.regen_le _ he0
  have hsuf := C.suffering_nonneg l s b
  have hw := C.welfare_eq l s b
  rw [hE.on_earth b] at hw
  have h1 := mul_le_mul_of_nonneg_left hxu hT.a_nonneg
  have h2 := mul_le_mul_of_nonneg_left hr hT.a_nonneg
  have h3 : a * C.env l s .earth (W.gen b + 1) =
      a * C.regen .earth (C.env l s .earth (W.gen b)) - a * C.use l s .earth (W.gen b) := by
    rw [hstep]; ring
  nlinarith

/-- **A state's account over a horizon** (telescoping the generations' accounts). -/
theorem sum_bound (hE : OneEarth C) {ê t a c ρ : ℝ} (hT : Tangents C ê t a c ρ) (l : C.Law) (s : C.State)
    (T : ℕ) :
    ∑ n ∈ range (T + 1), (C.welfare l s (rep hE n) - t) ≤
      a * C.env l s .earth 0 - (a * (ρ - 1) + c) * ∑ n ∈ range (T + 1), (ê - C.env l s .earth n) := by
  have h := Finset.sum_le_sum fun n (_ : n ∈ range (T + 1)) => step_bound hE hT l s (rep hE n)
  simp only [gen_rep] at h
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_range_sub' (fun i => C.env l s .earth i - ê)] at h
  have he := C.env_nonneg l s .earth (T + 1)
  have hneg : ∑ n ∈ range (T + 1), (ê - C.env l s .earth n) =
      - ∑ n ∈ range (T + 1), (C.env l s .earth n - ê) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun n _ => by ring
  rw [hneg]
  nlinarith [mul_nonneg hT.a_nonneg he]

/-- The veil's weighted shortfall, in a world with one being per generation and equal chances. -/
theorem veil_sum (hE : OneEarth C) (l : C.Law) (t : ℝ) (T : ℕ) :
    ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * (C.welfare l s b - t) =
      C.chance (rep hE 0) *
        ∑ s ∈ C.states, C.prob s * ∑ n ∈ range (T + 1), (C.welfare l s (rep hE n) - t) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [sum_upto hE, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [hE.chance_eq (rep hE n) (rep hE 0)]
  ring

/-- The expected cumulative shortfall of Earth's environment below the level `ê`, over generations `0, …, T`. -/
noncomputable def shortfall (C : Contract W) (l : C.Law) (ê : ℝ) (T : ℕ) : ℝ :=
  ∑ s ∈ C.states, C.prob s * ∑ n ∈ range (T + 1), (ê - C.env l s .earth n)

/-- The law runs Earth's environment down below `ê` without bound: its expected cumulative shortfall below `ê`
grows beyond every bound. -/
def RunsDown (C : Contract W) (l : C.Law) (ê : ℝ) : Prop :=
  Tendsto (shortfall C l ê) atTop atTop

/-- Under the premises, a law that runs the environment down without bound eventually has a negative veil-weighted
shortfall against the sustainable welfare `t`. -/
theorem shortfall_neg_of_runsDown (hE : OneEarth C) {ê t a c ρ : ℝ} (hM : MattersEnough C ê t a c ρ)
    {l : C.Law} (hR : RunsDown C l ê) :
    ∀ᶠ T in atTop, ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * (C.welfare l s b - t) < 0 := by
  have hμ : 0 < a * (ρ - 1) + c := hM.margin
  have hκ : 0 < C.chance (rep hE 0) := C.chance_pos _
  refine (hR.eventually_gt_atTop (a * (∑ s ∈ C.states, C.prob s * C.env l s .earth 0) /
    (a * (ρ - 1) + c))).mono fun T hT => ?_
  rw [veil_sum hE l t T]
  have hb : ∑ s ∈ C.states, C.prob s * ∑ n ∈ range (T + 1), (C.welfare l s (rep hE n) - t) ≤
      ∑ s ∈ C.states, C.prob s * (a * C.env l s .earth 0 -
        (a * (ρ - 1) + c) * ∑ n ∈ range (T + 1), (ê - C.env l s .earth n)) :=
    Finset.sum_le_sum fun s _ =>
      mul_le_mul_of_nonneg_left (sum_bound hE hM.tangents l s T) (C.prob_pos s).le
  have heq : ∑ s ∈ C.states, C.prob s * (a * C.env l s .earth 0 -
        (a * (ρ - 1) + c) * ∑ n ∈ range (T + 1), (ê - C.env l s .earth n)) =
      a * (∑ s ∈ C.states, C.prob s * C.env l s .earth 0) - (a * (ρ - 1) + c) * shortfall C l ê T := by
    rw [shortfall, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [div_lt_iff₀ hμ] at hT
  have hneg : ∑ s ∈ C.states, C.prob s * ∑ n ∈ range (T + 1), (C.welfare l s (rep hE n) - t) < 0 := by
    rw [heq] at hb
    nlinarith
  exact mul_neg_of_pos_of_neg hκ hneg

/-- **Every chooser prefers sustaining to running down.** In a world with one being per generation on Earth
(`OneEarth`), where the environment matters enough at `ê` (`MattersEnough`), a law guaranteeing every generation the
sustainable welfare `t` is superior to any law that runs the environment down below `ê` without bound: every chooser
weakly prefers it, and the utilitarian strictly. -/
theorem superior_of_runsDown (hE : OneEarth C) {ê t a c ρ : ℝ} (hM : MattersEnough C ê t a c ρ)
    {lS l : C.Law} (hS : ∀ s b, t ≤ C.welfare lS s b) (hR : RunsDown C l ê) : C.Superior lS l :=
  superior_of_floor hS (shortfall_neg_of_runsDown hE hM hR)

/-- **The utilitarian rejects running down.** Under the same premises, the utilitarian chooser (who gives every
later generation the same weight as the present one) strictly prefers the sustainable law, over every long enough
horizon, to any law that runs the environment down below `ê` without bound. -/
theorem utilitarian_rejects_runsDown (hE : OneEarth C) {ê t a c ρ : ℝ} (hM : MattersEnough C ê t a c ρ)
    {lS l : C.Law} (hS : ∀ s b, t ≤ C.welfare lS s b) (hR : RunsDown C l ê) :
    ∀ᶠ T in atTop, C.value T id l < C.value T id lS :=
  (shortfall_neg_of_runsDown hE hM hR).mono fun _ hT => value_id_lt_of_floor hS hT

/-- **(a) No justified law runs the environment down without bound.** Under `OneEarth` and `MattersEnough` at `ê`,
if some feasible law guarantees every generation the sustainable welfare `t`, no justified law has an expected
cumulative shortfall below `ê` that grows without bound. Every chooser. -/
theorem not_runsDown (hE : OneEarth C) {ê t a c ρ : ℝ} (hM : MattersEnough C ê t a c ρ)
    {lS l : C.Law} (hSf : lS ∈ C.feasible) (hS : ∀ s b, t ≤ C.welfare lS s b) (h : C.Justified l) :
    ¬ RunsDown C l ê :=
  fun hR => h.2 lS hSf (superior_of_runsDown hE hM hS hR)

/-- Keeping the environment below `ê` by a margin `δ > 0` from some generation on, in every state, runs it down
without bound. -/
theorem runsDown_of_below (hE : OneEarth C) {l : C.Law} {ê δ : ℝ} (hδ : 0 < δ)
    (h : ∀ s, ∀ᶠ n in atTop, C.env l s .earth n ≤ ê - δ) : RunsDown C l ê := by
  have h' : ∀ᶠ n in atTop, ∀ s ∈ C.states, C.env l s .earth n ≤ ê - δ :=
    (Filter.eventually_all_finset _).2 fun s _ => h s
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h'
  have hP : 0 < ∑ s ∈ C.states, C.prob s := by
    obtain ⟨s₀⟩ := hE.nonempty
    exact Finset.sum_pos (fun s _ => C.prob_pos s) ⟨s₀, C.mem_states s₀⟩
  have hgrow : ∀ m : ℕ, ∀ s, ∑ n ∈ range (N + 1), (ê - C.env l s .earth n) + m * δ ≤
      ∑ n ∈ range (N + m + 1), (ê - C.env l s .earth n) := by
    intro m s
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show N + (m + 1) + 1 = (N + m + 1) + 1 by ring, Finset.sum_range_succ _ (N + m + 1)]
      have := hN (N + m + 1) (by omega) s (C.mem_states s)
      push_cast
      linarith
  have hf : ∀ m : ℕ, shortfall C l ê N + m * δ * ∑ s ∈ C.states, C.prob s ≤ shortfall C l ê (N + m) := by
    intro m
    have h1 : ∑ s ∈ C.states, C.prob s * (∑ n ∈ range (N + 1), (ê - C.env l s .earth n) + m * δ) ≤
        shortfall C l ê (N + m) :=
      Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hgrow m s) (C.prob_pos s).le
    have h2 : ∑ s ∈ C.states, C.prob s * (∑ n ∈ range (N + 1), (ê - C.env l s .earth n) + m * δ) =
        shortfall C l ê N + m * δ * ∑ s ∈ C.states, C.prob s := by
      rw [shortfall, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ => by ring
    linarith
  rw [RunsDown, Filter.tendsto_atTop_atTop]
  intro M
  obtain ⟨m, hm⟩ := exists_nat_gt ((M - shortfall C l ê N) / (δ * ∑ s ∈ C.states, C.prob s))
  refine ⟨N + m, fun T hT => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hT
  have hk := hf (m + k)
  rw [div_lt_iff₀ (mul_pos hδ hP)] at hm
  rw [show N + (m + k) = N + m + k by ring] at hk
  have : (0 : ℝ) ≤ k * δ * ∑ s ∈ C.states, C.prob s := by positivity
  push_cast at hk
  nlinarith

/-- **(a) Not below for good.** Under `OneEarth` and `MattersEnough` at `ê`, with a feasible law guaranteeing every
generation the sustainable welfare `t`: no justified law keeps Earth's environment below `ê` by a fixed margin, in
every state, from some generation on. Every chooser. -/
theorem justified_not_below_for_good (hE : OneEarth C) {ê t a c ρ : ℝ} (hM : MattersEnough C ê t a c ρ)
    {lS l : C.Law} (hSf : lS ∈ C.feasible) (hS : ∀ s b, t ≤ C.welfare lS s b) (h : C.Justified l) :
    ¬ ∃ δ > 0, ∀ s, ∀ᶠ n in atTop, C.env l s .earth n ≤ ê - δ :=
  fun ⟨_, hδ, hb⟩ => not_runsDown hE hM hSf hS h (runsDown_of_below hE hδ hb)

/- `ProtectsEnvForGood` (E4 for good, the form of E4 the veil gives) was defined here and moved to the core:
`Contract.ProtectsEnvForGood`, E4 in `PrinciplesV2`. -/

/-- E4 implies E4 for good: the derived form is weaker. -/
theorem protectsEnvForGood_of_protectsEnv (hne : Nonempty C.State) {l : C.Law} (h : C.ProtectsEnv l) :
    ProtectsEnvForGood C l := by
  rintro ⟨δ, hδ, hev⟩
  obtain ⟨s⟩ := hne
  obtain ⟨n, hn⟩ := (hev s).exists
  have := h s n
  linarith

/-- **(a) E4 for good, derived.** In a world with one being per generation on Earth (`OneEarth`), where the present
state `e0` of the environment is a fact no law changes, where the environment matters enough at its present state
(`MattersEnough` at `e0`), and where some feasible law guarantees every generation the sustainable welfare `t`: every
justified law protects Earth's environment for good (`ProtectsEnvForGood`). Every chooser. -/
theorem justified_protectsEnvForGood (hE : OneEarth C) {e0 t a c ρ : ℝ}
    (hpres : ∀ l s, C.env l s .earth 0 = e0) (hM : MattersEnough C e0 t a c ρ)
    {lS l : C.Law} (hSf : lS ∈ C.feasible) (hS : ∀ s b, t ≤ C.welfare lS s b) (h : C.Justified l) :
    ProtectsEnvForGood C l := by
  rintro ⟨δ, hδ, hev⟩
  refine justified_not_below_for_good hE hM hSf hS h ⟨δ, hδ, fun s => (hev s).mono fun n hn => ?_⟩
  rwa [hpres] at hn

/-! ## 4. (c) Maximin across generations: strong E4 (Solow 1974) -/

/-- **One generation's step under a floor.** If no generation falls below `t + ε`, then `a` times the next
generation's environment above `ê` is at most `a + margin` times this generation's environment above `ê`, less `ε`. -/
theorem floor_step (hE : OneEarth C) {ê t a c ρ : ℝ} (hM : MattersEnough C ê t a c ρ) {l : C.Law} {ε : ℝ}
    (hfl : ∀ s b, t + ε ≤ C.welfare l s b) (s : C.State) (m : ℕ) :
    a * (C.env l s .earth (m + 1) - ê) ≤ (a + (a * (ρ - 1) + c)) * (C.env l s .earth m - ê) - ε := by
  have h1 := step_bound hE hM.tangents l s (rep hE m)
  rw [gen_rep] at h1
  have h2 := hfl s (rep hE m)
  linarith

/-- **Maximin protects the environment in the strong sense.** In a world with one being per generation on Earth,
where the environment matters enough at `ê` and resources matter (`a > 0`), a law under which no generation, in any
state, falls below the sustainable welfare `t` of `ê` never lets Earth's environment be below `ê`, in any generation
and any state. (Once below `ê`, keeping every later generation at `t` would run it down without bound.) -/
theorem env_ge_of_floor (hE : OneEarth C) {ê t a c ρ : ℝ} (hM : MattersEnough C ê t a c ρ) (ha : 0 < a)
    {l : C.Law} (hfl : ∀ s b, t ≤ C.welfare l s b) (s : C.State) (n : ℕ) :
    ê ≤ C.env l s .earth n := by
  have hμ : 0 < a * (ρ - 1) + c := hM.margin
  have hstep := floor_step hE hM (ε := 0) (fun s b => by simpa using hfl s b) s
  by_contra hlt
  push Not at hlt
  set D := C.env l s .earth n - ê with hD
  have hDneg : D < 0 := by linarith
  have claim : ∀ m : ℕ, a * (C.env l s .earth (n + m) - ê) ≤ a * D + m * (a * (ρ - 1) + c) * D := by
    intro m
    induction m with
    | zero => simp [hD]
    | succ m ih =>
      have hmD : (m : ℝ) * (a * (ρ - 1) + c) * D ≤ 0 := by
        have := mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hμ.le
        nlinarith
      have hdle : C.env l s .earth (n + m) - ê ≤ D :=
        le_of_mul_le_mul_left (by linarith) ha
      have h3 := hstep (n + m)
      have h4 : (a * (ρ - 1) + c) * (C.env l s .earth (n + m) - ê) ≤ (a * (ρ - 1) + c) * D :=
        mul_le_mul_of_nonneg_left hdle hμ.le
      rw [show n + (m + 1) = n + m + 1 by ring]
      push_cast
      nlinarith
  have hpos : 0 < -((a * (ρ - 1) + c) * D) := by nlinarith
  obtain ⟨m, hm⟩ := exists_nat_gt ((a * ê + a * D) / (-((a * (ρ - 1) + c) * D)))
  rw [div_lt_iff₀ hpos] at hm
  have h5 := claim m
  have h6 := mul_nonneg ha.le (C.env_nonneg l s .earth (n + m))
  nlinarith

/-- **Strong E4 from the floor.** If the present state `e0` is a fact no law changes and the environment matters
enough there (`a > 0`), every law under which no generation falls below the sustainable welfare `t` protects Earth's
environment: it never falls below its present state (E4). -/
theorem protectsEnv_of_floor (hE : OneEarth C) {e0 t a c ρ : ℝ} (hpres : ∀ l s, C.env l s .earth 0 = e0)
    (hM : MattersEnough C e0 t a c ρ) (ha : 0 < a) {l : C.Law} (hfl : ∀ s b, t ≤ C.welfare l s b) :
    C.ProtectsEnv l := by
  intro s n
  rw [hpres]
  exact env_ge_of_floor hE hM ha hfl s n

/-- **Solow: nothing beats the sustainable level for every generation.** Under the same premises, no law (feasible
or not) gives every generation, in every state, a fixed margin `ε > 0` more than the sustainable welfare `t`, if it
starts with no more environment than `ê`. -/
theorem no_floor_above (hE : OneEarth C) {ê t a c ρ : ℝ} (hM : MattersEnough C ê t a c ρ) (ha : 0 < a)
    {l : C.Law} {ε : ℝ} (hε : 0 < ε) (hfl : ∀ s b, t + ε ≤ C.welfare l s b) (s : C.State)
    (h0 : C.env l s .earth 0 ≤ ê) : False := by
  have hμ : 0 < a * (ρ - 1) + c := hM.margin
  have hstep := floor_step hE hM hfl s
  have claim : ∀ m : ℕ, a * (C.env l s .earth m - ê) ≤ a * (C.env l s .earth 0 - ê) - m * ε := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have ha0 : a * (C.env l s .earth 0 - ê) ≤ 0 := by
        have := mul_le_mul_of_nonneg_left (sub_nonpos.2 h0) ha.le
        simpa using this
      have hd : C.env l s .earth m - ê ≤ 0 := by
        have hme : (0 : ℝ) ≤ m * ε := mul_nonneg (Nat.cast_nonneg m) hε.le
        exact le_of_mul_le_mul_left (by linarith : a * (C.env l s .earth m - ê) ≤ a * 0) ha
      have h3 := hstep m
      have h4 : (a * (ρ - 1) + c) * (C.env l s .earth m - ê) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hμ.le hd
      push_cast
      nlinarith
  obtain ⟨m, hm⟩ := exists_nat_gt (a * C.env l s .earth 0 / ε)
  rw [div_lt_iff₀ hε] at hm
  have h5 := claim m
  have h6 := mul_nonneg ha.le (C.env_nonneg l s .earth m)
  nlinarith

/-- A law is maximin-optimal (Rawls's chooser across generations and states) when it is feasible and guarantees every
floor that any feasible law guarantees: its worst-off position is at least as well off as under any feasible law. -/
def MaximinOptimal (C : Contract W) (l : C.Law) : Prop :=
  l ∈ C.feasible ∧ ∀ l' ∈ C.feasible, ∀ v : ℝ, (∀ s b, v ≤ C.welfare l' s b) → ∀ s b, v ≤ C.welfare l s b

/-- **The sustainable law is maximin-optimal (Solow 1974).** If the present state `e0` is a fact no law changes, the
environment matters enough there, and a feasible law guarantees every generation the sustainable welfare `t`, that
law is maximin-optimal. -/
theorem maximinOptimal_of_sustainable (hE : OneEarth C) {e0 t a c ρ : ℝ}
    (hpres : ∀ l s, C.env l s .earth 0 = e0) (hM : MattersEnough C e0 t a c ρ) (ha : 0 < a)
    {lS : C.Law} (hSf : lS ∈ C.feasible) (hS : ∀ s b, t ≤ C.welfare lS s b) : MaximinOptimal C lS := by
  refine ⟨hSf, fun l' _ v hv s b => ?_⟩
  by_contra hlt
  push Not at hlt
  have hvt : t < v := lt_of_le_of_lt (hS s b) hlt
  obtain ⟨s₀⟩ := hE.nonempty
  exact no_floor_above hE hM ha (ε := v - t) (by linarith) (fun s b => by have := hv s b; linarith) s₀
    (hpres l' s₀).le

/-- **(c) Maximin gives strong E4.** Under the same premises, every maximin-optimal law protects Earth's environment
in the strong sense (E4): it never falls below its present state. -/
theorem protectsEnv_of_maximinOptimal (hE : OneEarth C) {e0 t a c ρ : ℝ}
    (hpres : ∀ l s, C.env l s .earth 0 = e0) (hM : MattersEnough C e0 t a c ρ) (ha : 0 < a)
    {lS l : C.Law} (hSf : lS ∈ C.feasible) (hS : ∀ s b, t ≤ C.welfare lS s b) (h : MaximinOptimal C l) :
    C.ProtectsEnv l :=
  protectsEnv_of_floor hE hpres hM ha (h.2 lS hSf t hS)

/-- **The floor rule protects the environment and agrees with the veil.** Under the same premises, a law the
contract would choose among the laws that leave no generation below the sustainable welfare `t` is justified
outright, and protects Earth's environment in the strong sense (E4). -/
theorem floor_rule_protects (hE : OneEarth C) {e0 t a c ρ : ℝ}
    (hpres : ∀ l s, C.env l s .earth 0 = e0) (hM : MattersEnough C e0 t a c ρ) (ha : 0 < a) {l : C.Law}
    (h : C.JustifiedWithin {l | ∀ s b, t ≤ C.welfare l s b} l) : C.Justified l ∧ C.ProtectsEnv l :=
  ⟨justified_of_floor h, protectsEnv_of_floor hE hpres hM ha h.2.1⟩

/-! ## 5. Concrete Earth economies: consistency, and the worlds showing what is needed

Each economy below is a `Contract` over one world, `earthWorld`: one human per generation, all on Earth, two states
of the world (in one the even-numbered generations' beings are the bad actors, in the other the odd), every being
with the same standing. Every axiom of `Lex.Axioms` holds in each (they are `Contract`s). A law fixes what each
generation takes from the environment (`use`) and receives (`share`); the environment starts at `e0`, regrows by
`R`, and loses what each generation takes. -/

/-- The path of Earth's environment: it starts at `e0`, regrows by `R`, and loses what each generation takes. -/
def envPath (R : ℝ → ℝ) (e0 : ℝ) (u : ℕ → ℝ) : ℕ → ℝ
  | 0 => e0
  | n + 1 => R (envPath R e0 u n) - u n

/-- An Earth economy: the data of a concrete contract with one human per generation, all on Earth. -/
structure Economy where
  Law : Type
  feasible : Set Law
  R : ℝ → ℝ
  R_mono : Monotone R
  G : ℝ → ℝ → ℝ
  G_mono_share : ∀ e, Monotone fun x => G x e
  G_mono_env : ∀ x, Monotone (G x)
  e0 : ℝ
  e0_nonneg : 0 ≤ e0
  use : Law → ℕ → ℝ
  share : Law → ℕ → ℝ
  share_nonneg : ∀ l n, 0 ≤ share l n
  share_le_use : ∀ l n, share l n ≤ use l n
  env_nonneg : ∀ l n, 0 ≤ envPath R e0 (use l) n

/-- The world of the Earth economies: being `n` is the human of generation `n`, on Earth, in a body. -/
abbrev earthWorld : World where
  Being := ℕ
  Entity := Unit
  kind _ := .human
  substrate _ := .body
  place _ := .earth
  gen b := b
  sentient _ := True
  party _ := True
  actor _ := True
  members _ := {0}
  Right := Unit
  capable _ _ := True
  Liberty := Unit
  Lineage := ℕ
  lineage b := b
  lives _ := rfl
  entity_backed _ := ⟨0, Set.mem_singleton 0⟩
  animal_sentient _ _ := trivial
  animal_not_party _ h := absurd h (by decide)
  earth_now _ _ := rfl
  finite_upto T := Set.finite_le_nat T
  lineage_kind _ _ _ := rfl
  finite_lineage L := (Set.finite_singleton L).subset fun _ hb => hb
  lineage_single _ _ h _ := h

/-- The environment of a place under a law of an Earth economy (colonies stay as they are: nobody lives there). -/
noncomputable def envE (E : Economy) (l : E.Law) (p : Place) (n : ℕ) : ℝ :=
  if p = .earth then envPath E.R E.e0 (E.use l) n else E.e0

/-- The contract of an Earth economy. Every axiom of `Lex.Axioms` holds. -/
noncomputable abbrev econ (E : Economy) : Contract earthWorld where
  Law := E.Law
  feasible := E.feasible
  State := Fin 2
  states := Finset.univ
  mem_states := Finset.mem_univ
  prob _ := 1
  prob_pos _ := one_pos
  bad s b := b % 2 = s.val
  bad_actor _ _ _ := trivial
  some_bad s := ⟨s.val, Nat.mod_eq_of_lt s.isLt⟩
  some_good s := ⟨s.val + 1, trivial, by
    show ¬ (s.val + 1) % 2 = s.val
    have h := s.isLt
    generalize s.val = k at h ⊢
    omega⟩
  bad_possible b _ := ⟨⟨⟨b % 2, Nat.mod_lt _ (by norm_num)⟩, rfl⟩,
    ⟨⟨(b + 1) % 2, Nat.mod_lt _ (by norm_num)⟩, (fun k : ℕ => show ¬ k % 2 = (k + 1) % 2 by omega) b⟩⟩
  bad_chance_eq b b' _ _ := by
    simp only [Finset.sum_filter, Fin.sum_univ_two]
    rcases Nat.mod_two_eq_zero_or_one b with h | h <;>
      rcases Nat.mod_two_eq_zero_or_one b' with h' | h' <;> simp [h, h']
  chance _ := 1
  chance_pos _ := one_pos
  standing _ := 1
  standing_split L := by simp
  copies_equal _ _ _ := rfl
  persons_equal _ _ _ _ := rfl
  animal_lower _ _ h _ := by simp at h
  welfare l _ b := E.G (E.share l b) (envE E l .earth b) - 0
  suffering _ _ _ := 0
  share l _ b := E.share l b
  good _ x e := E.G x e
  env l _ p n := envE E l p n
  use l _ p n := if p = .earth then E.use l n else 0
  regen p := if p = .earth then E.R else id
  suffering_nonneg _ _ _ := le_rfl
  suffering_sentient _ _ _ h := absurd trivial h
  consents _ _ _ := False
  consents_party _ _ _ h := h.elim
  welfare_eq _ _ _ := rfl
  good_mono_share _ e := E.G_mono_share e
  good_mono_env _ x := E.G_mono_env x
  use_nonneg l _ p n := by
    split_ifs
    exacts [(E.share_nonneg l n).trans (E.share_le_use l n), le_rfl]
  env_nonneg l _ p n := by
    unfold envE
    split_ifs
    exacts [E.env_nonneg l n, E.e0_nonneg]
  env_step l _ p n := by
    unfold envE
    split_ifs <;> simp [envPath]
  regen_mono p := by
    split_ifs
    exacts [E.R_mono, monotone_id]
  share_nonneg l _ b := E.share_nonneg l b
  budget l _ p n g hg := by
    split_ifs with hp
    · calc ∑ b ∈ g, E.share l b ≤ ∑ b ∈ ({n} : Finset ℕ), E.share l b :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun b hb => Finset.mem_singleton.2 (hg b hb).2)
              (fun b _ _ => E.share_nonneg l b)
        _ = E.share l n := Finset.sum_singleton _ _
        _ ≤ E.use l n := E.share_le_use l n
    · exact (Finset.sum_eq_zero fun b hb => absurd (hg b hb).1.symm hp).le
  Action := Unit
  act _ _ _ := ()
  payoffIf l _ b _ := E.G (E.share l b) (envE E l .earth b) - 0
  malice _ _ _ := 0
  malice_nonneg _ _ _ := le_rfl
  malice_good _ _ _ _ := rfl
  payoff_act _ _ _ := (add_zero _).symm
  selfish _ _ := True
  self_interest _ _ _ _ _ _ := le_rfl
  mostly_selfish _ _ := by simp
  holds _ _ _ := True
  free _ _ _ := True
  Measure := Unit
  inForce _ _ := False
  without l _ := l
  without_feasible _ _ hl _ := hl
  Office := Unit
  Act := Unit
  coercive _ := False
  checks _ _ _ := True
  needs _ _ := Set.univ
  power _ _ _ _ := 0
  power_nonneg _ _ _ _ := le_rfl
  power_total _ _ _ _ := by simp
  Level := Unit
  Task := Unit
  smaller _ _ := False
  scope _ := Set.univ
  affected _ := Set.univ
  able _ _ := True
  assigned _ _ := ()
  smaller_scope _ _ h := h.elim
  smaller_irrefl _ h := h
  able_scope _ _ _ := subset_rfl

/-- Earth's environment under a law of an Earth economy follows the law's path. -/
theorem econ_env (E : Economy) (l : E.Law) (s : Fin 2) (n : ℕ) :
    (econ E).env l s .earth n = envPath E.R E.e0 (E.use l) n := by
  simp [envE]

/-- A generation's welfare under a law of an Earth economy: `G` of its share and its environment. -/
theorem econ_welfare (E : Economy) (l : E.Law) (s : Fin 2) (n : ℕ) :
    (econ E).welfare l s n = E.G (E.share l n) (envPath E.R E.e0 (E.use l) n) := by
  simp [envE]

/-- Earth's environment regrows by the economy's `R`. -/
theorem econ_regen (E : Economy) : (econ E).regen .earth = E.R := by simp

/-- The present state of Earth's environment is the economy's `e0`, whatever the law. -/
theorem econ_present (E : Economy) (l : E.Law) (s : Fin 2) : (econ E).env l s .earth 0 = E.e0 := by
  simp [envE, envPath]

/-- Every Earth economy satisfies the premise `OneEarth`. -/
theorem oneEarth_econ (E : Economy) : OneEarth (econ E) :=
  ⟨Function.bijective_id, fun _ => rfl, fun _ _ => rfl, ⟨0⟩⟩

/-- The positions up to the horizon `T` are the generations `0, …, T`. -/
theorem upto_earth (T : ℕ) : earthWorld.upto T = range (T + 1) := by
  ext b
  rw [World.mem_upto, Finset.mem_range]
  exact (fun k : ℕ => show k ≤ T ↔ k < T + 1 by omega) b

/-- A chooser's value of a law of an Earth economy: twice (two equally likely states) the sum of the chooser's
valuation of each generation's welfare. -/
theorem econ_value (E : Economy) (T : ℕ) (φ : ℝ → ℝ) (l : E.Law) :
    (econ E).value T φ l = 2 * ∑ n ∈ range (T + 1), φ (E.G (E.share l n) (envPath E.R E.e0 (E.use l) n)) := by
  simp [Contract.value, upto_earth, envE]

/-! ### The dip economy: every premise holds, and strong E4 still does not follow -/

/-- What each generation takes in the dip economy. `true` is the sustaining law: every generation takes the regrowth,
1. `false` is the dip law: generation 0 takes 2, generations 1 and 2 take nothing, every later generation takes 1. -/
def useDip : Bool → ℕ → ℝ
  | true, _ => 1
  | false, 0 => 2
  | false, 1 => 0
  | false, 2 => 0
  | false, _ + 3 => 1

/-- No generation takes a negative amount in the dip economy. -/
theorem useDip_nonneg (l : Bool) (n : ℕ) : 0 ≤ useDip l n := by
  rcases l with _ | _ <;> rcases n with _ | _ | _ | n <;> norm_num [useDip]

/-- Under the sustaining law of the dip economy the environment stays at 2. -/
theorem envDip_true (n : ℕ) : envPath (fun e => e + 1) 2 (useDip true) n = 2 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [envPath, ih]; norm_num [useDip]

/-- Under the dip law the environment stands at 3 from generation 3 on. -/
theorem envDip_false (n : ℕ) : envPath (fun e => e + 1) 2 (useDip false) (n + 3) = 3 := by
  induction n with
  | zero => norm_num [envPath, useDip]
  | succ n ih =>
    rw [show n + 1 + 3 = (n + 3) + 1 by ring, envPath, ih]
    norm_num [useDip]

/-- The environment is never negative in the dip economy. -/
theorem envDip_nonneg (l : Bool) (n : ℕ) : 0 ≤ envPath (fun e => e + 1) 2 (useDip l) n := by
  rcases l with _ | _
  · rcases n with _ | _ | _ | n
    · norm_num [envPath]
    · norm_num [envPath, useDip]
    · norm_num [envPath, useDip]
    · rw [envDip_false]; norm_num
  · rw [envDip_true]; norm_num

/-- **The dip economy.** The environment starts at 2 and regrows by 1 each generation; welfare is what a generation
receives plus the environment it lives in (`x + e`). The sustaining law keeps the environment at 2 and gives every
generation 3. The dip law takes 2 at once: the environment dips to 1 in generation 1, then generations 1 and 2 take
nothing, and from generation 3 on it stands at 3 and every generation has 4. -/
noncomputable abbrev dipE : Economy where
  Law := Bool
  feasible := Set.univ
  R e := e + 1
  R_mono _ _ h := by simpa using h
  G x e := x + e
  G_mono_share _ _ _ h := by simpa using h
  G_mono_env _ _ _ h := by simpa using h
  e0 := 2
  e0_nonneg := by norm_num
  use := useDip
  share := useDip
  share_nonneg := useDip_nonneg
  share_le_use _ _ := le_rfl
  env_nonneg := envDip_nonneg

/-- The sustaining law gives every generation 3. -/
theorem dip_welfare_true (s : Fin 2) (n : ℕ) : (econ dipE).welfare true s n = 3 := by
  rw [econ_welfare]
  show useDip true n + envPath (fun e => e + 1) 2 (useDip true) n = 3
  rw [envDip_true]
  norm_num [useDip]

/-- The dip law gives generation 1 only 1. -/
theorem dip_welfare_false_one (s : Fin 2) : (econ dipE).welfare false s 1 = 1 := by
  rw [econ_welfare]
  show useDip false 1 + envPath (fun e => e + 1) 2 (useDip false) 1 = 1
  norm_num [envPath, useDip]

/-- The sustaining law's total welfare over `m` generations is `3 m`. -/
theorem dip_sum_true (m : ℕ) :
    ∑ n ∈ range m, dipE.G (dipE.share true n) (envPath dipE.R dipE.e0 (dipE.use true) n) = 3 * m := by
  have h : ∀ n, dipE.G (dipE.share true n) (envPath dipE.R dipE.e0 (dipE.use true) n) = 3 := fun n => by
    show useDip true n + envPath (fun e => e + 1) 2 (useDip true) n = 3
    rw [envDip_true]
    norm_num [useDip]
  rw [Finset.sum_congr rfl fun n _ => h n, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-- The dip law's total welfare over generations `0, …, k + 2` is `4 k + 7`. -/
theorem dip_sum_false (k : ℕ) :
    ∑ n ∈ range (k + 2 + 1), dipE.G (dipE.share false n) (envPath dipE.R dipE.e0 (dipE.use false) n) =
      4 * k + 7 := by
  induction k with
  | zero =>
    show ∑ n ∈ range 3, (useDip false n + envPath (fun e => e + 1) 2 (useDip false) n) = 4 * ((0 : ℕ) : ℝ) + 7
    norm_num [Finset.sum_range_succ, envPath, useDip]
  | succ k ih =>
    rw [show k + 1 + 2 + 1 = (k + 2 + 1) + 1 by ring, Finset.sum_range_succ, ih]
    show 4 * (k : ℝ) + 7 + (useDip false (k + 3) + envPath (fun e => e + 1) 2 (useDip false) (k + 3)) =
      4 * ((k + 1 : ℕ) : ℝ) + 7
    rw [envDip_false]
    norm_num [useDip]
    ring

/-- **The utilitarian prefers the dip.** In the dip economy the utilitarian chooser strictly prefers the dip law to the
sustaining law over every long enough horizon: the later generations gain more than generations 1 and 2 lose. -/
theorem dip_utilitarian_prefers_dip :
    ∀ᶠ T in atTop, (econ dipE).value T id true < (econ dipE).value T id false := by
  refine (eventually_ge_atTop 5).mono fun T hT => ?_
  obtain ⟨k, rfl⟩ : ∃ k, T = k + 2 := ⟨T - 2, by omega⟩
  rw [econ_value, econ_value]
  simp only [id]
  rw [dip_sum_true, dip_sum_false]
  have hk : (3 : ℝ) ≤ k := by exact_mod_cast (show 3 ≤ k by omega)
  push_cast
  linarith

/-- In the dip economy the dip law is justified: the sustaining law is not superior to it, since the utilitarian
strictly prefers the dip. -/
theorem dip_justified : (econ dipE).Justified false := by
  refine ⟨Set.mem_univ _, fun l' _ hsup => ?_⟩
  cases l'
  · exact Contract.not_superior_of_le (fun _ _ => le_rfl) hsup
  · obtain ⟨T, h1, h2⟩ := ((hsup.1.apply id chooser_id).and dip_utilitarian_prefers_dip).exists
    exact absurd h1 (not_le.2 h2)

/-- In the dip economy the sustaining law guarantees every generation 3. -/
theorem dip_floor : ∀ s b, (3 : ℝ) ≤ (econ dipE).welfare true s b :=
  fun s b => (dip_welfare_true s b).ge

/-- In the dip economy the sustaining law is justified too: the dip leaves generation 1 below 3, so the dip law is
not superior to it (`not_superior_of_floor`). -/
theorem dip_sustain_justified : (econ dipE).Justified true := by
  refine ⟨Set.mem_univ _, fun l' _ hsup => ?_⟩
  cases l'
  · exact not_superior_of_floor dip_floor ⟨0, 1, by rw [dip_welfare_false_one]; norm_num⟩ hsup
  · exact Contract.not_superior_of_le (fun _ _ => le_rfl) hsup

/-- The present state of the environment in the dip economy is 2. -/
theorem dip_present : ∀ l s, (econ dipE).env l s .earth 0 = 2 := econ_present dipE

/-- In the dip economy the environment matters enough at its present state 2: the tangents hold with `t = 3`,
`a = 1`, `c = 1`, `ρ = 1`, and the margin is `1`. -/
theorem dip_mattersEnough : MattersEnough (econ dipE) 2 3 1 1 1 where
  tangents :=
    { a_nonneg := zero_le_one
      good_le := fun b x e _ _ => by
        rw [econ_regen]
        show x + e ≤ 3 + 1 * (x - ((2 + 1) - 2)) + 1 * (e - 2)
        linarith
      regen_le := fun e _ => by
        rw [econ_regen]
        show e + 1 ≤ (2 + 1) + 1 * (e - 2)
        linarith }
  margin := by norm_num

/-- The dip law lets the environment fall below its present state (it is 1 in generation 1). -/
theorem dip_not_protectsEnv : ¬ (econ dipE).ProtectsEnv false := by
  intro h
  have h1 := h 0 1
  rw [econ_env, econ_env] at h1
  change envPath (fun e : ℝ => e + 1) 2 (useDip false) 0 ≤ envPath (fun e : ℝ => e + 1) 2 (useDip false) 1 at h1
  norm_num [envPath, useDip] at h1

/-- **Strong E4 is not derivable for every chooser.** In the dip economy every premise of the derivation holds
(`OneEarth`, the present state fixed at 2, `MattersEnough` at 2 with margin 1, a feasible law guaranteeing the
sustainable welfare 3), and yet a justified law lets the environment fall below its present state. -/
theorem strong_E4_not_derivable :
    OneEarth (econ dipE) ∧ (∀ l s, (econ dipE).env l s .earth 0 = 2) ∧ MattersEnough (econ dipE) 2 3 1 1 1 ∧
      true ∈ (econ dipE).feasible ∧ (∀ s b, (3 : ℝ) ≤ (econ dipE).welfare true s b) ∧
      (econ dipE).Justified false ∧ ¬ (econ dipE).ProtectsEnv false :=
  ⟨oneEarth_econ _, dip_present, dip_mattersEnough, Set.mem_univ _, dip_floor, dip_justified,
    dip_not_protectsEnv⟩

/-- **Maximin rejects the dip.** In the dip economy the dip law is not maximin-optimal (every maximin-optimal law
protects the environment in the strong sense). -/
theorem dip_not_maximinOptimal : ¬ MaximinOptimal (econ dipE) false := fun h =>
  dip_not_protectsEnv (protectsEnv_of_maximinOptimal (oneEarth_econ _) dip_present dip_mattersEnough one_pos
    (Set.mem_univ true) dip_floor h)

/-- **The premises of the derivation are consistent**: in the dip economy they all hold, and the sustaining law is
justified, protects the environment in the strong sense, and is maximin-optimal. -/
theorem premises_consistent :
    OneEarth (econ dipE) ∧ MattersEnough (econ dipE) 2 3 1 1 1 ∧ (econ dipE).Justified true ∧
      (econ dipE).ProtectsEnv true ∧ MaximinOptimal (econ dipE) true :=
  ⟨oneEarth_econ _, dip_mattersEnough, dip_sustain_justified,
    protectsEnv_of_floor (oneEarth_econ _) dip_present dip_mattersEnough one_pos dip_floor,
    maximinOptimal_of_sustainable (oneEarth_econ _) dip_present dip_mattersEnough one_pos (Set.mem_univ _)
      dip_floor⟩

/-! ### The unrestrained economy: the sustaining law must be feasible -/

/-- What the one feasible law of the unrestrained economy takes: 2 in generation 0, then the regrowth 1 forever. -/
noncomputable def useOnly (n : ℕ) : ℝ := if n = 0 then 2 else 1

/-- Under that law the environment stands at 1 from generation 1 on. -/
theorem envOnly (n : ℕ) : envPath (fun e => e + 1) 2 useOnly (n + 1) = 1 := by
  induction n with
  | zero => norm_num [envPath, useOnly]
  | succ n ih => rw [envPath, ih]; norm_num [useOnly]

/-- **The unrestrained economy.** As the dip economy (the environment starts at 2 and regrows by 1; welfare `x + e`),
but the only feasible law lets generation 0 take 2, and every later generation the regrowth: no law restraining
generation 0 is feasible. -/
noncomputable abbrev onlyE : Economy where
  Law := Unit
  feasible := Set.univ
  R e := e + 1
  R_mono _ _ h := by simpa using h
  G x e := x + e
  G_mono_share _ _ _ h := by simpa using h
  G_mono_env _ _ _ h := by simpa using h
  e0 := 2
  e0_nonneg := by norm_num
  use _ := useOnly
  share _ := useOnly
  share_nonneg _ n := by unfold useOnly; split_ifs <;> norm_num
  share_le_use _ _ := le_rfl
  env_nonneg _ n := by
    rcases n with _ | n
    · norm_num [envPath]
    · rw [envOnly]; norm_num

/-- **The sustaining law must be feasible.** In the unrestrained economy every other premise holds (`OneEarth`, the
present state fixed at 2, `MattersEnough` at 2 with margin 1), but no feasible law guarantees the sustainable welfare
3; the only law is justified, and it runs the environment down for good. -/
theorem sustain_needed :
    OneEarth (econ onlyE) ∧ (∀ l s, (econ onlyE).env l s .earth 0 = 2) ∧ MattersEnough (econ onlyE) 2 3 1 1 1 ∧
      (¬ ∃ l ∈ (econ onlyE).feasible, ∀ s b, (3 : ℝ) ≤ (econ onlyE).welfare l s b) ∧
      (econ onlyE).Justified () ∧ ¬ ProtectsEnvForGood (econ onlyE) () := by
  refine ⟨oneEarth_econ _, econ_present onlyE, ⟨⟨zero_le_one, fun b x e _ _ => ?_, fun e _ => ?_⟩, by norm_num⟩,
    fun ⟨l, _, h⟩ => ?_, ⟨Set.mem_univ _, fun l' _ => ?_⟩, fun h => h ⟨1, one_pos, fun s => ?_⟩⟩
  · rw [econ_regen]
    show x + e ≤ 3 + 1 * (x - ((2 + 1) - 2)) + 1 * (e - 2)
    linarith
  · rw [econ_regen]
    show e + 1 ≤ (2 + 1) + 1 * (e - 2)
    linarith
  · have h1 := h 0 1
    rw [econ_welfare] at h1
    change (3 : ℝ) ≤ useOnly 1 + envPath (fun e => e + 1) 2 useOnly (0 + 1) at h1
    rw [envOnly] at h1
    norm_num [useOnly] at h1
  · cases l'
    exact Contract.not_superior_of_le fun _ _ => le_rfl
  · refine (eventually_ge_atTop 1).mono fun n hn => ?_
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [econ_env, econ_env]
    change envPath (fun e : ℝ => e + 1) 2 useOnly (k + 1) ≤ envPath (fun e : ℝ => e + 1) 2 useOnly 0 - 1
    rw [envOnly]
    norm_num [envPath]

/-! ### The fishery: the environment matters, but not enough at its present state -/

/-- What each generation takes in the fishery: `true` (protect) takes nothing; `false` (draw down) takes 1. -/
def useFish : Bool → ℕ → ℝ
  | true, _ => 0
  | false, _ => 1

/-- `min (2·2) 2 = 2`: at carrying capacity the fishery does not grow. -/
theorem min_two_two : min (2 * (2 : ℝ)) 2 = 2 := by norm_num [min_def]

/-- `min (2·1) 2 = 2`: at the golden-rule level the fishery doubles. -/
theorem min_two_one : min (2 * (1 : ℝ)) 2 = 2 := by norm_num [min_def]

/-- Under the protecting law the fish stock stays at 2. -/
theorem envFish_true (n : ℕ) : envPath (fun e => min (2 * e) 2) 2 (useFish true) n = 2 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [envPath, ih, min_two_two]; norm_num [useFish]

/-- Under the drawing-down law the fish stock stands at 1 from generation 1 on. -/
theorem envFish_false (n : ℕ) : envPath (fun e => min (2 * e) 2) 2 (useFish false) (n + 1) = 1 := by
  induction n with
  | zero => rw [envPath, envPath, min_two_two]; norm_num [useFish]
  | succ n ih => rw [envPath, ih, min_two_one]; norm_num [useFish]

/-- The fish stock is never negative. -/
theorem envFish_nonneg (l : Bool) (n : ℕ) : 0 ≤ envPath (fun e => min (2 * e) 2) 2 (useFish l) n := by
  rcases l with _ | _
  · rcases n with _ | n
    · norm_num [envPath]
    · rw [envFish_false]; norm_num
  · rw [envFish_true]; norm_num

/-- **The fishery.** The environment (a fish stock, say) starts at its carrying capacity 2, where it does not
regrow: it regrows to `min (2e) 2`, so net regrowth is largest at 1. Welfare is what a generation receives plus half
the environment it lives in (`x + e/2`): the environment matters to every generation. The protecting law takes
nothing and keeps the stock at 2 (every generation has 1); the drawing-down law takes 1 every generation, so the stock
stands at 1 from generation 1 on (generation 0 has 2, every later one 3/2). -/
noncomputable abbrev fishE : Economy where
  Law := Bool
  feasible := Set.univ
  R e := min (2 * e) 2
  R_mono a b h := by dsimp only; exact min_le_min_right 2 (by linarith)
  G x e := x + e / 2
  G_mono_share _ _ _ h := by dsimp only; linarith
  G_mono_env _ _ _ h := by dsimp only; linarith
  e0 := 2
  e0_nonneg := by norm_num
  use := useFish
  share := useFish
  share_nonneg l _ := by cases l <;> norm_num [useFish]
  share_le_use _ _ := le_rfl
  env_nonneg := envFish_nonneg

/-- The protecting law gives every generation 1. -/
theorem fish_welfare_true (s : Fin 2) (n : ℕ) : (econ fishE).welfare true s n = 1 := by
  rw [econ_welfare]
  show useFish true n + envPath (fun e => min (2 * e) 2) 2 (useFish true) n / 2 = 1
  rw [envFish_true]
  norm_num [useFish]

/-- The drawing-down law gives every generation at least 3/2. -/
theorem fish_welfare_false (s : Fin 2) (n : ℕ) : 3 / 2 ≤ (econ fishE).welfare false s n := by
  rw [econ_welfare]
  show 3 / 2 ≤ useFish false n + envPath (fun e => min (2 * e) 2) 2 (useFish false) n / 2
  rcases n with _ | n
  · norm_num [envPath, useFish]
  · rw [envFish_false]; norm_num [useFish]

/-- In the fishery, drawing the stock down makes every generation better off than protecting it. -/
theorem fish_paretoBetter : (econ fishE).ParetoBetter false true := by
  refine ⟨fun s b => ?_, 0, 0, ?_⟩
  · rw [fish_welfare_true]; exact (by norm_num : (1 : ℝ) ≤ 3 / 2).trans (fish_welfare_false s b)
  · rw [fish_welfare_true]; exact lt_of_lt_of_le (by norm_num : (1 : ℝ) < 3 / 2) (fish_welfare_false 0 0)

/-- The present state of the fishery is 2. -/
theorem fish_present : ∀ l s, (econ fishE).env l s .earth 0 = 2 := econ_present fishE

/-- The drawing-down law runs the fishery down for good below its present state (by 1, from generation 1 on). -/
theorem fish_not_forGood : ¬ ProtectsEnvForGood (econ fishE) false := by
  refine fun h => h ⟨1, one_pos, fun s => (eventually_ge_atTop 1).mono fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [econ_env, econ_env]
  change envPath (fun e : ℝ => min (2 * e) 2) 2 (useFish false) (k + 1) ≤
    envPath (fun e : ℝ => min (2 * e) 2) 2 (useFish false) 0 - 1
  rw [envFish_false]
  norm_num [envPath]

/-- In the fishery the tangents hold at the present state 2 (with `t = 1`, `a = 1`, `c = 1/2`, `ρ = 0`), but the
margin `a (ρ - 1) + c = -1/2` is negative: the environment matters, but not enough there. -/
theorem fish_tangents_two : Tangents (econ fishE) 2 1 1 (1 / 2) 0 ∧ 1 * (0 - 1) + 1 / 2 < (0 : ℝ) := by
  refine ⟨⟨zero_le_one, fun b x e _ _ => ?_, fun e _ => ?_⟩, by norm_num⟩
  · rw [econ_regen]
    show x + e / 2 ≤ 1 + 1 * (x - (min (2 * 2) 2 - 2)) + 1 / 2 * (e - 2)
    rw [min_two_two]
    linarith
  · rw [econ_regen]
    show min (2 * e) 2 ≤ min (2 * 2) 2 + 0 * (e - 2)
    rw [min_two_two]
    have := min_le_right (2 * e) (2 : ℝ)
    linarith

/-- **(b) The premise is needed (the fishery).** In a world where every axiom holds and the environment matters to
every generation, but at its present state the margin is negative: the law that draws the environment down for good
is justified, and the law that protects it is not justified (the veil rejects protection). -/
theorem premise_needed_fishery :
    OneEarth (econ fishE) ∧ (∀ l s, (econ fishE).env l s .earth 0 = 2) ∧
      (Tangents (econ fishE) 2 1 1 (1 / 2) 0 ∧ 1 * (0 - 1) + 1 / 2 < (0 : ℝ)) ∧
      (econ fishE).Justified false ∧ ¬ ProtectsEnvForGood (econ fishE) false ∧ ¬ (econ fishE).ProtectsEnv false ∧
      ¬ (econ fishE).Justified true := by
  refine ⟨oneEarth_econ _, fish_present, fish_tangents_two, ⟨Set.mem_univ _, fun l' _ hsup => ?_⟩,
    fish_not_forGood, fun h => fish_not_forGood (protectsEnvForGood_of_protectsEnv (oneEarth_econ fishE).nonempty h),
    fun h => h.2 false (Set.mem_univ _) (Contract.superior_of_paretoBetter fish_paretoBetter)⟩
  cases l'
  · exact Contract.not_superior_of_le (fun _ _ => le_rfl) hsup
  · exact Contract.not_superior_of_le fish_paretoBetter.1 hsup

/-- In the fishery the environment matters enough at the golden-rule level 1: the tangents hold with `t = 3/2`,
`a = 1`, `c = 1/2`, `ρ = 2`, and the margin is `3/2`. -/
theorem fish_mattersEnough_one : MattersEnough (econ fishE) 1 (3 / 2) 1 (1 / 2) 2 where
  tangents :=
    { a_nonneg := zero_le_one
      good_le := fun b x e _ _ => by
        rw [econ_regen]
        show x + e / 2 ≤ 3 / 2 + 1 * (x - (min (2 * 1) 2 - 1)) + 1 / 2 * (e - 1)
        rw [min_two_one]
        linarith
      regen_le := fun e _ => by
        rw [econ_regen]
        show min (2 * e) 2 ≤ min (2 * 1) 2 + 2 * (e - 1)
        rw [min_two_one]
        have := min_le_left (2 * e) (2 : ℝ)
        linarith }
  margin := by norm_num

/-- **Exactly where the veil protects (the fishery).** In the fishery no justified law keeps the environment below
the golden-rule level 1 by a fixed margin from some generation on: the veil protects it down to 1 and no further. -/
theorem fishery_protected_down_to_one (l : Bool) (h : (econ fishE).Justified l) :
    ¬ ∃ δ > 0, ∀ s, ∀ᶠ n in atTop, (econ fishE).env l s .earth n ≤ 1 - δ :=
  justified_not_below_for_good (oneEarth_econ _) fish_mattersEnough_one (Set.mem_univ false)
    fish_welfare_false h

/-- **E4 as a hard constraint conflicts with the veil (the fishery).** Ranked above the veil, E4 makes the contract
choose the protecting law (it is the contract's choice among the laws satisfying E4), and the veil rejects that law:
drawing the stock down is better for every generation. -/
theorem fishery_E4_constraint_conflicts :
    (econ fishE).JustifiedWithin {l | (econ fishE).ProtectsEnv l} true ∧ ¬ (econ fishE).Justified true := by
  have hprot : (econ fishE).ProtectsEnv true := fun s n => by
    rw [econ_env, econ_env]
    change envPath (fun e : ℝ => min (2 * e) 2) 2 (useFish true) 0 ≤
      envPath (fun e : ℝ => min (2 * e) 2) 2 (useFish true) n
    rw [envFish_true, envFish_true]
  refine ⟨⟨Set.mem_univ _, hprot, fun l' _ hl' => ?_⟩, premise_needed_fishery.2.2.2.2.2.2⟩
  cases l'
  · exact absurd hl' premise_needed_fishery.2.2.2.2.2.1
  · exact Contract.not_superior_of_le fun _ _ => le_rfl

/-! ### An exhaustible environment that does not matter: margin zero -/

/-- What each generation takes from an exhaustible environment: `true` takes nothing, `false` takes all of it (1) in
generation 0. -/
def useEx : Bool → ℕ → ℝ
  | true, _ => 0
  | false, 0 => 1
  | false, _ + 1 => 0

/-- No generation takes a negative amount from the exhaustible environment. -/
theorem useEx_nonneg (l : Bool) (n : ℕ) : 0 ≤ useEx l n := by
  rcases l with _ | _ <;> rcases n with _ | n <;> norm_num [useEx]

/-- Under the protecting law the exhaustible environment stays at 1. -/
theorem envEx_true (n : ℕ) : envPath (fun e => e) 1 (useEx true) n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [envPath, ih]; norm_num [useEx]

/-- Under the exhausting law nothing is left from generation 1 on. -/
theorem envEx_false (n : ℕ) : envPath (fun e => e) 1 (useEx false) (n + 1) = 0 := by
  induction n with
  | zero => norm_num [envPath, useEx]
  | succ n ih => rw [envPath, ih]; norm_num [useEx]

/-- The exhaustible environment is never negative. -/
theorem envEx_nonneg (l : Bool) (n : ℕ) : 0 ≤ envPath (fun e => e) 1 (useEx l) n := by
  rcases l with _ | _
  · rcases n with _ | n
    · norm_num [envPath]
    · rw [envEx_false]
  · rw [envEx_true]; norm_num

/-- **An exhaustible environment that does not matter.** It starts at 1 and never regrows; welfare is what a
generation receives (`x`), whatever the environment. Taking all of it at once (`false`) makes generation 0 better off
and nobody worse off. -/
noncomputable abbrev exE : Economy where
  Law := Bool
  feasible := Set.univ
  R e := e
  R_mono _ _ h := h
  G x _ := x
  G_mono_share _ _ _ h := h
  G_mono_env _ _ _ _ := le_rfl
  e0 := 1
  e0_nonneg := zero_le_one
  use := useEx
  share := useEx
  share_nonneg := useEx_nonneg
  share_le_use _ _ := le_rfl
  env_nonneg := envEx_nonneg

/-- In the exhaustible economy a generation's welfare is what it takes. -/
theorem ex_welfare (l : Bool) (s : Fin 2) (n : ℕ) : (econ exE).welfare l s n = useEx l n := by
  rw [econ_welfare]

/-- **(b) The premise is needed (an exhaustible environment that does not matter).** The tangents hold at the
present state 1 (`t = 0`, `a = 1`, `c = 0`, `ρ = 1`) with margin exactly 0, and the law that exhausts the environment
at once is justified while the law that protects it is not. -/
theorem premise_needed_exhaustible :
    OneEarth (econ exE) ∧ (∀ l s, (econ exE).env l s .earth 0 = 1) ∧
      Tangents (econ exE) 1 0 1 0 1 ∧ (1 : ℝ) * (1 - 1) + 0 = 0 ∧
      (econ exE).Justified false ∧ ¬ ProtectsEnvForGood (econ exE) false ∧ ¬ (econ exE).Justified true := by
  have hle : ∀ s b, (econ exE).welfare true s b ≤ (econ exE).welfare false s b := fun s b => by
    rw [ex_welfare, ex_welfare]
    rcases b with _ | b <;> norm_num [useEx]
  have hpb : (econ exE).ParetoBetter false true :=
    ⟨hle, 0, 0, by rw [ex_welfare, ex_welfare]; norm_num [useEx]⟩
  refine ⟨oneEarth_econ _, econ_present exE, ⟨le_rfl.trans zero_le_one, fun b x e _ _ => ?_, fun e _ => ?_⟩,
    by norm_num, ⟨Set.mem_univ _, fun l' _ hsup => ?_⟩, fun h => h ⟨1, one_pos, fun s => ?_⟩,
    fun h => h.2 false (Set.mem_univ _) (Contract.superior_of_paretoBetter hpb)⟩
  · rw [econ_regen]
    show x ≤ 0 + 1 * (x - (1 - 1)) + 0 * (e - 1)
    linarith
  · rw [econ_regen]
    show e ≤ 1 + 1 * (e - 1)
    linarith
  · cases l'
    · exact Contract.not_superior_of_le (fun _ _ => le_rfl) hsup
    · exact Contract.not_superior_of_le hle hsup
  · refine (eventually_ge_atTop 1).mono fun n hn => ?_
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [econ_env, econ_env]
    change envPath (fun e : ℝ => e) 1 (useEx false) (k + 1) ≤ envPath (fun e : ℝ => e) 1 (useEx false) 0 - 1
    rw [envEx_false]
    norm_num [envPath]

/-! ### (d) The waste worlds -/

/-- **The waste economies.** The environment starts at 1 and never regrows. Nobody receives anything under either
law. The frugal law (`true`) takes nothing; the wasteful law (`false`) takes 1 in generation 0 and gives it to no
being. Welfare is `x + k e`: with `k = 0` later generations do not gain from what is left. The feasible laws are
`F`. -/
noncomputable abbrev wasteE (k : ℝ) (hk : 0 ≤ k) (F : Set Bool) : Economy where
  Law := Bool
  feasible := F
  R e := e
  R_mono _ _ h := h
  G x e := x + k * e
  G_mono_share _ _ _ h := by dsimp only; linarith
  G_mono_env _ _ _ h := by dsimp only; nlinarith
  e0 := 1
  e0_nonneg := zero_le_one
  use := useEx
  share _ _ := 0
  share_nonneg _ _ := le_rfl
  share_le_use := useEx_nonneg
  env_nonneg := envEx_nonneg

/-- In the waste economies no law gives anything out. -/
theorem waste_taken (k : ℝ) (hk : 0 ≤ k) (F : Set Bool) (l : Bool) (s : Fin 2) (p : Place) (n : ℕ) :
    taken (econ (wasteE k hk F)) l s p n = 0 :=
  Finset.sum_eq_zero fun _ _ => rfl

/-- The wasteful law takes 1 from the environment in generation 0. -/
theorem waste_use (k : ℝ) (hk : 0 ≤ k) (F : Set Bool) (s : Fin 2) :
    (econ (wasteE k hk F)).use false s .earth 0 = 1 := by
  show (if Place.earth = Place.earth then useEx false 0 else 0) = 1
  simp [useEx]

/-- The wasteful law takes from the environment more than it gives out. -/
theorem waste_wastes (k : ℝ) (hk : 0 ≤ k) (F : Set Bool) (s : Fin 2) :
    taken (econ (wasteE k hk F)) false s .earth 0 < (econ (wasteE k hk F)).use false s .earth 0 := by
  rw [waste_taken, waste_use]
  exact one_pos

/-- In the waste economies with both laws feasible, waste is avoidable: the frugal law is every law's frugal twin. -/
theorem waste_frugal (k : ℝ) (hk : 0 ≤ k) : Frugal (econ (wasteE k hk Set.univ)) := by
  intro l _
  refine ⟨true, Set.mem_univ _, fun _ _ => rfl, fun _ _ => rfl, fun s p => ?_, fun s p n => ?_⟩
  · show envE _ true p 0 = envE _ l p 0
    simp [envE, envPath]
  · rw [waste_taken]
    have hu : (econ (wasteE k hk Set.univ)).use true s p n = 0 := by
      show (if p = .earth then useEx true n else 0) = 0
      simp [useEx]
    rw [hu]
    exact ⟨(econ (wasteE k hk Set.univ)).use_nonneg l s p n, id⟩

/-- With `k = 1`, every later generation gains from the environment that is left. -/
theorem waste_laterGain (F : Set Bool) : LaterGain (econ (wasteE 1 zero_le_one F)) .earth := fun n =>
  ⟨n + 1, rfl, rfl, fun x a b h => by
    show x + 1 * a < x + 1 * b
    linarith⟩

/-- **(d) The later-gain premise is needed.** Where later generations do not gain from what is left (`k = 0`),
waste is avoidable (`Frugal` holds) and yet the wasteful law is justified. -/
theorem waste_needs_laterGain :
    Frugal (econ (wasteE 0 le_rfl Set.univ)) ∧ ¬ LaterGain (econ (wasteE 0 le_rfl Set.univ)) .earth ∧
      (econ (wasteE 0 le_rfl Set.univ)).Justified false ∧
      taken (econ (wasteE 0 le_rfl Set.univ)) false 0 .earth 0 <
        (econ (wasteE 0 le_rfl Set.univ)).use false 0 .earth 0 := by
  have hw : ∀ l s b, (econ (wasteE 0 le_rfl Set.univ)).welfare l s b = 0 := fun l s b => by
    rw [econ_welfare]
    show (0 : ℝ) + 0 * _ = 0
    ring
  refine ⟨waste_frugal 0 le_rfl, fun h => ?_, ⟨Set.mem_univ _, fun l' _ => Contract.not_superior_of_le
    fun s b => by rw [hw, hw]⟩, waste_wastes _ _ _ 0⟩
  obtain ⟨b, -, -, hb⟩ := h 0
  have := hb 0 (zero_lt_one : (0 : ℝ) < 1)
  change (0 : ℝ) + 0 * 0 < 0 + 0 * 1 at this
  norm_num at this

/-- **(d) The frugality premise is needed.** Where the wasteful law is the only feasible law, later generations gain
from what is left and yet the wasteful law is justified: waste is not avoidable. -/
theorem waste_needs_frugal :
    ¬ Frugal (econ (wasteE 1 zero_le_one {false})) ∧ LaterGain (econ (wasteE 1 zero_le_one {false})) .earth ∧
      (econ (wasteE 1 zero_le_one {false})).Justified false ∧
      taken (econ (wasteE 1 zero_le_one {false})) false 0 .earth 0 <
        (econ (wasteE 1 zero_le_one {false})).use false 0 .earth 0 := by
  refine ⟨fun h => ?_, waste_laterGain _, ⟨rfl, fun l' hl' => ?_⟩, waste_wastes _ _ _ 0⟩
  · obtain ⟨l', hl', -, -, -, hu⟩ := h false rfl
    rw [Set.mem_singleton_iff] at hl'
    subst hl'
    exact lt_irrefl _ ((hu 0 .earth 0).2 (waste_wastes _ _ _ 0))
  · rw [Set.mem_singleton_iff] at hl'
    subst hl'
    exact Contract.not_superior_of_le fun _ _ => le_rfl

/-- **(d) The premises are consistent.** With both premises holding, the frugal law is justified and the wasteful law
is not (by `no_waste`). -/
theorem waste_consistent :
    Frugal (econ (wasteE 1 zero_le_one Set.univ)) ∧ LaterGain (econ (wasteE 1 zero_le_one Set.univ)) .earth ∧
      (econ (wasteE 1 zero_le_one Set.univ)).Justified true ∧
      ¬ (econ (wasteE 1 zero_le_one Set.univ)).Justified false := by
  have hle : ∀ l s b, (econ (wasteE 1 zero_le_one Set.univ)).welfare l s b ≤
      (econ (wasteE 1 zero_le_one Set.univ)).welfare true s b := fun l s b => by
    rw [econ_welfare, econ_welfare]
    show (0 : ℝ) + 1 * envPath (fun e => e) 1 (useEx l) b ≤ 0 + 1 * envPath (fun e => e) 1 (useEx true) b
    rw [envEx_true]
    rcases l with _ | _
    · rcases b with _ | b
      · norm_num [envPath]
      · rw [envEx_false]; norm_num
    · rw [envEx_true]
  refine ⟨waste_frugal 1 zero_le_one, waste_laterGain _,
    ⟨Set.mem_univ _, fun l' _ => Contract.not_superior_of_le (hle l')⟩, fun h => ?_⟩
  have := no_waste h (waste_frugal 1 zero_le_one) (waste_laterGain _) 0 0
  rw [waste_use, waste_taken] at this
  norm_num at this

/-! ## 6. One Earth, read per generation: animals beside persons

`OneEarth` (section 3) asks one being per generation with equal chances; with the core's `animal_lower`, no world
meeting it has both a person and an animal (`Lex.Joint.oneEarth_no_animal_with_human`). Here the premise is read per
generation, as `Lex.Joint` asked: each generation is a representative being, whose total weight behind the veil is the
same in every generation, however many beings, of whatever standing, it holds. E4 for good follows as before. -/

/-- **Premise (one Earth, read per generation).** Every being lives on Earth; every generation has at least one
being; every generation carries the same total weight behind the veil (the chances of its beings add up to the same
sum in every generation: a representative being per generation); there is a state of the world. A generation may hold
several beings of different standing, persons and animals among them: what is equal across generations is the
generation's total weight, not each being's chance. -/
structure OneEarthGen (C : Contract W) : Prop where
  on_earth : ∀ b, W.place b = .earth
  gen_surjective : Function.Surjective W.gen
  weight_eq : ∀ n, ∑ b ∈ atGen W .earth n, C.chance b = ∑ b ∈ atGen W .earth 0, C.chance b
  nonempty : Nonempty C.State

/-- The weight of generation `n` behind the veil: the chances of its beings on Earth, added up. Under `OneEarthGen`
it is the same `κ > 0` in every generation. -/
noncomputable def genWeight (C : Contract W) (n : ℕ) : ℝ := ∑ b ∈ atGen W .earth n, C.chance b

/-- Under `OneEarthGen`, every generation weighs what generation 0 weighs. -/
theorem genWeight_eq (hE : OneEarthGen C) (n : ℕ) : genWeight C n = genWeight C 0 := hE.weight_eq n

/-- With every being on Earth, a being belongs to generation `n` on Earth exactly when its generation is `n`. -/
theorem mem_atGen_gen (hE : OneEarthGen C) {n : ℕ} {b : W.Being} : b ∈ atGen W .earth n ↔ W.gen b = n := by
  unfold World.atGen
  rw [Finset.mem_filter, World.mem_upto]
  exact ⟨fun h => h.2.2, fun h => ⟨h.le, hE.on_earth b, h⟩⟩

/-- Under `OneEarthGen`, every generation has positive weight. -/
theorem genWeight_pos (hE : OneEarthGen C) (n : ℕ) : 0 < genWeight C n := by
  obtain ⟨b, hb⟩ := hE.gen_surjective n
  unfold genWeight
  exact Finset.sum_pos (fun b _ => C.chance_pos b) ⟨b, (mem_atGen_gen hE).2 hb⟩

/-- A being's chance is at most its generation's weight: the weights `chance b / κ` are at most 1. -/
theorem chance_le_genWeight {n : ℕ} {b : W.Being} (hb : b ∈ atGen W .earth n) : C.chance b ≤ genWeight C n := by
  unfold genWeight
  exact Finset.single_le_sum (f := C.chance) (fun b _ => (C.chance_pos b).le) hb

/-- With one being per generation, generation `n` on Earth is that being alone. -/
theorem atGen_rep (hE : OneEarth C) (n : ℕ) : atGen W .earth n = {rep hE n} := by
  ext b
  unfold World.atGen
  rw [Finset.mem_filter, World.mem_upto, Finset.mem_singleton]
  constructor
  · rintro ⟨-, -, h⟩
    exact hE.gen_bijective.1 (by rw [h, gen_rep])
  · rintro rfl
    exact ⟨(gen_rep hE n).le, hE.on_earth _, gen_rep hE n⟩

/-- **`OneEarth` implies its per-generation reading.** One being per generation with equal chances is the special
case of `OneEarthGen` in which every generation is a single being. -/
theorem OneEarth.toGen (hE : OneEarth C) : OneEarthGen C where
  on_earth := hE.on_earth
  gen_surjective := hE.gen_bijective.2
  weight_eq n := by
    rw [atGen_rep hE n, atGen_rep hE 0, Finset.sum_singleton, Finset.sum_singleton]
    exact hE.chance_eq _ _
  nonempty := hE.nonempty

/-- **A being's account** (its tangent). Under any law, a being on Earth has welfare above the sustainable level `t`
of at most `a` times its share, less `a` times the net regrowth at `ê`, plus `c` times its generation's environment
above `ê`. -/
theorem being_bound_gen (hE : OneEarthGen C) {ê t a c ρ : ℝ} (hT : Tangents C ê t a c ρ) (l : C.Law)
    (s : C.State) (b : W.Being) :
    C.welfare l s b - t ≤
      a * C.share l s b - a * (C.regen .earth ê - ê) + c * (C.env l s .earth (W.gen b) - ê) := by
  have hw := C.welfare_eq l s b
  rw [hE.on_earth b] at hw
  have hg := hT.good_le b _ _ (C.share_nonneg l s b) (C.env_nonneg l s .earth (W.gen b))
  have hsuf := C.suffering_nonneg l s b
  linarith

/-- **A generation's account.** Under any law, the chance-weighted welfare of generation `n` above the sustainable
level `t` is at most the generation's weight times (the margin times its environment above `ê`, plus `a` times what
the generation runs the environment down). The tangent is summed over the generation's beings; as the weights
`chance b / κ` are at most 1 and shares are never negative, the generation's weighted shares are at most its shares,
which add up to no more than it takes (E3). -/
theorem step_bound_gen (hE : OneEarthGen C) {ê t a c ρ : ℝ} (hT : Tangents C ê t a c ρ) (l : C.Law)
    (s : C.State) (n : ℕ) :
    ∑ b ∈ atGen W .earth n, C.chance b * (C.welfare l s b - t) ≤
      genWeight C n * ((a * (ρ - 1) + c) * (C.env l s .earth n - ê) +
        a * ((C.env l s .earth n - ê) - (C.env l s .earth (n + 1) - ê))) := by
  have h1 : ∀ b ∈ atGen W .earth n, C.chance b * (C.welfare l s b - t) ≤
      genWeight C n * (a * C.share l s b) +
        C.chance b * (c * (C.env l s .earth n - ê) - a * (C.regen .earth ê - ê)) := by
    intro b hb
    have hbb := being_bound_gen hE hT l s b
    rw [(mem_atGen_gen hE).1 hb] at hbb
    have h2 := mul_le_mul_of_nonneg_left hbb (C.chance_pos b).le
    have h3 := mul_le_mul_of_nonneg_right (chance_le_genWeight (C := C) hb)
      (mul_nonneg hT.a_nonneg (C.share_nonneg l s b))
    linarith
  have h4 : ∑ b ∈ atGen W .earth n, C.chance b * (C.welfare l s b - t) ≤
      genWeight C n * (a * ∑ b ∈ atGen W .earth n, C.share l s b) +
        genWeight C n * (c * (C.env l s .earth n - ê) - a * (C.regen .earth ê - ê)) := by
    calc ∑ b ∈ atGen W .earth n, C.chance b * (C.welfare l s b - t)
        ≤ ∑ b ∈ atGen W .earth n, (genWeight C n * (a * C.share l s b) +
            C.chance b * (c * (C.env l s .earth n - ê) - a * (C.regen .earth ê - ê))) :=
          Finset.sum_le_sum h1
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
          congr 1
          exact (Finset.sum_mul _ _ _).symm
  have hbud : ∑ b ∈ atGen W .earth n, C.share l s b ≤ C.use l s .earth n := taken_le_use l s .earth n
  have hstep := C.env_step l s .earth n
  have hr := hT.regen_le _ (C.env_nonneg l s .earth n)
  have h5 : a * ∑ b ∈ atGen W .earth n, C.share l s b ≤
      a * (C.regen .earth ê + ρ * (C.env l s .earth n - ê) - C.env l s .earth (n + 1)) :=
    mul_le_mul_of_nonneg_left (by linarith) hT.a_nonneg
  have h6 := mul_le_mul_of_nonneg_left h5 (genWeight_pos hE n).le
  have h7 : genWeight C n * (a * (C.regen .earth ê + ρ * (C.env l s .earth n - ê) - C.env l s .earth (n + 1))) +
        genWeight C n * (c * (C.env l s .earth n - ê) - a * (C.regen .earth ê - ê)) =
      genWeight C n * ((a * (ρ - 1) + c) * (C.env l s .earth n - ê) +
        a * ((C.env l s .earth n - ê) - (C.env l s .earth (n + 1) - ê))) := by ring
  linarith

/-- With every being on Earth, a sum over the positions up to the horizon `T` is a sum, over the generations
`0, …, T`, of the sums over each generation's beings. -/
theorem sum_upto_gen (hE : OneEarthGen C) (T : ℕ) (f : W.Being → ℝ) :
    ∑ b ∈ W.upto T, f b = ∑ n ∈ range (T + 1), ∑ b ∈ atGen W .earth n, f b := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := W.upto T) (t := range (T + 1)) (g := W.gen)
    (fun b hb => Finset.mem_range.2 (Nat.lt_succ_of_le (W.mem_upto.1 hb))) f]
  refine Finset.sum_congr rfl fun n hn => Finset.sum_congr ?_ fun _ _ => rfl
  have hnT := Finset.mem_range.1 hn
  ext b
  rw [Finset.mem_filter, World.mem_upto, mem_atGen_gen hE]
  exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩

/-- The veil's weighted shortfall, summed generation by generation. -/
theorem veil_sum_gen (hE : OneEarthGen C) (l : C.Law) (t : ℝ) (T : ℕ) :
    ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * (C.welfare l s b - t) =
      ∑ s ∈ C.states, C.prob s *
        ∑ n ∈ range (T + 1), ∑ b ∈ atGen W .earth n, C.chance b * (C.welfare l s b - t) := by
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [sum_upto_gen hE, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

/-- **A state's account over a horizon** (telescoping the generations' accounts): the chance-weighted welfare above
`t` of generations `0, …, T` is at most the common generation weight times (`a` times the present environment, less
the margin times the cumulative shortfall below `ê`). -/
theorem sum_bound_gen (hE : OneEarthGen C) {ê t a c ρ : ℝ} (hT : Tangents C ê t a c ρ) (l : C.Law)
    (s : C.State) (T : ℕ) :
    ∑ n ∈ range (T + 1), ∑ b ∈ atGen W .earth n, C.chance b * (C.welfare l s b - t) ≤
      genWeight C 0 * (a * C.env l s .earth 0 -
        (a * (ρ - 1) + c) * ∑ n ∈ range (T + 1), (ê - C.env l s .earth n)) := by
  have h : ∑ n ∈ range (T + 1), ∑ b ∈ atGen W .earth n, C.chance b * (C.welfare l s b - t) ≤
      ∑ n ∈ range (T + 1), genWeight C 0 * ((a * (ρ - 1) + c) * (C.env l s .earth n - ê) +
        a * ((C.env l s .earth n - ê) - (C.env l s .earth (n + 1) - ê))) :=
    Finset.sum_le_sum fun n _ => by
      have := step_bound_gen hE hT l s n
      rwa [genWeight_eq hE n] at this
  rw [← Finset.mul_sum] at h
  have htel : ∑ n ∈ range (T + 1), ((a * (ρ - 1) + c) * (C.env l s .earth n - ê) +
        a * ((C.env l s .earth n - ê) - (C.env l s .earth (n + 1) - ê))) ≤
      a * C.env l s .earth 0 - (a * (ρ - 1) + c) * ∑ n ∈ range (T + 1), (ê - C.env l s .earth n) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_range_sub' (fun i => C.env l s .earth i - ê)]
    have he := C.env_nonneg l s .earth (T + 1)
    have hneg : ∑ n ∈ range (T + 1), (ê - C.env l s .earth n) =
        - ∑ n ∈ range (T + 1), (C.env l s .earth n - ê) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun n _ => by ring
    rw [hneg]
    nlinarith [mul_nonneg hT.a_nonneg he]
  exact h.trans (mul_le_mul_of_nonneg_left htel (genWeight_pos hE 0).le)

/-- Under the per-generation premises, a law that runs the environment down without bound eventually has a negative
veil-weighted shortfall against the sustainable welfare `t`. -/
theorem shortfall_neg_of_runsDown_gen (hE : OneEarthGen C) {ê t a c ρ : ℝ} (hM : MattersEnough C ê t a c ρ)
    {l : C.Law} (hR : RunsDown C l ê) :
    ∀ᶠ T in atTop, ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * (C.welfare l s b - t) < 0 := by
  have hμ : 0 < a * (ρ - 1) + c := hM.margin
  have hκ : 0 < genWeight C 0 := genWeight_pos hE 0
  refine (hR.eventually_gt_atTop (a * (∑ s ∈ C.states, C.prob s * C.env l s .earth 0) /
    (a * (ρ - 1) + c))).mono fun T hT => ?_
  rw [veil_sum_gen hE l t T]
  have hb : ∑ s ∈ C.states, C.prob s *
        ∑ n ∈ range (T + 1), ∑ b ∈ atGen W .earth n, C.chance b * (C.welfare l s b - t) ≤
      ∑ s ∈ C.states, C.prob s * (genWeight C 0 * (a * C.env l s .earth 0 -
        (a * (ρ - 1) + c) * ∑ n ∈ range (T + 1), (ê - C.env l s .earth n))) :=
    Finset.sum_le_sum fun s _ =>
      mul_le_mul_of_nonneg_left (sum_bound_gen hE hM.tangents l s T) (C.prob_pos s).le
  have heq : ∑ s ∈ C.states, C.prob s * (genWeight C 0 * (a * C.env l s .earth 0 -
        (a * (ρ - 1) + c) * ∑ n ∈ range (T + 1), (ê - C.env l s .earth n))) =
      genWeight C 0 * (a * (∑ s ∈ C.states, C.prob s * C.env l s .earth 0) -
        (a * (ρ - 1) + c) * shortfall C l ê T) := by
    rw [shortfall, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [div_lt_iff₀ hμ] at hT
  rw [heq] at hb
  have hin : a * (∑ s ∈ C.states, C.prob s * C.env l s .earth 0) - (a * (ρ - 1) + c) * shortfall C l ê T < 0 := by
    nlinarith
  have := mul_neg_of_pos_of_neg hκ hin
  linarith

/-- **Every chooser prefers sustaining to running down, with several beings per generation.** Under `OneEarthGen`,
where the environment matters enough at `ê` (`MattersEnough`), a law guaranteeing every being the sustainable welfare
`t` is superior to any law that runs the environment down below `ê` without bound: every chooser weakly prefers it,
and the utilitarian strictly. -/
theorem superior_of_runsDown_gen (hE : OneEarthGen C) {ê t a c ρ : ℝ} (hM : MattersEnough C ê t a c ρ)
    {lS l : C.Law} (hS : ∀ s b, t ≤ C.welfare lS s b) (hR : RunsDown C l ê) : C.Superior lS l :=
  superior_of_floor hS (shortfall_neg_of_runsDown_gen hE hM hR)

/-- **No justified law runs the environment down without bound, with several beings per generation.** Under
`OneEarthGen` and `MattersEnough` at `ê`, if some feasible law guarantees every being the sustainable welfare `t`, no
justified law has an expected cumulative shortfall below `ê` that grows without bound. Every chooser. -/
theorem not_runsDown_gen (hE : OneEarthGen C) {ê t a c ρ : ℝ} (hM : MattersEnough C ê t a c ρ)
    {lS l : C.Law} (hSf : lS ∈ C.feasible) (hS : ∀ s b, t ≤ C.welfare lS s b) (h : C.Justified l) :
    ¬ RunsDown C l ê :=
  fun hR => h.2 lS hSf (superior_of_runsDown_gen hE hM hS hR)

/-- Keeping the environment below `ê` by a margin `δ > 0` from some generation on, in every state, runs it down
without bound (as `runsDown_of_below`, under `OneEarthGen`: only the existence of a state is used). -/
theorem runsDown_of_below_gen (hE : OneEarthGen C) {l : C.Law} {ê δ : ℝ} (hδ : 0 < δ)
    (h : ∀ s, ∀ᶠ n in atTop, C.env l s .earth n ≤ ê - δ) : RunsDown C l ê := by
  have h' : ∀ᶠ n in atTop, ∀ s ∈ C.states, C.env l s .earth n ≤ ê - δ :=
    (Filter.eventually_all_finset _).2 fun s _ => h s
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h'
  have hP : 0 < ∑ s ∈ C.states, C.prob s := by
    obtain ⟨s₀⟩ := hE.nonempty
    exact Finset.sum_pos (fun s _ => C.prob_pos s) ⟨s₀, C.mem_states s₀⟩
  have hgrow : ∀ m : ℕ, ∀ s, ∑ n ∈ range (N + 1), (ê - C.env l s .earth n) + m * δ ≤
      ∑ n ∈ range (N + m + 1), (ê - C.env l s .earth n) := by
    intro m s
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show N + (m + 1) + 1 = (N + m + 1) + 1 by ring, Finset.sum_range_succ _ (N + m + 1)]
      have := hN (N + m + 1) (by omega) s (C.mem_states s)
      push_cast
      linarith
  have hf : ∀ m : ℕ, shortfall C l ê N + m * δ * ∑ s ∈ C.states, C.prob s ≤ shortfall C l ê (N + m) := by
    intro m
    have h1 : ∑ s ∈ C.states, C.prob s * (∑ n ∈ range (N + 1), (ê - C.env l s .earth n) + m * δ) ≤
        shortfall C l ê (N + m) :=
      Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hgrow m s) (C.prob_pos s).le
    have h2 : ∑ s ∈ C.states, C.prob s * (∑ n ∈ range (N + 1), (ê - C.env l s .earth n) + m * δ) =
        shortfall C l ê N + m * δ * ∑ s ∈ C.states, C.prob s := by
      rw [shortfall, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ => by ring
    linarith
  rw [RunsDown, Filter.tendsto_atTop_atTop]
  intro M
  obtain ⟨m, hm⟩ := exists_nat_gt ((M - shortfall C l ê N) / (δ * ∑ s ∈ C.states, C.prob s))
  refine ⟨N + m, fun T hT => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hT
  have hk := hf (m + k)
  rw [div_lt_iff₀ (mul_pos hδ hP)] at hm
  rw [show N + (m + k) = N + m + k by ring] at hk
  have : (0 : ℝ) ≤ k * δ * ∑ s ∈ C.states, C.prob s := by positivity
  push_cast at hk
  nlinarith

/-- **Not below for good, with several beings per generation.** Under `OneEarthGen` and `MattersEnough` at `ê`, with
a feasible law guaranteeing every being the sustainable welfare `t`: no justified law keeps Earth's environment below
`ê` by a fixed margin, in every state, from some generation on. Every chooser. -/
theorem justified_not_below_for_good_gen (hE : OneEarthGen C) {ê t a c ρ : ℝ} (hM : MattersEnough C ê t a c ρ)
    {lS l : C.Law} (hSf : lS ∈ C.feasible) (hS : ∀ s b, t ≤ C.welfare lS s b) (h : C.Justified l) :
    ¬ ∃ δ > 0, ∀ s, ∀ᶠ n in atTop, C.env l s .earth n ≤ ê - δ :=
  fun ⟨_, hδ, hb⟩ => not_runsDown_gen hE hM hSf hS h (runsDown_of_below_gen hE hδ hb)

/-- **(a) E4 for good, derived with one Earth read per generation.** In a world where every being is on Earth and
every generation carries the same total weight behind the veil (`OneEarthGen`: persons and animals of lower standing
may live side by side), where the present state `e0` of the environment is a fact no law changes, where the
environment matters enough at its present state (`MattersEnough` at `e0`), and where some feasible law guarantees
every being the sustainable welfare `t`: every justified law protects Earth's environment for good
(`ProtectsEnvForGood`). Every chooser. -/
theorem justified_protectsEnvForGood_gen (hE : OneEarthGen C) {e0 t a c ρ : ℝ}
    (hpres : ∀ l s, C.env l s .earth 0 = e0) (hM : MattersEnough C e0 t a c ρ)
    {lS l : C.Law} (hSf : lS ∈ C.feasible) (hS : ∀ s b, t ≤ C.welfare lS s b) (h : C.Justified l) :
    ProtectsEnvForGood C l := by
  rintro ⟨δ, hδ, hev⟩
  refine justified_not_below_for_good_gen hE hM hSf hS h ⟨δ, hδ, fun s => (hev s).mono fun n hn => ?_⟩
  rwa [hpres] at hn

/-- **One generation's step under a floor, with several beings per generation.** If no being falls below `t + ε`,
then `a` times the next generation's environment above `ê` is at most `a + margin` times this generation's
environment above `ê`, less `ε`. -/
theorem floor_step_gen (hE : OneEarthGen C) {ê t a c ρ : ℝ} (hM : MattersEnough C ê t a c ρ) {l : C.Law} {ε : ℝ}
    (hfl : ∀ s b, t + ε ≤ C.welfare l s b) (s : C.State) (m : ℕ) :
    a * (C.env l s .earth (m + 1) - ê) ≤ (a + (a * (ρ - 1) + c)) * (C.env l s .earth m - ê) - ε := by
  have h1 := step_bound_gen hE hM.tangents l s m
  have h2 : genWeight C m * ε ≤ ∑ b ∈ atGen W .earth m, C.chance b * (C.welfare l s b - t) := by
    unfold genWeight
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_left (by linarith [hfl s b]) (C.chance_pos b).le
  have h3 := le_of_mul_le_mul_left (h2.trans h1) (genWeight_pos hE m)
  linarith

/-- **A floor keeps the environment up, with several beings per generation.** Under `OneEarthGen`, where the
environment matters enough at `ê` and resources matter (`a > 0`), a law under which no being, in any state, falls
below the sustainable welfare `t` of `ê` never lets Earth's environment be below `ê`, in any generation and any
state. -/
theorem env_ge_of_floor_gen (hE : OneEarthGen C) {ê t a c ρ : ℝ} (hM : MattersEnough C ê t a c ρ) (ha : 0 < a)
    {l : C.Law} (hfl : ∀ s b, t ≤ C.welfare l s b) (s : C.State) (n : ℕ) :
    ê ≤ C.env l s .earth n := by
  have hμ : 0 < a * (ρ - 1) + c := hM.margin
  have hstep := floor_step_gen hE hM (ε := 0) (fun s b => by simpa using hfl s b) s
  by_contra hlt
  push Not at hlt
  set D := C.env l s .earth n - ê with hD
  have hDneg : D < 0 := by linarith
  have claim : ∀ m : ℕ, a * (C.env l s .earth (n + m) - ê) ≤ a * D + m * (a * (ρ - 1) + c) * D := by
    intro m
    induction m with
    | zero => simp [hD]
    | succ m ih =>
      have hmD : (m : ℝ) * (a * (ρ - 1) + c) * D ≤ 0 := by
        have := mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hμ.le
        nlinarith
      have hdle : C.env l s .earth (n + m) - ê ≤ D :=
        le_of_mul_le_mul_left (by linarith) ha
      have h3 := hstep (n + m)
      have h4 : (a * (ρ - 1) + c) * (C.env l s .earth (n + m) - ê) ≤ (a * (ρ - 1) + c) * D :=
        mul_le_mul_of_nonneg_left hdle hμ.le
      rw [show n + (m + 1) = n + m + 1 by ring]
      push_cast
      nlinarith
  have hpos : 0 < -((a * (ρ - 1) + c) * D) := by nlinarith
  obtain ⟨m, hm⟩ := exists_nat_gt ((a * ê + a * D) / (-((a * (ρ - 1) + c) * D)))
  rw [div_lt_iff₀ hpos] at hm
  have h5 := claim m
  have h6 := mul_nonneg ha.le (C.env_nonneg l s .earth (n + m))
  nlinarith

/-- **Strong E4 from the floor, with several beings per generation.** Under `OneEarthGen`, if the present state `e0`
is a fact no law changes and the environment matters enough there (`a > 0`), every law under which no being falls
below the sustainable welfare `t` protects Earth's environment: it never falls below its present state (E4). This is
what the cascade's floor step (`Contract.Floor`) gives. -/
theorem protectsEnv_of_floor_gen (hE : OneEarthGen C) {e0 t a c ρ : ℝ} (hpres : ∀ l s, C.env l s .earth 0 = e0)
    (hM : MattersEnough C e0 t a c ρ) (ha : 0 < a) {l : C.Law} (hfl : ∀ s b, t ≤ C.welfare l s b) :
    C.ProtectsEnv l := by
  intro s n
  rw [hpres]
  exact env_ge_of_floor_gen hE hM ha hfl s n

/-- **The floor rule protects the environment and agrees with the veil, with several beings per generation.** Under
the same premises, a law the contract would choose among the laws that leave no being below the sustainable welfare
`t` is justified outright, and protects Earth's environment in the strong sense (E4). -/
theorem floor_rule_protects_gen (hE : OneEarthGen C) {e0 t a c ρ : ℝ}
    (hpres : ∀ l s, C.env l s .earth 0 = e0) (hM : MattersEnough C e0 t a c ρ) (ha : 0 < a) {l : C.Law}
    (h : C.JustifiedWithin {l | ∀ s b, t ≤ C.welfare l s b} l) : C.Justified l ∧ C.ProtectsEnv l :=
  ⟨justified_of_floor h, protectsEnv_of_floor_gen hE hpres hM ha h.2.1⟩

/-- **What the per-being tangent allows beside a second being.** Under `OneEarthGen`, with the present state `e0`
fixed and the environment mattering enough there with `a > 0`: if some law (feasible or not) leaves no being below
the sustainable welfare `t`, and generation 0 has two beings, then the environment does not grow at its present state
(`regen e0 ≤ e0`). Each of the two must receive at least the whole net regrowth for the tangent to reach `t`, so their
generation takes twice that and leaves the environment below `e0`, which the floor forbids
(`env_ge_of_floor_gen`). So where a generation holds a person and an animal, `MattersEnough` (whose tangent is per
being) meets a sustaining law only in environments without net regrowth at their present state; a renewable one would
need the tangent read per generation. -/
theorem no_regrowth_of_two_gen (hE : OneEarthGen C) {e0 t a c ρ : ℝ} (hpres : ∀ l s, C.env l s .earth 0 = e0)
    (hM : MattersEnough C e0 t a c ρ) (ha : 0 < a) {lS : C.Law} (hS : ∀ s b, t ≤ C.welfare lS s b)
    {b b' : W.Being} (hne : b ≠ b') (hb : W.gen b = 0) (hb' : W.gen b' = 0) :
    C.regen .earth e0 ≤ e0 := by
  classical
  obtain ⟨s⟩ := hE.nonempty
  have h1 := being_bound_gen hE hM.tangents lS s b
  have h2 := being_bound_gen hE hM.tangents lS s b'
  rw [hb, hpres] at h1
  rw [hb', hpres] at h2
  have hbud := C.budget lS s .earth 0 {b, b'} (by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact ⟨hE.on_earth _, hb⟩
    · rw [Finset.mem_singleton.1 hx]
      exact ⟨hE.on_earth _, hb'⟩)
  rw [Finset.sum_pair hne] at hbud
  have hstep := C.env_step lS s .earth 0
  rw [hpres, zero_add] at hstep
  have hge := env_ge_of_floor_gen hE hM ha hS s 1
  have h5 := mul_le_mul_of_nonneg_left hbud ha.le
  have h6 : a * C.use lS s .earth 0 ≤ a * (C.regen .earth e0 - e0) :=
    mul_le_mul_of_nonneg_left (by linarith) ha.le
  have h7 : a * (C.regen .earth e0 - e0) ≤ a * 0 := by
    have := hS s b
    have := hS s b'
    linarith
  linarith [le_of_mul_le_mul_left h7 ha]

/-! ### The tangent read per generation: `MattersEnoughGen`

`MattersEnough`'s tangent is per being: at the sustainable point each being takes the whole net regrowth, so beside a
second being in the same generation it meets a sustaining law only where the environment does not grow at its present
state (`no_regrowth_of_two_gen`). `TangentsGen` reads the tangent per generation: the chance-weighted welfare of a
generation lies below the tangent in what the generation as a whole takes, `t + a (∑ x - (regen ê - ê)) + c (e - ê)`,
times the generation's weight. The generation shares the net regrowth among its beings. The per-being tangent implies
it (`Tangents.toGen`, `MattersEnough.toGen`), so the per-generation premise is weaker, and every E4 theorem of the
per-generation section holds under it (`justified_protectsEnvForGood_genM`, `protectsEnv_of_floor_genM`,
`floor_rule_protects_genM`). In a world with a person and a dolphin in every generation and an environment that
regrows at its present state, `MattersEnoughGen` holds with resources mattering (`a > 0`) while `MattersEnough` fails
for every `a > 0`, and the derivation applies (`renewable_with_animal`, at the end of this file). -/

/-- **Premise (tangents per generation at the sustainable point of `ê`).** For every generation, every nonnegative
allotment `x` of resources to its beings and every environment `e ≥ 0`, the generation's chance-weighted welfare above
`t` is at most its weight times `a` times what it takes above the net regrowth at `ê`, plus `c` times the environment
above `ê`; regrowth lies below its tangent at `ê`. -/
structure TangentsGen (C : Contract W) (ê t a c ρ : ℝ) : Prop where
  a_nonneg : 0 ≤ a
  gen_le : ∀ (n : ℕ) (x : W.Being → ℝ) (e : ℝ), (∀ b, 0 ≤ x b) → 0 ≤ e →
    ∑ b ∈ atGen W .earth n, C.chance b * (C.good b (x b) e - t) ≤
      genWeight C n * (a * (∑ b ∈ atGen W .earth n, x b - (C.regen .earth ê - ê)) + c * (e - ê))
  regen_le : ∀ e, 0 ≤ e → C.regen .earth e ≤ C.regen .earth ê + ρ * (e - ê)

/-- **Premise (the environment matters enough to later generations, at `ê`, read per generation).** The tangents per
generation hold, and the margin `a (ρ - 1) + c` is positive. -/
structure MattersEnoughGen (C : Contract W) (ê t a c ρ : ℝ) : Prop where
  tangents : TangentsGen C ê t a c ρ
  margin : 0 < a * (ρ - 1) + c

/-- **The per-being tangent implies the per-generation one**: a being's chance is at most its generation's weight,
and shares are never negative. -/
theorem Tangents.toGen {ê t a c ρ : ℝ} (hT : Tangents C ê t a c ρ) :
    TangentsGen C ê t a c ρ where
  a_nonneg := hT.a_nonneg
  regen_le := hT.regen_le
  gen_le n x e hx he := by
    have h1 : ∀ b ∈ atGen W .earth n, C.chance b * (C.good b (x b) e - t) ≤
        genWeight C n * (a * x b) + C.chance b * (c * (e - ê) - a * (C.regen .earth ê - ê)) := by
      intro b hb
      have hg := hT.good_le b (x b) e (hx b) he
      have h2 := mul_le_mul_of_nonneg_left hg (C.chance_pos b).le
      have h3 := mul_le_mul_of_nonneg_right (chance_le_genWeight (C := C) hb) (mul_nonneg hT.a_nonneg (hx b))
      linarith
    calc ∑ b ∈ atGen W .earth n, C.chance b * (C.good b (x b) e - t)
        ≤ ∑ b ∈ atGen W .earth n, (genWeight C n * (a * x b) +
            C.chance b * (c * (e - ê) - a * (C.regen .earth ê - ê))) := Finset.sum_le_sum h1
      _ = genWeight C n * (a * (∑ b ∈ atGen W .earth n, x b - (C.regen .earth ê - ê)) + c * (e - ê)) := by
          have e1 : ∑ b ∈ atGen W .earth n, a * x b = a * ∑ b ∈ atGen W .earth n, x b := by
            rw [Finset.mul_sum]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, e1]
          unfold genWeight
          ring

/-- **`MattersEnough` implies its per-generation reading.** -/
theorem MattersEnough.toGen {ê t a c ρ : ℝ} (hM : MattersEnough C ê t a c ρ) : MattersEnoughGen C ê t a c ρ :=
  ⟨hM.tangents.toGen, hM.margin⟩

/-- **A generation's account, from the per-generation tangent.** The same bound as `step_bound_gen`. -/
theorem step_bound_genM (hE : OneEarthGen C) {ê t a c ρ : ℝ} (hT : TangentsGen C ê t a c ρ) (l : C.Law)
    (s : C.State) (n : ℕ) :
    ∑ b ∈ atGen W .earth n, C.chance b * (C.welfare l s b - t) ≤
      genWeight C n * ((a * (ρ - 1) + c) * (C.env l s .earth n - ê) +
        a * ((C.env l s .earth n - ê) - (C.env l s .earth (n + 1) - ê))) := by
  have h1 : ∑ b ∈ atGen W .earth n, C.chance b * (C.welfare l s b - t) ≤
      ∑ b ∈ atGen W .earth n, C.chance b * (C.good b (C.share l s b) (C.env l s .earth n) - t) := by
    refine Finset.sum_le_sum fun b hb => mul_le_mul_of_nonneg_left ?_ (C.chance_pos b).le
    have hw := C.welfare_eq l s b
    rw [hE.on_earth b, (mem_atGen_gen hE).1 hb] at hw
    linarith [C.suffering_nonneg l s b]
  have h2 := hT.gen_le n (C.share l s) (C.env l s .earth n) (C.share_nonneg l s) (C.env_nonneg l s .earth n)
  have hbud : ∑ b ∈ atGen W .earth n, C.share l s b ≤ C.use l s .earth n := taken_le_use l s .earth n
  have hstep := C.env_step l s .earth n
  have hr := hT.regen_le _ (C.env_nonneg l s .earth n)
  have h5 : a * (∑ b ∈ atGen W .earth n, C.share l s b - (C.regen .earth ê - ê)) ≤
      a * ((ρ - 1) * (C.env l s .earth n - ê) +
        ((C.env l s .earth n - ê) - (C.env l s .earth (n + 1) - ê))) :=
    mul_le_mul_of_nonneg_left (by linarith) hT.a_nonneg
  have h6 : genWeight C n * (a * (∑ b ∈ atGen W .earth n, C.share l s b - (C.regen .earth ê - ê)) +
        c * (C.env l s .earth n - ê)) ≤
      genWeight C n * (a * ((ρ - 1) * (C.env l s .earth n - ê) +
        ((C.env l s .earth n - ê) - (C.env l s .earth (n + 1) - ê))) + c * (C.env l s .earth n - ê)) :=
    mul_le_mul_of_nonneg_left (by linarith) (genWeight_pos hE n).le
  exact h1.trans (h2.trans (h6.trans_eq (by ring)))

/-- **A state's account over a horizon, from the per-generation tangent** (as `sum_bound_gen`). -/
theorem sum_bound_genM (hE : OneEarthGen C) {ê t a c ρ : ℝ} (hT : TangentsGen C ê t a c ρ) (l : C.Law)
    (s : C.State) (T : ℕ) :
    ∑ n ∈ range (T + 1), ∑ b ∈ atGen W .earth n, C.chance b * (C.welfare l s b - t) ≤
      genWeight C 0 * (a * C.env l s .earth 0 -
        (a * (ρ - 1) + c) * ∑ n ∈ range (T + 1), (ê - C.env l s .earth n)) := by
  have h : ∑ n ∈ range (T + 1), ∑ b ∈ atGen W .earth n, C.chance b * (C.welfare l s b - t) ≤
      ∑ n ∈ range (T + 1), genWeight C 0 * ((a * (ρ - 1) + c) * (C.env l s .earth n - ê) +
        a * ((C.env l s .earth n - ê) - (C.env l s .earth (n + 1) - ê))) :=
    Finset.sum_le_sum fun n _ => by
      have := step_bound_genM hE hT l s n
      rwa [genWeight_eq hE n] at this
  rw [← Finset.mul_sum] at h
  have htel : ∑ n ∈ range (T + 1), ((a * (ρ - 1) + c) * (C.env l s .earth n - ê) +
        a * ((C.env l s .earth n - ê) - (C.env l s .earth (n + 1) - ê))) ≤
      a * C.env l s .earth 0 - (a * (ρ - 1) + c) * ∑ n ∈ range (T + 1), (ê - C.env l s .earth n) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_range_sub' (fun i => C.env l s .earth i - ê)]
    have he := C.env_nonneg l s .earth (T + 1)
    have hneg : ∑ n ∈ range (T + 1), (ê - C.env l s .earth n) =
        - ∑ n ∈ range (T + 1), (C.env l s .earth n - ê) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun n _ => by ring
    rw [hneg]
    nlinarith [mul_nonneg hT.a_nonneg he]
  exact h.trans (mul_le_mul_of_nonneg_left htel (genWeight_pos hE 0).le)

/-- Under the per-generation premises, a law that runs the environment down without bound eventually has a negative
veil-weighted shortfall against `t` (as `shortfall_neg_of_runsDown_gen`). -/
theorem shortfall_neg_of_runsDown_genM (hE : OneEarthGen C) {ê t a c ρ : ℝ} (hM : MattersEnoughGen C ê t a c ρ)
    {l : C.Law} (hR : RunsDown C l ê) :
    ∀ᶠ T in atTop, ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * (C.welfare l s b - t) < 0 := by
  have hμ : 0 < a * (ρ - 1) + c := hM.margin
  have hκ : 0 < genWeight C 0 := genWeight_pos hE 0
  refine (hR.eventually_gt_atTop (a * (∑ s ∈ C.states, C.prob s * C.env l s .earth 0) /
    (a * (ρ - 1) + c))).mono fun T hT => ?_
  rw [veil_sum_gen hE l t T]
  have hb : ∑ s ∈ C.states, C.prob s *
        ∑ n ∈ range (T + 1), ∑ b ∈ atGen W .earth n, C.chance b * (C.welfare l s b - t) ≤
      ∑ s ∈ C.states, C.prob s * (genWeight C 0 * (a * C.env l s .earth 0 -
        (a * (ρ - 1) + c) * ∑ n ∈ range (T + 1), (ê - C.env l s .earth n))) :=
    Finset.sum_le_sum fun s _ =>
      mul_le_mul_of_nonneg_left (sum_bound_genM hE hM.tangents l s T) (C.prob_pos s).le
  have heq : ∑ s ∈ C.states, C.prob s * (genWeight C 0 * (a * C.env l s .earth 0 -
        (a * (ρ - 1) + c) * ∑ n ∈ range (T + 1), (ê - C.env l s .earth n))) =
      genWeight C 0 * (a * (∑ s ∈ C.states, C.prob s * C.env l s .earth 0) -
        (a * (ρ - 1) + c) * shortfall C l ê T) := by
    rw [shortfall, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [div_lt_iff₀ hμ] at hT
  rw [heq] at hb
  have hin : a * (∑ s ∈ C.states, C.prob s * C.env l s .earth 0) - (a * (ρ - 1) + c) * shortfall C l ê T < 0 := by
    nlinarith
  have := mul_neg_of_pos_of_neg hκ hin
  linarith

/-- **Every chooser prefers sustaining to running down, the tangent read per generation.** -/
theorem superior_of_runsDown_genM (hE : OneEarthGen C) {ê t a c ρ : ℝ} (hM : MattersEnoughGen C ê t a c ρ)
    {lS l : C.Law} (hS : ∀ s b, t ≤ C.welfare lS s b) (hR : RunsDown C l ê) : C.Superior lS l :=
  superior_of_floor hS (shortfall_neg_of_runsDown_genM hE hM hR)

/-- **No justified law runs the environment down without bound, the tangent read per generation.** Every chooser. -/
theorem not_runsDown_genM (hE : OneEarthGen C) {ê t a c ρ : ℝ} (hM : MattersEnoughGen C ê t a c ρ)
    {lS l : C.Law} (hSf : lS ∈ C.feasible) (hS : ∀ s b, t ≤ C.welfare lS s b) (h : C.Justified l) :
    ¬ RunsDown C l ê :=
  fun hR => h.2 lS hSf (superior_of_runsDown_genM hE hM hS hR)

/-- **Not below for good, the tangent read per generation.** Every chooser. -/
theorem justified_not_below_for_good_genM (hE : OneEarthGen C) {ê t a c ρ : ℝ} (hM : MattersEnoughGen C ê t a c ρ)
    {lS l : C.Law} (hSf : lS ∈ C.feasible) (hS : ∀ s b, t ≤ C.welfare lS s b) (h : C.Justified l) :
    ¬ ∃ δ > 0, ∀ s, ∀ᶠ n in atTop, C.env l s .earth n ≤ ê - δ :=
  fun ⟨_, hδ, hb⟩ => not_runsDown_genM hE hM hSf hS h (runsDown_of_below_gen hE hδ hb)

/-- **(a) E4 for good, the tangent read per generation** (lifting `no_regrowth_of_two_gen`'s restriction). Under
`OneEarthGen`, the present state `e0` a fact no law changes, the environment mattering enough at `e0` read per
generation (`MattersEnoughGen`), and some feasible law guaranteeing every being the sustainable welfare `t`: every
justified law protects Earth's environment for good. Every chooser. Persons and animals may share a generation and the
environment may regrow at its present state. -/
theorem justified_protectsEnvForGood_genM (hE : OneEarthGen C) {e0 t a c ρ : ℝ}
    (hpres : ∀ l s, C.env l s .earth 0 = e0) (hM : MattersEnoughGen C e0 t a c ρ)
    {lS l : C.Law} (hSf : lS ∈ C.feasible) (hS : ∀ s b, t ≤ C.welfare lS s b) (h : C.Justified l) :
    ProtectsEnvForGood C l := by
  rintro ⟨δ, hδ, hev⟩
  refine justified_not_below_for_good_genM hE hM hSf hS h ⟨δ, hδ, fun s => (hev s).mono fun n hn => ?_⟩
  rwa [hpres] at hn

/-- **One generation's step under a floor, the tangent read per generation** (as `floor_step_gen`). -/
theorem floor_step_genM (hE : OneEarthGen C) {ê t a c ρ : ℝ} (hM : MattersEnoughGen C ê t a c ρ) {l : C.Law}
    {ε : ℝ} (hfl : ∀ s b, t + ε ≤ C.welfare l s b) (s : C.State) (m : ℕ) :
    a * (C.env l s .earth (m + 1) - ê) ≤ (a + (a * (ρ - 1) + c)) * (C.env l s .earth m - ê) - ε := by
  have h1 := step_bound_genM hE hM.tangents l s m
  have h2 : genWeight C m * ε ≤ ∑ b ∈ atGen W .earth m, C.chance b * (C.welfare l s b - t) := by
    unfold genWeight
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_left (by linarith [hfl s b]) (C.chance_pos b).le
  have h3 := le_of_mul_le_mul_left (h2.trans h1) (genWeight_pos hE m)
  linarith

/-- **A floor keeps the environment up, the tangent read per generation** (as `env_ge_of_floor_gen`). -/
theorem env_ge_of_floor_genM (hE : OneEarthGen C) {ê t a c ρ : ℝ} (hM : MattersEnoughGen C ê t a c ρ) (ha : 0 < a)
    {l : C.Law} (hfl : ∀ s b, t ≤ C.welfare l s b) (s : C.State) (n : ℕ) :
    ê ≤ C.env l s .earth n := by
  have hμ : 0 < a * (ρ - 1) + c := hM.margin
  have hstep := floor_step_genM hE hM (ε := 0) (fun s b => by simpa using hfl s b) s
  by_contra hlt
  push Not at hlt
  set D := C.env l s .earth n - ê with hD
  have hDneg : D < 0 := by linarith
  have claim : ∀ m : ℕ, a * (C.env l s .earth (n + m) - ê) ≤ a * D + m * (a * (ρ - 1) + c) * D := by
    intro m
    induction m with
    | zero => simp [hD]
    | succ m ih =>
      have hmD : (m : ℝ) * (a * (ρ - 1) + c) * D ≤ 0 := by
        have := mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hμ.le
        nlinarith
      have hdle : C.env l s .earth (n + m) - ê ≤ D :=
        le_of_mul_le_mul_left (by linarith) ha
      have h3 := hstep (n + m)
      have h4 : (a * (ρ - 1) + c) * (C.env l s .earth (n + m) - ê) ≤ (a * (ρ - 1) + c) * D :=
        mul_le_mul_of_nonneg_left hdle hμ.le
      rw [show n + (m + 1) = n + m + 1 by ring]
      push_cast
      nlinarith
  have hpos : 0 < -((a * (ρ - 1) + c) * D) := by nlinarith
  obtain ⟨m, hm⟩ := exists_nat_gt ((a * ê + a * D) / (-((a * (ρ - 1) + c) * D)))
  rw [div_lt_iff₀ hpos] at hm
  have h5 := claim m
  have h6 := mul_nonneg ha.le (C.env_nonneg l s .earth (n + m))
  nlinarith

/-- **Strong E4 from the floor, the tangent read per generation.** Under `OneEarthGen`, the present state `e0` fixed
and the environment mattering enough there per generation with `a > 0`, every law under which no being falls below
the sustainable welfare `t` keeps Earth's environment at or above its present state. -/
theorem protectsEnv_of_floor_genM (hE : OneEarthGen C) {e0 t a c ρ : ℝ} (hpres : ∀ l s, C.env l s .earth 0 = e0)
    (hM : MattersEnoughGen C e0 t a c ρ) (ha : 0 < a) {l : C.Law} (hfl : ∀ s b, t ≤ C.welfare l s b) :
    C.ProtectsEnv l := by
  intro s n
  rw [hpres]
  exact env_ge_of_floor_genM hE hM ha hfl s n

/-- **The floor rule protects the environment and agrees with the veil, the tangent read per generation.** -/
theorem floor_rule_protects_genM (hE : OneEarthGen C) {e0 t a c ρ : ℝ}
    (hpres : ∀ l s, C.env l s .earth 0 = e0) (hM : MattersEnoughGen C e0 t a c ρ) (ha : 0 < a) {l : C.Law}
    (h : C.JustifiedWithin {l | ∀ s b, t ≤ C.welfare l s b} l) : C.Justified l ∧ C.ProtectsEnv l :=
  ⟨justified_of_floor h, protectsEnv_of_floor_genM hE hpres hM ha h.2.1⟩

/-! ### A world of persons and dolphins

Every generation has an individual and a dolphin. The individual weighs 2/3 behind the veil and the dolphin 1/3, so
the dolphin's standing is lower (the core's `animal_lower`) and every generation weighs 1. `OneEarth` fails there;
`OneEarthGen` holds, and the derivation applies. -/

/-- The kinds of the animal world: the being `(n, false)` of generation `n` is an individual, `(n, true)` a
dolphin. -/
def kindA : ℕ × Bool → Kind
  | (_, false) => .human
  | (_, true) => .animal

/-- **The world of persons and dolphins.** In every generation `n` two beings, the individual `(n, false)` and the
dolphin `(n, true)`, both on Earth, in bodies, and sentient. The individuals are the parties and the actors; the
dolphins are neither. One legal entity, behind which stands the first individual; one right and one liberty; every
being a lineage of its own. -/
abbrev animalWorld : World where
  Being := ℕ × Bool
  Entity := Unit
  kind := kindA
  substrate _ := .body
  place _ := .earth
  gen b := b.1
  sentient _ := True
  party b := b.2 = false
  actor b := b.2 = false
  members _ := {(0, false)}
  Right := Unit
  capable _ _ := True
  Liberty := Unit
  Lineage := ℕ × Bool
  lineage b := b
  lives b := by rcases b with ⟨n, _ | _⟩ <;> exact rfl
  entity_backed _ := ⟨(0, false), Set.mem_singleton _⟩
  animal_sentient _ _ := trivial
  animal_not_party b h hp := by rcases b with ⟨n, _ | _⟩ <;> simp_all [kindA]
  earth_now _ _ := rfl
  finite_upto T := ((Set.finite_le_nat T).prod Set.finite_univ).subset fun _ hb =>
    Set.mem_prod.2 ⟨hb, Set.mem_univ _⟩
  lineage_kind b b' h := by rw [show b = b' from h]
  finite_lineage L := (Set.finite_singleton L).subset fun _ hb => hb
  lineage_single _ _ h _ := h

/-- What each generation takes from Earth's environment in the animal world. Under the sustaining law `true` nobody
takes anything; under the law `false` generation 0 takes 1 and no later generation takes anything. -/
def useA : Bool → ℕ → ℝ
  | true, _ => 0
  | false, 0 => 1
  | false, _ + 1 => 0

/-- Earth's environment in the animal world. It does not regrow: it stays at 2 under the sustaining law, and under
the law `false` it is 2 in generation 0 and 1 ever after. -/
def envA : Bool → ℕ → ℝ
  | true, _ => 2
  | false, 0 => 2
  | false, _ + 1 => 1

/-- The environment of a place in the animal world (nobody lives off Earth; there it stays at 2). -/
noncomputable def envAt (l : Bool) (p : Place) (n : ℕ) : ℝ := if p = .earth then envA l n else 2

/-- What a being receives in the animal world: the individual of a generation receives all that its generation
takes; the dolphin receives nothing. -/
def shareA (l : Bool) : ℕ × Bool → ℝ
  | (n, false) => useA l n
  | (_, true) => 0

/-- The chances, and the standings, of the animal world: 2/3 for an individual, 1/3 for a dolphin. -/
noncomputable def chanceA : ℕ × Bool → ℝ
  | (_, false) => 2 / 3
  | (_, true) => 1 / 3

/-- No generation takes a negative amount in the animal world. -/
theorem useA_nonneg (l : Bool) (n : ℕ) : 0 ≤ useA l n := by
  rcases l with _ | _ <;> rcases n with _ | n <;> norm_num [useA]

/-- No being receives a negative share in the animal world. -/
theorem shareA_nonneg (l : Bool) (b : ℕ × Bool) : 0 ≤ shareA l b := by
  rcases b with ⟨n, _ | _⟩
  · exact useA_nonneg l n
  · norm_num [shareA]

/-- **The contract of the animal world.** Two feasible laws: the sustaining law `true`, under which nobody takes
anything and the environment stays at 2, and the law `false`, under which generation 0's individual takes 1 and the
environment, which does not regrow, stays at 1 ever after. Two states of chance 1 each: in state `s` the individuals
of generations with the parity of `s` are the bad actors. Every being's welfare is its share plus the environment of
its generation; nobody suffers. An individual weighs 2/3 behind the veil and a dolphin 1/3. Every axiom of
`Lex.Axioms` holds (it is a `Contract`). -/
noncomputable abbrev animalC : Contract animalWorld where
  Law := Bool
  feasible := Set.univ
  State := Fin 2
  states := Finset.univ
  mem_states := Finset.mem_univ
  prob _ := 1
  prob_pos _ := one_pos
  bad s b := b.2 = false ∧ b.1 % 2 = s.val
  bad_actor _ _ h := h.1
  some_bad s := ⟨(s.val, false), rfl, Nat.mod_eq_of_lt s.isLt⟩
  some_good s := ⟨(s.val + 1, false), rfl, fun h => by
    have h2 : (s.val + 1) % 2 = s.val := h.2
    have h3 := s.isLt
    generalize s.val = k at h2 h3
    omega⟩
  bad_possible b hb := ⟨⟨⟨b.1 % 2, Nat.mod_lt _ (by norm_num)⟩, hb, rfl⟩,
    ⟨⟨(b.1 + 1) % 2, Nat.mod_lt _ (by norm_num)⟩,
      fun h => (fun k : ℕ => show ¬ k % 2 = (k + 1) % 2 by omega) b.1 h.2⟩⟩
  bad_chance_eq b b' hb hb' := by
    replace hb : b.2 = false := hb
    replace hb' : b'.2 = false := hb'
    simp only [Finset.sum_filter, Fin.sum_univ_two]
    rcases Nat.mod_two_eq_zero_or_one b.1 with h | h <;>
      rcases Nat.mod_two_eq_zero_or_one b'.1 with h' | h' <;> simp [h, h', hb, hb']
  chance := chanceA
  chance_pos b := by rcases b with ⟨n, _ | _⟩ <;> norm_num [chanceA]
  standing := chanceA
  standing_split L := by
    have h : (animalWorld.finite_lineage L).toFinset = {L} := by ext b; simp
    rw [h, Finset.sum_singleton]
  copies_equal b b' h := by rw [show b = b' from h]
  persons_equal b b' hb hb' := by
    rcases b with ⟨n, _ | _⟩ <;> rcases b' with ⟨n', _ | _⟩ <;> simp_all [kindA, chanceA]
  animal_lower b b' hb hb' := by
    rcases b with ⟨n, _ | _⟩ <;> rcases b' with ⟨n', _ | _⟩ <;> simp [kindA] at hb hb'
    norm_num [chanceA]
  welfare l _ b := shareA l b + envAt l .earth b.1 - 0
  suffering _ _ _ := 0
  share l _ b := shareA l b
  good _ x e := x + e
  env l _ p n := envAt l p n
  use l _ p n := if p = .earth then useA l n else 0
  regen _ e := e
  suffering_nonneg _ _ _ := le_rfl
  suffering_sentient _ _ _ h := absurd trivial h
  consents _ _ _ := False
  consents_party _ _ _ h := h.elim
  welfare_eq _ _ _ := rfl
  good_mono_share _ _ _ _ h := by simpa using h
  good_mono_env _ _ _ _ h := by simpa using h
  use_nonneg l _ p n := by
    split_ifs
    exacts [useA_nonneg l n, le_rfl]
  env_nonneg l _ p n := by
    unfold envAt
    split_ifs
    · rcases l with _ | _ <;> rcases n with _ | n <;> norm_num [envA]
    · norm_num
  env_step l _ p n := by
    unfold envAt
    split_ifs
    · rcases l with _ | _ <;> rcases n with _ | n <;> norm_num [envA, useA]
    · norm_num
  regen_mono _ := monotone_id
  share_nonneg l _ b := shareA_nonneg l b
  budget l _ p n g hg := by
    split_ifs with hp
    · have hsub : g ⊆ {(n, false), (n, true)} := by
        rintro ⟨m, d⟩ hb
        have hm : m = n := (hg _ hb).2
        subst hm
        cases d <;> simp
      calc ∑ b ∈ g, shareA l b ≤ ∑ b ∈ ({(n, false), (n, true)} : Finset (ℕ × Bool)), shareA l b :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun b _ _ => shareA_nonneg l b
        _ = useA l n := by
            rw [Finset.sum_pair (by simp)]
            simp [shareA]
    · exact (Finset.sum_eq_zero fun b hb => absurd (hg b hb).1.symm hp).le
  Action := Unit
  act _ _ _ := ()
  payoffIf l _ b _ := shareA l b + envAt l .earth b.1 - 0
  malice _ _ _ := 0
  malice_nonneg _ _ _ := le_rfl
  malice_good _ _ _ _ := rfl
  payoff_act _ _ _ := (add_zero _).symm
  selfish _ _ := True
  self_interest _ _ _ _ _ _ := le_rfl
  mostly_selfish _ _ := by simp
  holds _ _ _ := True
  free _ _ _ := True
  Measure := Unit
  inForce _ _ := False
  without l _ := l
  without_feasible _ _ hl _ := hl
  Office := Unit
  Act := Unit
  coercive _ := False
  checks _ _ _ := True
  needs _ _ := Set.univ
  power _ _ _ _ := 0
  power_nonneg _ _ _ _ := le_rfl
  power_total _ _ _ _ := by simp
  Level := Unit
  Task := Unit
  smaller _ _ := False
  scope _ := Set.univ
  affected _ := Set.univ
  able _ _ := True
  assigned _ _ := ()
  smaller_scope _ _ h := h.elim
  smaller_irrefl _ h := h
  able_scope _ _ _ := subset_rfl

/-- In the animal world a being belongs to generation `n` exactly when its first coordinate is `n`. -/
theorem mem_atGen_animal {n : ℕ} {b : ℕ × Bool} : b ∈ atGen animalWorld .earth n ↔ b.1 = n := by
  unfold World.atGen
  rw [Finset.mem_filter, World.mem_upto]
  exact ⟨fun h => h.2.2, fun h => ⟨h.le, rfl, h⟩⟩

/-- Generation `n` of the animal world: its individual and its dolphin. -/
theorem atGen_animal (n : ℕ) : atGen animalWorld .earth n = {(n, false), (n, true)} := by
  ext ⟨m, d⟩
  rw [mem_atGen_animal, Finset.mem_insert, Finset.mem_singleton]
  cases d <;> simp

/-- Every generation of the animal world weighs 1 behind the veil: 2/3 for its individual, 1/3 for its dolphin. -/
theorem animal_genWeight (n : ℕ) : genWeight animalC n = 1 := by
  rw [genWeight, atGen_animal, Finset.sum_pair (by simp)]
  norm_num [chanceA]

/-- The animal world meets the per-generation premise `OneEarthGen`. -/
theorem oneEarthGen_animal : OneEarthGen animalC where
  on_earth _ := rfl
  gen_surjective n := ⟨(n, false), rfl⟩
  weight_eq n := (animal_genWeight n).trans (animal_genWeight 0).symm
  nonempty := ⟨0⟩

/-- The animal world does not meet `OneEarth`: generation 0 has two beings. -/
theorem not_oneEarth_animal : ¬ OneEarth animalC := fun h =>
  absurd (h.gen_bijective.1 (show animalWorld.gen (0, false) = animalWorld.gen (0, true) from rfl)) (by simp)

/-- Earth's environment in the animal world follows `envA`. -/
theorem animal_env (l : Bool) (s : Fin 2) (n : ℕ) : animalC.env l s .earth n = envA l n := by
  simp [envAt]

/-- The present state of Earth's environment in the animal world is 2, whatever the law. -/
theorem animal_present : ∀ l s, animalC.env l s .earth 0 = 2 := fun l s => by
  rw [animal_env]
  rcases l with _ | _ <;> rfl

/-- In the animal world the environment matters enough at its present state 2: the tangents hold with `t = 2`,
`a = 1`, `c = 1`, `ρ = 1`, and the margin is 1 (it does not regrow, but every being enjoys it). -/
theorem animal_mattersEnough : MattersEnough animalC 2 2 1 1 1 where
  tangents :=
    { a_nonneg := zero_le_one
      good_le := fun b x e _ _ => by
        show x + e ≤ 2 + 1 * (x - (2 - 2)) + 1 * (e - 2)
        linarith
      regen_le := fun e _ => by
        show e ≤ 2 + 1 * (e - 2)
        linarith }
  margin := by norm_num

/-- In the animal world the sustaining law gives every being, individual or dolphin, the sustainable welfare 2. -/
theorem animal_floor : ∀ s b, (2 : ℝ) ≤ animalC.welfare true s b := by
  intro s b
  rcases b with ⟨n, _ | _⟩ <;> simp [envAt, envA, shareA, useA]

/-- Under the law `false` the individual of generation 1 has welfare 1, below the sustainable 2. -/
theorem animal_welfare_false_one (s : Fin 2) : animalC.welfare false s (1, false) = 1 := by
  show useA false 1 + envAt false .earth 1 - 0 = 1
  rw [show useA false 1 = 0 from rfl, show envAt false .earth 1 = 1 by simp [envAt, envA]]
  norm_num

/-- In the animal world the sustaining law is justified: the law `false` leaves the individual of generation 1 below
the sustainable welfare 2, so it is not superior (`not_superior_of_floor`). -/
theorem animal_sustain_justified : animalC.Justified true := by
  refine ⟨Set.mem_univ _, fun l' _ hsup => ?_⟩
  cases l'
  · exact not_superior_of_floor animal_floor ⟨0, (1, false), by rw [animal_welfare_false_one]; norm_num⟩ hsup
  · exact Contract.not_superior_of_le (fun _ _ => le_rfl) hsup

/-- The law `false` runs Earth's environment down for good: from generation 1 on it stands 1 below its present
state, in every state of the world. -/
theorem animal_not_forGood : ¬ ProtectsEnvForGood animalC false := by
  refine fun h => h ⟨1, one_pos, fun s => eventually_atTop.2 ⟨1, fun n hn => ?_⟩⟩
  rw [animal_env, animal_env]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  norm_num [envA]

/-- **A person and a dolphin in every generation: the per-generation premises hold, and the derivation applies.** In
the animal world every generation has an individual and a dolphin of lower standing, `OneEarth` fails, and every
premise of `justified_protectsEnvForGood_gen` holds: `OneEarthGen`, the present state fixed at 2, `MattersEnough` at
2 (margin 1), and a feasible law guaranteeing every being the sustainable welfare 2. That law is justified, and
protects the environment for good and in the strong sense; the law that runs the environment down is not justified
(by `justified_protectsEnvForGood_gen`). -/
theorem oneEarthGen_with_animal :
    OneEarthGen animalC ∧ (∃ b b', animalWorld.kind b = .animal ∧ animalWorld.kind b' = .human ∧
      animalC.standing (animalWorld.lineage b) < animalC.standing (animalWorld.lineage b')) ∧
    ¬ OneEarth animalC ∧ (∀ l s, animalC.env l s .earth 0 = 2) ∧ MattersEnough animalC 2 2 1 1 1 ∧
    true ∈ animalC.feasible ∧ (∀ s b, (2 : ℝ) ≤ animalC.welfare true s b) ∧
    animalC.Justified true ∧ ProtectsEnvForGood animalC true ∧ animalC.ProtectsEnv true ∧
    ¬ animalC.Justified false :=
  ⟨oneEarthGen_animal, ⟨(0, true), (0, false), rfl, rfl, by norm_num [chanceA]⟩, not_oneEarth_animal,
    animal_present, animal_mattersEnough, Set.mem_univ _, animal_floor, animal_sustain_justified,
    justified_protectsEnvForGood_gen oneEarthGen_animal animal_present animal_mattersEnough (Set.mem_univ true)
      animal_floor animal_sustain_justified,
    protectsEnv_of_floor_gen oneEarthGen_animal animal_present animal_mattersEnough one_pos animal_floor,
    fun h => animal_not_forGood (justified_protectsEnvForGood_gen oneEarthGen_animal animal_present
      animal_mattersEnough (Set.mem_univ true) animal_floor h)⟩

/-! ### A renewable environment beside a person and a dolphin: the per-generation tangent at work

The animal world again (an individual of chance 2/3 and a dolphin of chance 1/3 in every generation), now with an
environment that regrows by 1 a generation at its present state 2. Under the sustaining law each generation takes the
regrowth, 1, and shares it equally: each being gets `1/2` and the environment stays at 2. Under the law `false`
generation 0 takes 2 and every later generation 1, so the environment stands at 1 for ever. A being's welfare is its
share, up to `1/2` (more is of no use to it), plus its generation's environment. `MattersEnough` fails for every
`a > 0` (`no_regrowth_of_two_gen`: each being would have to take the whole regrowth), while `MattersEnoughGen` holds
with `a = 1/3`, and the per-generation derivation applies. -/

/-- What each generation takes from Earth in the renewable world: the regrowth, 1, under the sustaining law; under
the law `false`, 2 in generation 0 and 1 after. -/
def useR : Bool → ℕ → ℝ
  | true, _ => 1
  | false, 0 => 2
  | false, _ + 1 => 1

/-- Earth's environment in the renewable world: 2 for ever under the sustaining law; 2 then 1 for ever under `false`. -/
def envR : Bool → ℕ → ℝ
  | true, _ => 2
  | false, 0 => 2
  | false, _ + 1 => 1

/-- The environment of a place in the renewable world (off Earth it stays at 2). -/
noncomputable def envRAt (l : Bool) (p : Place) (n : ℕ) : ℝ := if p = .earth then envR l n else 2

/-- Shares in the renewable world: each being of a generation gets half of what its generation takes. -/
noncomputable def shareR (l : Bool) (b : ℕ × Bool) : ℝ := useR l b.1 / 2

theorem useR_nonneg (l : Bool) (n : ℕ) : 0 ≤ useR l n := by
  rcases l with _ | _ <;> rcases n with _ | n <;> norm_num [useR]

theorem shareR_nonneg (l : Bool) (b : ℕ × Bool) : 0 ≤ shareR l b := div_nonneg (useR_nonneg l b.1) (by norm_num)

/-- **The contract of the renewable world.** As `animalC`, with Earth regrowing by 1 a generation, and a being's
welfare `min (share, 1/2) + environment`. Every axiom of `Lex.Axioms` holds. -/
noncomputable abbrev renewC : Contract animalWorld where
  Law := Bool
  feasible := Set.univ
  State := Fin 2
  states := Finset.univ
  mem_states := Finset.mem_univ
  prob _ := 1
  prob_pos _ := one_pos
  bad s b := b.2 = false ∧ b.1 % 2 = s.val
  bad_actor _ _ h := h.1
  some_bad s := ⟨(s.val, false), rfl, Nat.mod_eq_of_lt s.isLt⟩
  some_good s := ⟨(s.val + 1, false), rfl, fun h => by
    have h2 : (s.val + 1) % 2 = s.val := h.2
    have h3 := s.isLt
    generalize s.val = k at h2 h3
    omega⟩
  bad_possible b hb := ⟨⟨⟨b.1 % 2, Nat.mod_lt _ (by norm_num)⟩, hb, rfl⟩,
    ⟨⟨(b.1 + 1) % 2, Nat.mod_lt _ (by norm_num)⟩,
      fun h => (fun k : ℕ => show ¬ k % 2 = (k + 1) % 2 by omega) b.1 h.2⟩⟩
  bad_chance_eq b b' hb hb' := by
    replace hb : b.2 = false := hb
    replace hb' : b'.2 = false := hb'
    simp only [Finset.sum_filter, Fin.sum_univ_two]
    rcases Nat.mod_two_eq_zero_or_one b.1 with h | h <;>
      rcases Nat.mod_two_eq_zero_or_one b'.1 with h' | h' <;> simp [h, h', hb, hb']
  chance := chanceA
  chance_pos b := by rcases b with ⟨n, _ | _⟩ <;> norm_num [chanceA]
  standing := chanceA
  standing_split L := by
    have h : (animalWorld.finite_lineage L).toFinset = {L} := by ext b; simp
    rw [h, Finset.sum_singleton]
  copies_equal b b' h := by rw [show b = b' from h]
  persons_equal b b' hb hb' := by
    rcases b with ⟨n, _ | _⟩ <;> rcases b' with ⟨n', _ | _⟩ <;> simp_all [kindA, chanceA]
  animal_lower b b' hb hb' := by
    rcases b with ⟨n, _ | _⟩ <;> rcases b' with ⟨n', _ | _⟩ <;> simp [kindA] at hb hb'
    norm_num [chanceA]
  welfare l _ b := min (shareR l b) (1 / 2) + envRAt l .earth b.1 - 0
  suffering _ _ _ := 0
  share l _ b := shareR l b
  good _ x e := min x (1 / 2) + e
  env l _ p n := envRAt l p n
  use l _ p n := if p = .earth then useR l n else 0
  regen p e := if p = .earth then e + 1 else e
  suffering_nonneg _ _ _ := le_rfl
  suffering_sentient _ _ _ h := absurd trivial h
  consents _ _ _ := False
  consents_party _ _ _ h := h.elim
  welfare_eq _ _ _ := rfl
  good_mono_share _ _ _ _ h := by
    show min _ (1 / 2) + _ ≤ min _ (1 / 2) + _
    linarith [min_le_min_right (1 / 2 : ℝ) h]
  good_mono_env _ _ _ _ h := by
    show min _ (1 / 2) + _ ≤ min _ (1 / 2) + _
    linarith
  use_nonneg l _ p n := by
    split_ifs
    exacts [useR_nonneg l n, le_rfl]
  env_nonneg l _ p n := by
    unfold envRAt
    split_ifs
    · rcases l with _ | _ <;> rcases n with _ | n <;> norm_num [envR]
    · norm_num
  env_step l _ p n := by
    unfold envRAt
    split_ifs
    · rcases l with _ | _ <;> rcases n with _ | n <;> norm_num [envR, useR]
    · norm_num
  regen_mono p a b h := by
    show (if p = .earth then a + 1 else a) ≤ (if p = .earth then b + 1 else b)
    split_ifs <;> linarith
  share_nonneg l _ b := shareR_nonneg l b
  budget l _ p n g hg := by
    split_ifs with hp
    · have hsub : g ⊆ {(n, false), (n, true)} := by
        rintro ⟨m, d⟩ hb
        have hm : m = n := (hg _ hb).2
        subst hm
        cases d <;> simp
      calc ∑ b ∈ g, shareR l b ≤ ∑ b ∈ ({(n, false), (n, true)} : Finset (ℕ × Bool)), shareR l b :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun b _ _ => shareR_nonneg l b
        _ = useR l n := by
            rw [Finset.sum_pair (by simp)]
            simp only [shareR]
            ring
    · exact (Finset.sum_eq_zero fun b hb => absurd (hg b hb).1.symm hp).le
  Action := Unit
  act _ _ _ := ()
  payoffIf l _ b _ := min (shareR l b) (1 / 2) + envRAt l .earth b.1 - 0
  malice _ _ _ := 0
  malice_nonneg _ _ _ := le_rfl
  malice_good _ _ _ _ := rfl
  payoff_act _ _ _ := (add_zero _).symm
  selfish _ _ := True
  self_interest _ _ _ _ _ _ := le_rfl
  mostly_selfish _ _ := by simp
  holds _ _ _ := True
  free _ _ _ := True
  Measure := Unit
  inForce _ _ := False
  without l _ := l
  without_feasible _ _ hl _ := hl
  Office := Unit
  Act := Unit
  coercive _ := False
  checks _ _ _ := True
  needs _ _ := Set.univ
  power _ _ _ _ := 0
  power_nonneg _ _ _ _ := le_rfl
  power_total _ _ _ _ := by simp
  Level := Unit
  Task := Unit
  smaller _ _ := False
  scope _ := Set.univ
  affected _ := Set.univ
  able _ _ := True
  assigned _ _ := ()
  smaller_scope _ _ h := h.elim
  smaller_irrefl _ h := h
  able_scope _ _ _ := subset_rfl

/-- Every generation of the renewable world weighs 1 behind the veil. -/
theorem renew_genWeight (n : ℕ) : genWeight renewC n = 1 := by
  rw [genWeight, atGen_animal, Finset.sum_pair (by simp)]
  norm_num [chanceA]

/-- The renewable world meets `OneEarthGen`. -/
theorem oneEarthGen_renew : OneEarthGen renewC where
  on_earth _ := rfl
  gen_surjective n := ⟨(n, false), rfl⟩
  weight_eq n := (renew_genWeight n).trans (renew_genWeight 0).symm
  nonempty := ⟨0⟩

/-- Earth's environment in the renewable world follows `envR`. -/
theorem renew_env (l : Bool) (s : Fin 2) (n : ℕ) : renewC.env l s .earth n = envR l n := by
  simp [envRAt]

/-- The present state of Earth's environment in the renewable world is 2, whatever the law. -/
theorem renew_present : ∀ l s, renewC.env l s .earth 0 = 2 := fun l s => by
  rw [renew_env]
  rcases l with _ | _ <;> rfl

/-- **The environment regrows at its present state**: `regen 2 = 3`. -/
theorem renew_regrows : (2 : ℝ) < renewC.regen .earth 2 := by
  show (2 : ℝ) < if Place.earth = Place.earth then 2 + 1 else 2
  norm_num

/-- Under the sustaining law every being, individual or dolphin, has the sustainable welfare `5/2`. -/
theorem renew_floor : ∀ s b, (5 / 2 : ℝ) ≤ renewC.welfare true s b := by
  intro s b
  show (5 / 2 : ℝ) ≤ min (useR true b.1 / 2) (1 / 2) + envRAt true .earth b.1 - 0
  simp [useR, envRAt, envR]
  norm_num

/-- Under the law `false` the individual of generation 1 has welfare `3/2`. -/
theorem renew_welfare_false_one (s : Fin 2) : renewC.welfare false s (1, false) = 3 / 2 := by
  show min (useR false 1 / 2) (1 / 2) + envRAt false .earth 1 - 0 = 3 / 2
  simp [useR, envRAt, envR]
  norm_num

/-- **The per-generation tangent holds in the renewable world**, with `t = 5/2`, `a = 1/3`, `c = 1`, `ρ = 1`: a
generation's weighted welfare `(2/3)(min (x₀, 1/2) + e - 5/2) + (1/3)(min (x₁, 1/2) + e - 5/2)` is at most
`(1/3)(x₀ + x₁ - 1) + (e - 2)`. -/
theorem renew_mattersEnoughGen : MattersEnoughGen renewC 2 (5 / 2) (1 / 3) 1 1 where
  tangents :=
    { a_nonneg := by norm_num
      gen_le := fun n x e hx _ => by
        rw [renew_genWeight, atGen_animal, Finset.sum_pair (by simp), Finset.sum_pair (by simp)]
        show chanceA (n, false) * (min (x (n, false)) (1 / 2) + e - 5 / 2) +
            chanceA (n, true) * (min (x (n, true)) (1 / 2) + e - 5 / 2) ≤
          1 * (1 / 3 * (x (n, false) + x (n, true) - ((if Place.earth = Place.earth then 2 + 1 else 2) - 2)) +
            1 * (e - 2))
        simp only [chanceA, ite_true]
        have h0 := hx (n, false)
        have h1 := hx (n, true)
        rcases le_total (x (n, false)) (1 / 2) with ha | ha <;>
          rcases le_total (x (n, true)) (1 / 2) with hb | hb
        · rw [min_eq_left ha, min_eq_left hb]; linarith
        · rw [min_eq_left ha, min_eq_right hb]; linarith
        · rw [min_eq_right ha, min_eq_left hb]; linarith
        · rw [min_eq_right ha, min_eq_right hb]; linarith
      regen_le := fun e _ => by
        show (if Place.earth = Place.earth then e + 1 else e) ≤
          (if Place.earth = Place.earth then 2 + 1 else 2) + 1 * (e - 2)
        simp only [ite_true]
        linarith }
  margin := by norm_num

/-- **`MattersEnough` fails in the renewable world for every `a > 0`** (and every `t` the sustaining law meets): two
beings share each generation, and the environment regrows at its present state (`no_regrowth_of_two_gen`). -/
theorem renew_not_mattersEnough {t a c ρ : ℝ} (ht : t ≤ 5 / 2) (ha : 0 < a) : ¬ MattersEnough renewC 2 t a c ρ :=
  fun hM => absurd (no_regrowth_of_two_gen oneEarthGen_renew renew_present hM ha
    (fun s b => ht.trans (renew_floor s b)) (b := (0, false)) (b' := (0, true)) (by simp) rfl rfl)
    (not_le.2 renew_regrows)

/-- The sustaining law is justified in the renewable world: `false` leaves the individual of generation 1 below
`5/2`. -/
theorem renew_sustain_justified : renewC.Justified true := by
  refine ⟨Set.mem_univ _, fun l' _ hsup => ?_⟩
  cases l'
  · exact not_superior_of_floor renew_floor ⟨0, (1, false), by rw [renew_welfare_false_one]; norm_num⟩ hsup
  · exact Contract.not_superior_of_le (fun _ _ => le_rfl) hsup

/-- The law `false` runs Earth's environment down for good. -/
theorem renew_not_forGood : ¬ ProtectsEnvForGood renewC false := by
  refine fun h => h ⟨1, one_pos, fun s => eventually_atTop.2 ⟨1, fun n hn => ?_⟩⟩
  rw [renew_env, renew_env]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  norm_num [envR]

/-- **E4 beside an animal, for a renewable environment** (the per-generation tangent lifts `no_regrowth_of_two_gen`'s
restriction). In the renewable world every generation holds an individual and a dolphin of lower standing, Earth
regrows at its present state, resources matter (`a = 1/3 > 0`), and `MattersEnough` fails for every `a > 0`; yet
`MattersEnoughGen` holds, a feasible law guarantees every being the sustainable welfare `5/2`, that law is justified
and protects Earth's environment for good and in the strong sense, and the law that runs it down is not justified
(by `justified_protectsEnvForGood_genM`). Every chooser. -/
theorem renewable_with_animal :
    OneEarthGen renewC ∧ (2 : ℝ) < renewC.regen .earth 2 ∧
      (∀ t a c ρ : ℝ, t ≤ 5 / 2 → 0 < a → ¬ MattersEnough renewC 2 t a c ρ) ∧
      MattersEnoughGen renewC 2 (5 / 2) (1 / 3) 1 1 ∧ (∀ s b, (5 / 2 : ℝ) ≤ renewC.welfare true s b) ∧
      renewC.Justified true ∧ ProtectsEnvForGood renewC true ∧ renewC.ProtectsEnv true ∧
      ¬ renewC.Justified false :=
  ⟨oneEarthGen_renew, renew_regrows, fun _ _ _ _ ht ha => renew_not_mattersEnough ht ha,
    renew_mattersEnoughGen, renew_floor, renew_sustain_justified,
    justified_protectsEnvForGood_genM oneEarthGen_renew renew_present renew_mattersEnoughGen (Set.mem_univ true)
      renew_floor renew_sustain_justified,
    protectsEnv_of_floor_genM oneEarthGen_renew renew_present renew_mattersEnoughGen (by norm_num) renew_floor,
    fun h => renew_not_forGood (justified_protectsEnvForGood_genM oneEarthGen_renew renew_present
      renew_mattersEnoughGen (Set.mem_univ true) renew_floor h)⟩

end Lex.Environment

/-! ## Moved here: E4 at any place; an endless world with G3 (from `Lex.Space`) -/

namespace Lex.Environment

open Finset Filter
variable {W : World} {C : Contract W}

/-- **E4 for good at a place**: under `l` the environment of the place `p` is not kept below the level `ê` by a fixed
margin, in every state, from some generation on. With `p = .earth` and `ê` Earth's present state this is the core's
`ProtectsEnvForGood`; with `p` a colony and `ê` the colony's state at its founding, it is the colony's E4. -/
def NotBelowForGoodAt (C : Contract W) (p : Place) (ê : ℝ) (l : C.Law) : Prop :=
  ¬ ∃ δ > 0, ∀ s, ∀ᶠ n in atTop, C.env l s p n ≤ ê - δ

/-- **Premise (tangents at the place `p`)**: `Lex.Environment`'s `Tangents`, read at any place. At the level `ê`
welfare and regrowth lie below their tangents, for every being at `p`. -/
structure TangentsAt (C : Contract W) (p : Place) (ê t a c ρ : ℝ) : Prop where
  a_nonneg : 0 ≤ a
  good_le : ∀ b, W.place b = p → ∀ x e, 0 ≤ x → 0 ≤ e →
    C.good b x e ≤ t + a * (x - (C.regen p ê - ê)) + c * (e - ê)
  regen_le : ∀ e, 0 ≤ e → C.regen p e ≤ C.regen p ê + ρ * (e - ê)

/-- **Premise (the place's environment matters enough to its later generations)**: `Lex.Environment`'s
`MattersEnough`, read at any place. -/
structure MattersEnoughAt (C : Contract W) (p : Place) (ê t a c ρ : ℝ) : Prop where
  tangents : TangentsAt C p ê t a c ρ
  margin : 0 < a * (ρ - 1) + c

/-- Earth's premise is the case `p = .earth`. -/
theorem MattersEnoughAt.ofEarth {ê t a c ρ : ℝ} (h : MattersEnough C ê t a c ρ) :
    MattersEnoughAt C .earth ê t a c ρ :=
  ⟨⟨h.tangents.a_nonneg, fun b _ x e hx he => h.tangents.good_le b x e hx he, h.tangents.regen_le⟩, h.margin⟩


namespace Line

/-- The open-world bound of the tipping models: welfare tables bounded by `B`. -/
theorem line_use_nonneg {w : ℕ → ℝ} {B : ℝ} (hw : ∀ n, |w n| ≤ B) (n : ℕ) :
    0 ≤ max (w n) 0 + B - max (w (n + 1)) 0 := by
  have h1 : max (w (n + 1)) 0 ≤ B :=
    max_le ((le_abs_self (w (n + 1))).trans (hw (n + 1))) ((abs_nonneg (w (n + 1))).trans (hw (n + 1)))
  have h2 : 0 ≤ max (w n) 0 := le_max_right _ _
  linarith

/-- Who is bad in the endless models: being `b` in the state `b mod 3`. -/
def bad3 (s : Fin 3) (b : ℕ) : Prop := b % 3 = s.val

/-- In state `s` the being `s` is bad. -/
theorem bad3_self (s : Fin 3) : bad3 s s.val := Nat.mod_eq_of_lt s.isLt

/-- In state `s` the being `s + 1` is good. -/
theorem not_bad3_succ (s : Fin 3) : ¬ bad3 s (s.val + 1) := by
  unfold bad3
  have := s.isLt
  omega

/-- Every being is bad in the state of its residue. -/
theorem bad3_mod (b : ℕ) : bad3 ⟨b % 3, Nat.mod_lt _ (by norm_num)⟩ b := rfl

/-- And good in the next one. -/
theorem not_bad3_mod_succ (b : ℕ) : ¬ bad3 ⟨(b + 1) % 3, Nat.mod_lt _ (by norm_num)⟩ b := by
  show ¬ b % 3 = (b + 1) % 3
  omega

open Classical in
/-- With three states, every being is bad in exactly one: `n` in the state `n mod 3`. -/
theorem bad3_sum (b : ℕ) : ∑ _s ∈ (univ : Finset (Fin 3)).filter (fun s => bad3 s b), (1 : ℝ) = 1 := by
  have : (univ : Finset (Fin 3)).filter (fun s => bad3 s b) = {⟨b % 3, Nat.mod_lt _ (by norm_num)⟩} := by
    ext s
    rw [Finset.mem_filter, Finset.mem_singleton, Fin.ext_iff]
    simp only [Finset.mem_univ, true_and, bad3]
    exact eq_comm
  rw [this, Finset.sum_singleton]

/-- **An endless world for the tipping models**: `Lex.earthWorld` (one individual per generation, on
Earth), three equally likely states with being `n` bad in the state `n mod 3` (G1–G3), any welfare table bounded by
`B`. The environment is slack (each generation's environment carries its welfare). Every axiom of `Lex.Axioms`
holds. -/
noncomputable abbrev lineC (L : Type) (F : Set L) (w : L → Fin 3 → ℕ → ℝ) (B : ℝ)
    (hw : ∀ l s n, |w l s n| ≤ B) : Contract earthWorld where
  Law := L
  feasible := F
  State := Fin 3
  states := univ
  mem_states := mem_univ
  prob _ := 1
  prob_pos _ := one_pos
  bad := bad3
  bad_actor _ _ _ := trivial
  some_bad s := ⟨s.val, bad3_self s⟩
  some_good s := ⟨s.val + 1, trivial, not_bad3_succ s⟩
  bad_possible b _ := ⟨⟨_, bad3_mod b⟩, ⟨_, not_bad3_mod_succ b⟩⟩
  bad_chance_eq b b' _ _ := (bad3_sum b).trans (bad3_sum b').symm
  chance _ := 1
  chance_pos _ := one_pos
  standing _ := 1
  standing_split L := by simp
  copies_equal _ _ _ := rfl
  persons_equal _ _ _ _ := rfl
  animal_lower _ _ h _ := by cases h
  welfare l s n := w l s n
  suffering l s n := max (-w l s n) 0
  share _ _ _ := 0
  good _ x e := x + e
  env l s _ n := max (w l s n) 0
  use l s _ n := max (w l s n) 0 + B - max (w l s (n + 1)) 0
  regen _ x := x + B
  suffering_nonneg _ _ _ := le_max_right _ _
  suffering_sentient _ _ _ h := absurd trivial h
  consents _ _ _ := False
  consents_party _ _ _ h := h.elim
  welfare_eq l s n := by
    show w l s n = 0 + max (w l s n) 0 - max (-w l s n) 0
    rw [zero_add]
    exact (max_zero_sub_max_neg_zero_eq_self _).symm
  good_mono_share _ _ _ _ h := by simpa using h
  good_mono_env _ _ _ _ h := by simpa using h
  use_nonneg l s _ n := line_use_nonneg (fun k => hw l s k) n
  env_nonneg _ _ _ _ := le_max_right _ _
  env_step _ _ _ _ := by ring
  regen_mono _ _ _ h := by simpa using h
  share_nonneg _ _ _ := le_rfl
  budget l s _ n _ _ := by
    simp only [Finset.sum_const_zero]
    exact line_use_nonneg (fun k => hw l s k) n
  Action := Unit
  act _ _ _ := ()
  payoffIf l s n _ := w l s n
  malice _ _ _ := 0
  malice_nonneg _ _ _ := le_rfl
  malice_good _ _ _ _ := rfl
  payoff_act _ _ _ := by simp
  selfish _ _ := True
  self_interest _ _ _ _ _ _ := le_rfl
  mostly_selfish _ _ := by simp
  holds _ _ _ := True
  free _ _ _ := True
  Measure := Unit
  inForce _ _ := False
  without l _ := l
  without_feasible _ _ hl _ := hl
  Office := Unit
  Act := Unit
  coercive _ := False
  checks _ _ _ := True
  needs _ _ := Set.univ
  power _ _ _ _ := 0
  power_nonneg _ _ _ _ := le_rfl
  power_total _ _ _ _ := by simp
  Level := Unit
  Task := Unit
  smaller _ _ := False
  scope _ := Set.univ
  affected _ := Set.univ
  able _ _ := True
  assigned _ _ := ()
  smaller_scope _ _ h := h.elim
  smaller_irrefl _ h := h
  able_scope _ _ _ := subset_rfl

/-- The veil's value in a `lineC` contract: the sum over the three states and the generations up to the horizon. -/
theorem lineC_value {L : Type} {F : Set L} {w : L → Fin 3 → ℕ → ℝ} {B : ℝ} {hw : ∀ l s n, |w l s n| ≤ B}
    (T : ℕ) (φ : ℝ → ℝ) (l : L) :
    (lineC L F w B hw).value T φ l = ∑ s : Fin 3, ∑ n ∈ range (T + 1), φ (w l s n) := by
  simp only [Contract.value, Environment.upto_earth]
  simp

/-- **G3 holds in every `lineC` model**: each being is bad in one of three equally likely states. -/
theorem lineC_badMinority {L : Type} {F : Set L} {w : L → Fin 3 → ℕ → ℝ} {B : ℝ} {hw : ∀ l s n, |w l s n| ≤ B} :
    BadMinority (lineC L F w B hw) := by
  refine ⟨fun b _ => ?_⟩
  have h1 : Contract.pBad (lineC L F w B hw) b = 1 := bad3_sum b
  rw [h1]
  show (2 : ℝ) * 1 < ∑ s ∈ (univ : Finset (Fin 3)), (1 : ℝ)
  norm_num

end Line

end Lex.Environment
