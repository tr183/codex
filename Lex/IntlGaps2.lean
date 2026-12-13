/-
Lex.IntlGaps2: further results for the international chapter that the Codex had marked as not yet derived.

Every chooser means every increasing concave `φ` (`Chooser`). "Clean" means a model without the veil.

**1. Occupation: the occupant as guardian, and only as guardian (Part VIII).** An occupant governs beings who are not
its members. What the veil allows it follows from results already derived, read for occupation:
- Over occupied beings who cannot judge their own good, the occupant's measures are judged as guardianship is: the
  restated freedom clause is the veil's own verdict (`occupant_guardianship`, from `Freedom.guardianship`).
- Over occupied beings who can, no hard paternalism: a curtailment that protects nobody else breaks the restated
  freedom clause (`occupant_no_paternalism`), and a curtailment whose lift is better for the being and no worse for
  anyone is not justified (`occupant_curtailment_not_justified`).
- Extraction: a shift of welfare from the occupied to others, where a harmed occupied being starts no higher than every
  gainer, is not every chooser's rule (`occupant_extraction_not_every_chooser`).
- Review: where the occupant, when bad, harms an occupied being, review that removes the harm is superior
  (`occupant_review_superior`).

**2. Detention of prisoners who run on hardware (Article I54, beyond (3)).** Among conditions of detention that
protect every other being as well, the one least restrictive for the prisoner is the only one that can be justified
(`detention_least_restrictive`): fewer computing resources, less contact, a slower clock than the detention needs are
rejected by every chooser. Reading a prisoner's memory is an exposure of its personal data to its holder: where it is
justified, it protects some specific other being directly (`memory_reading_boundary`, from `Speech.privacy_boundary`);
without that, it is not justified (`memory_reading_not_justified`).

**3. Refugees' own choice of destination in the quota market (Article I49(4)).** Clean. Each refugee `r` values a
destination `i` at `v r i`; polity `i` bears the hosting cost `K i n` for `n` refugees (any cost function). With a
price `p i` paid to polity `i` per refugee hosted, if each refugee chooses the destination best for it net of the price
and each polity hosts the number it would choose at that price, the assignment maximizes the total surplus, the
refugees' values less the hosting costs, over every assignment (`choice_market_efficient`). The quota market of
Article I49(4) without choice is the case of equal values; letting refugees choose gains exactly the difference in
their values at the same loads (`choice_gain`), and an assignment that ignores the refugees' values loses strictly
whenever some refugee prefers strictly another destination at no change in the loads (`choice_gain_strict`,
`swap_example`).

**4. The climate economy over generations (Article I2(6)).** In the core's environment (E1, E2): abatement now never
lowers the environment of a later generation (`env_ge_of_use_le`); with affine regrowth at the rate `ρ` it raises the
environment of generation `n + 1` by exactly `ρ^n` per unit (`env_gap`), so a later being whose good is linear in the
environment gains a fixed amount per unit (`abatement_benefit`), the `β` of `International.Economy`, falling with the
generation where regrowth is partial; the generation that abates gains nothing from it
(`present_generation_no_benefit`), so a polity of that generation alone abates nothing
(`present_polity_abates_nothing`). The one-period model is exact under affine regrowth and goods linear in the
environment; otherwise it is the first-order approximation.
-/
import Lex.IntlGaps
import Lex.Freedom
import Lex.Speech
import Lex.AIGovernance

open Finset

namespace Lex.IntlGaps2

open Contract

/-! ## 1. Occupation -/

section Occupation

variable {W : World} {C : Contract W} {compt : C.State → W.Being → Prop}
  {lift : C.Law → W.Being → W.Liberty → C.Law}

/-- **The occupant as guardian** (Part VIII; every chooser, no premise). For an occupied being that cannot judge its
own good in any state, every justified law of occupation meets the restated freedom clause for each of its liberties:
the occupant may curtail it exactly as the veil would for its guardian. -/
theorem occupant_guardianship {l : C.Law} (h : C.Justified l) {b : W.Being} {x : W.Liberty}
    (hb : ∀ s, ¬ compt s b) (hf : lift l b x ∈ C.feasible) :
    ¬ SuperiorP C (judged C compt l (lift l b x) b) (C.welfare l) :=
  Freedom.guardianship (compt := compt) (lift := lift) h hb hf

/-- **No hard paternalism by an occupant** (Part VIII; every chooser). A curtailment of a liberty of an occupied being
with capacity, protecting nobody else, breaks the restated freedom clause whenever the liberty is of some use to the
being in some state. -/
theorem occupant_no_paternalism {l : C.Law} {b : W.Being} {x : W.Liberty} (hb : ∀ s, compt s b)
    (hx : ¬ C.free l b x) (hf : lift l b x ∈ C.feasible)
    (hothers : ∀ s c, c ≠ b → C.welfare l s c ≤ C.welfare (lift l b x) s c)
    (hgain : ∃ s, C.welfare l s b < C.welfare (lift l b x) s b) : ¬ ExAnteFreedom C compt lift l :=
  Freedom.not_exAnteFreedom_of_selfRegarding hb hx hf hothers hgain

/-- **A curtailment that protects nobody is not justified** (Part VIII; every chooser). If lifting an occupant's
curtailment of a liberty of an occupied being leaves the being no worse off in every state and better off in some, and
no other being worse off, the law of occupation is not justified. -/
theorem occupant_curtailment_not_justified {l l' : C.Law} {b : W.Being} (hf : l' ∈ C.feasible)
    (hb : ∀ s, C.welfare l s b ≤ C.welfare l' s b) (hlt : ∃ s, C.welfare l s b < C.welfare l' s b)
    (hothers : ∀ s c, c ≠ b → C.welfare l s c ≤ C.welfare l' s c) : ¬ C.Justified l := by
  refine Contract.not_justified_of_better hf (fun s c => ?_) ?_
  · by_cases hc : c = b
    · subst hc; exact hb s
    · exact hothers s c hc
  · obtain ⟨s, hs⟩ := hlt; exact ⟨s, b, hs⟩

/-- **Extraction from the occupied is not every chooser's rule** (Part VIII). If a law of occupation shifts welfare by
fixed amounts (`Bridges.Shift`) and some occupied being it harms starts no higher than every being that gains (the
occupant's members among them), not every chooser weakly prefers it. -/
theorem occupant_extraction_not_every_chooser [Nonempty C.State] {lX lN : C.Law} (H : Bridges.Shift C lX lN)
    {h : W.Being} (hh : h ∈ H.G) (harm : H.gain h < 0) (hpoor : ∀ i ∈ H.G, 0 ≤ H.gain i → H.base h ≤ H.base i) :
    ¬ C.Prefers lX lN :=
  IntlGaps.Shift.not_prefers_of_low_loser H hh harm hpoor

/-- **Review of the occupant's acts** (Part VIII; every chooser weakly, the utilitarian strictly). The occupant is an
actor, bad in some state (G2). Where, when bad, it harms an occupied being, and review removes that harm, making no
being better off under the unreviewed law, review is superior. -/
theorem occupant_review_superior {lU lR : C.Law} {k t : W.Being} (h : Contract.HarmInBadHands C lU lR k t) :
    C.Superior lR lU :=
  h.superior

end Occupation

/-! ## 2. Detention of prisoners who run on hardware -/

section Detention

variable {W : World} {C : Contract W}

/-- **The least restrictive condition of detention** (Article I54; every chooser). If a condition of detention `lB`
(more computing resources, contact, a clock at the normal speed) protects every other being as well as `lA` and leaves
the prisoner no worse off in any state and better off in some, the condition `lA` is not justified. -/
theorem detention_least_restrictive {lA lB : C.Law} {b : W.Being} (hf : lB ∈ C.feasible)
    (hothers : ∀ s c, c ≠ b → C.welfare lA s c ≤ C.welfare lB s c) (hb : ∀ s, C.welfare lA s b ≤ C.welfare lB s b)
    (hlt : ∃ s, C.welfare lA s b < C.welfare lB s b) : ¬ C.Justified lA :=
  fun hj => hj.2 lB hf (AIGovernance.control_beats_suspension hothers hb hlt)

/-- **Reading a prisoner's memory** (Article I54; every chooser). Read as an exposure of the prisoner's personal data
to the detaining power (an actor, bad in some state), a justified law that reads it protects some specific other being
directly: one of `D`, the beings the reading protects, can expect strictly less without it by some chooser's lights. -/
theorem memory_reading_boundary {lR lN : C.Law} {a d : W.Being} {D : Set W.Being} (h : C.Justified lR)
    (hf : lN ∈ C.feasible) (he : Speech.Exposure C lR lN a d) (hD : Speech.DirectHarmOnly C lR lN d D) :
    ∃ c ∈ D, c ≠ d ∧ ∃ φ, Chooser φ ∧ C.expect φ lN c < C.expect φ lR c :=
  Speech.privacy_boundary h hf he hD

/-- **Reading that protects nobody is not justified** (Article I54; every chooser). -/
theorem memory_reading_not_justified {lR lN : C.Law} {a d : W.Being} (hf : lN ∈ C.feasible)
    (he : Speech.Exposure C lR lN a d) (hD : Speech.DirectHarmOnly C lR lN d ∅) : ¬ C.Justified lR :=
  Speech.not_justified_exposure hf he hD

end Detention

/-! ## 3. Refugees' choice of destination -/

section RefugeeChoice

variable {R I : Type*} [Fintype R] [Fintype I] [DecidableEq I]

/-- The number of refugees the assignment `d` sends to the destination `i`. -/
def load (d : R → I) (i : I) : ℕ := (univ.filter fun r => d r = i).card

/-- The total surplus of an assignment: the refugees' values less the hosting costs. -/
noncomputable def surplus (v : R → I → ℝ) (K : I → ℕ → ℝ) (d : R → I) : ℝ :=
  ∑ r, v r (d r) - ∑ i, K i (load d i)

/-- Prices paid per refugee sum, over refugees, to the price times the load, over destinations. -/
theorem sum_price (p : I → ℝ) (d : R → I) : ∑ r, p (d r) = ∑ i, p i * (load d i : ℝ) := by
  rw [← Finset.sum_fiberwise univ d (fun r => p (d r))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_congr rfl fun r hr => by rw [(Finset.mem_filter.1 hr).2], Finset.sum_const, nsmul_eq_mul, load,
    mul_comm]

/-- **Refugees' choice in a market for hosting is efficient** (clean; Article I49(4)). With prices `p i` per refugee
paid to the hosting polity, if each refugee's destination is best for it net of the price, and each polity hosts the
number it would choose to host at its price, the assignment maximizes the total surplus over every assignment. -/
theorem choice_market_efficient (v : R → I → ℝ) (K : I → ℕ → ℝ) (p : I → ℝ) (d : R → I)
    (hchoose : ∀ r i, v r i - p i ≤ v r (d r) - p (d r))
    (hsupply : ∀ i (n : ℕ), p i * n - K i n ≤ p i * load d i - K i (load d i)) (d' : R → I) :
    surplus v K d' ≤ surplus v K d := by
  have e : ∀ e : R → I, surplus v K e =
      ∑ r, (v r (e r) - p (e r)) + ∑ i, (p i * load e i - K i (load e i)) := by
    intro e
    rw [surplus, Finset.sum_sub_distrib, Finset.sum_sub_distrib, sum_price]
    ring
  rw [e d', e d]
  exact add_le_add (Finset.sum_le_sum fun r _ => hchoose r (d' r))
    (Finset.sum_le_sum fun i _ => hsupply i (load d' i))

/-- **What choice gains at the same loads** (clean; Article I49(4)). Two assignments with the same load at every
destination bear the same hosting costs; the surplus differs exactly by the refugees' values. -/
theorem choice_gain (v : R → I → ℝ) (K : I → ℕ → ℝ) {d d₀ : R → I} (hl : ∀ i, load d i = load d₀ i) :
    surplus v K d - surplus v K d₀ = ∑ r, v r (d r) - ∑ r, v r (d₀ r) := by
  unfold surplus
  have : ∑ i, K i (load d i) = ∑ i, K i (load d₀ i) := Finset.sum_congr rfl fun i _ => by rw [hl i]
  rw [this]
  ring

/-- **An assignment that ignores the refugees' values loses strictly** (clean; Article I49(4)). If at the same loads
the refugees' values sum to strictly more under `d` (some refugee strictly prefers, none is worse off, as when two
refugees swap destinations both prefer), the assignment `d₀` has strictly less surplus. -/
theorem choice_gain_strict (v : R → I → ℝ) (K : I → ℕ → ℝ) {d d₀ : R → I} (hl : ∀ i, load d i = load d₀ i)
    (hle : ∀ r, v r (d₀ r) ≤ v r (d r)) (hlt : ∃ r, v r (d₀ r) < v r (d r)) :
    surplus v K d₀ < surplus v K d := by
  have h := choice_gain v K hl
  obtain ⟨r, hr⟩ := hlt
  have : ∑ r, v r (d₀ r) < ∑ r, v r (d r) := Finset.sum_lt_sum (fun r _ => hle r) ⟨r, mem_univ r, hr⟩
  linarith

/-- **Two refugees, two destinations: a swap both prefer** (clean; Article I49(4)). Refugee 0 values destination 1 at
2 and destination 0 at 1; refugee 1 the reverse. Sending each where it prefers keeps one refugee at each destination,
hence the hosting costs, and raises the surplus by 2 whatever the costs. -/
theorem swap_example (K : Fin 2 → ℕ → ℝ) :
    surplus (fun r i : Fin 2 => if r = i then (1 : ℝ) else 2) K (fun r => r) + 2 =
      surplus (fun r i : Fin 2 => if r = i then (1 : ℝ) else 2) K (fun r => 1 - r) := by
  have hl : ∀ i : Fin 2, load (fun r : Fin 2 => 1 - r) i = load (fun r : Fin 2 => r) i := by
    intro i; fin_cases i <;> decide
  have := choice_gain (fun r i : Fin 2 => if r = i then (1 : ℝ) else 2) K hl
  simp [Fin.sum_univ_two] at this
  linarith

end RefugeeChoice

/-! ## 4. The climate economy in the core's environment over generations (Article I2(6)) -/

section ClimateGenerations

variable {W : World} {C : Contract W}

/-- **Abatement now raises the environment of every later generation** (Article I2(6); E2, no other premise). If two
laws start from the same environment of a place, and under `lA` each generation takes from it no more than under
`l0`, the environment under `lA` is at least that under `l0` in every generation (`regen` is monotone, E2). -/
theorem env_ge_of_use_le {lA l0 : C.Law} {s : C.State} {p : Place} (h0 : C.env l0 s p 0 ≤ C.env lA s p 0)
    (huse : ∀ n, C.use lA s p n ≤ C.use l0 s p n) : ∀ n, C.env l0 s p n ≤ C.env lA s p n := by
  intro n
  induction n with
  | zero => exact h0
  | succ n ih =>
    rw [C.env_step, C.env_step]
    have := C.regen_mono p ih
    linarith [huse n]

/-- **The exact gain in the environment** (Article I2(6)). With affine regrowth (`regen e = ρ e + c`), the same
starting environment, and `lA` taking `A` less in generation 0 and the same afterwards, the environment of generation
`n + 1` is higher by exactly `ρ^n A`. -/
theorem env_gap {lA l0 : C.Law} {s : C.State} {p : Place} {ρ c A : ℝ} (hreg : ∀ e, C.regen p e = ρ * e + c)
    (h0 : C.env lA s p 0 = C.env l0 s p 0) (huse0 : C.use l0 s p 0 - C.use lA s p 0 = A)
    (huse : ∀ n, 0 < n → C.use lA s p n = C.use l0 s p n) :
    ∀ n, C.env lA s p (n + 1) - C.env l0 s p (n + 1) = ρ ^ n * A := by
  intro n
  induction n with
  | zero =>
    rw [C.env_step, C.env_step, hreg, hreg, h0]; simp; linarith
  | succ n ih =>
    rw [C.env_step lA, C.env_step l0, hreg, hreg, huse (n + 1) (Nat.succ_pos n), pow_succ]
    linear_combination ρ * ih

/-- **A later being's gain from abatement now is a fixed amount per unit** (Article I2(6)). Where a being of generation
`n + 1` at the place has a good linear in the environment (`good x e = good x 0 + γ e`) and its share and suffering
do not change, its welfare rises by exactly `γ ρ^n A`: the one-period climate economy's benefit per unit of abatement
(`International.Economy`'s `β`) is, for this being, `γ ρ^n`, which falls with the generation where regrowth is
partial (`ρ < 1`). -/
theorem abatement_benefit {lA l0 : C.Law} {s : C.State} {p : Place} {ρ c A γ : ℝ} {b : W.Being} {n : ℕ}
    (hreg : ∀ e, C.regen p e = ρ * e + c) (h0 : C.env lA s p 0 = C.env l0 s p 0)
    (huse0 : C.use l0 s p 0 - C.use lA s p 0 = A) (huse : ∀ n, 0 < n → C.use lA s p n = C.use l0 s p n)
    (hgood : ∀ x e, C.good b x e = C.good b x 0 + γ * e) (hp : W.place b = p) (hg : W.gen b = n + 1)
    (hshare : C.share lA s b = C.share l0 s b) (hsuf : C.suffering lA s b = C.suffering l0 s b) :
    C.welfare lA s b - C.welfare l0 s b = γ * (ρ ^ n * A) := by
  have e := env_gap hreg h0 huse0 huse n
  rw [C.welfare_eq, C.welfare_eq, hp, hg, hshare, hsuf, hgood _ (C.env lA s p (n + 1)),
    hgood _ (C.env l0 s p (n + 1))]
  linear_combination γ * e

/-- **The generation that abates gains nothing from it in the environment** (Article I2(6)). A being of generation 0
finds the same environment under both laws; with its share and suffering unchanged except for its cost, abatement's
benefit to it is nil. -/
theorem present_generation_no_benefit {lA l0 : C.Law} {s : C.State} {p : Place} {b : W.Being}
    (h0 : C.env lA s p 0 = C.env l0 s p 0) (hp : W.place b = p) (hg : W.gen b = 0)
    (hshare : C.share lA s b = C.share l0 s b) (hsuf : C.suffering lA s b = C.suffering l0 s b) :
    C.welfare lA s b = C.welfare l0 s b := by
  rw [C.welfare_eq, C.welfare_eq, hp, hg, hshare, hsuf, h0]

/-- **So a polity of the present generation alone abates nothing for itself** (clean; Article I2(6)). In the climate
economy, a polity whose members gain nothing per unit of abatement (`β i = 0`, the members of the generation that
abates) chooses no abatement; the level of Article I2(6) that counts later generations is needed. -/
theorem present_polity_abates_nothing {ι : Type*} [Fintype ι] (E : International.Economy ι) {i : ι}
    (h : E.β i = 0) : E.aN i = 0 := by
  unfold International.Economy.aN; rw [h, zero_div]

end ClimateGenerations

end Lex.IntlGaps2
