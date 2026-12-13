/-
Lex.Bounded.Redistributable: the results that assume premise R for one law (`Contract.Redistributable C G l'`),
re-proved under premise R within reach (`Contract.BoundedRedistributable C G l'`, `Lex.BoundedRedistributable`).

Each theorem is the theorem of the same name in `Lex.Property`, `Lex.Cyberspace` or `Lex.HumanRights`, in the namespace
`<Module>.Bounded`, with the hypothesis `Redistributable C G l'` replaced by `BoundedRedistributable C G l'` and every
other hypothesis unchanged, unless its docstring says otherwise. Seven of the eight need no added condition: each goes
through the bounded form of `not_justified_of_redistribution` or `not_justified_of_surplus`. One,
`coase_zero_tc_veil`, asks for an exact scheme (the law `l'` with transfers that give every member exactly its welfare
under `l`), and needs that this welfare be within reach (as it is wherever `l` is eligible, and in particular wherever
`l` is justified, `coase_zero_tc_veil_of_justified`). The bounded premise follows from transfers within reach for any
eligible law (`Contract.BoundedTransfers.boundedRedistributable`).
-/
import Lex.Property
import Lex.Cyberspace
import Lex.HumanRights
import Lex.BoundedRedistributable

open Finset

namespace Lex.Property.Bounded

variable {W : World} {C : Contract W}

open Lex.Contract (BoundedRedistributable total WithTransfers WithinReach)

/-- **(b) Coase in the veil: with transaction costs the veil assigns the right so that its default is efficient
(every chooser, given transfers within reach).** Under the bounded premise R for the law `lr` whose assignment has an
efficient default: if `lr` gives the parties `G` the joint surplus `S` reached from an efficient default and `lw` the
surplus reached from an inefficient default `dw < S`, over a common part `κ`, with bargaining costs `τ > 0` and every
other being no worse off under `lr`, then `lw` is not justified. No added condition. -/
theorem coase_veil [Nonempty C.State] {G : Finset W.Being} {lr lw : C.Law} {κ : C.State → ℝ} {S dw τ : ℝ}
    (hR : BoundedRedistributable C G lr) (hout : ∀ s b, b ∉ G → C.welfare lw s b ≤ C.welfare lr s b)
    (hr : ∀ s, total C G lr s = κ s + reached S S τ) (hw : ∀ s, total C G lw s = κ s + reached S dw τ)
    (hτ : 0 < τ) (hdw : dw < S) : ¬ C.Justified lw :=
  hR.not_justified_of_surplus hout hw hr (assignment_matters hτ hdw)

/-- **(b) The veil gives the right to the party who values it more (every chooser, given transfers within reach).**
With bargaining costs `τ > 0`, under the bounded premise R for the law with the right assignment, and every other being
no worse off under it: if the doer gains more than the neighbour loses, the law giving the right to the neighbour is not
justified; if less, the law giving it to the doer is not. No added condition. -/
theorem right_to_higher_value_veil [Nonempty C.State] {G : Finset W.Being} {lD lN : C.Law} {κ : C.State → ℝ}
    {g h τ : ℝ} (hτ : 0 < τ) (hD : ∀ s, total C G lD s = κ s + toDoer g h τ)
    (hN : ∀ s, total C G lN s = κ s + toNeighbour g h τ) :
    (h < g → BoundedRedistributable C G lD → (∀ s b, b ∉ G → C.welfare lN s b ≤ C.welfare lD s b) →
      ¬ C.Justified lN) ∧
    (g < h → BoundedRedistributable C G lN → (∀ s b, b ∉ G → C.welfare lD s b ≤ C.welfare lN s b) →
      ¬ C.Justified lD) :=
  ⟨fun hgh hR hout => hR.not_justified_of_surplus hout hN hD ((right_to_higher_value hτ).1 hgh),
    fun hgh hR hout => hR.not_justified_of_surplus hout hD hN ((right_to_higher_value hτ).2 hgh)⟩

/-- **(b) With zero transaction costs the assignment is a matter of distribution only, within reach (every chooser).**
If the laws `l` and `l'` (two assignments of a right) give the parties `G` the joint surplus reached from their defaults
with no bargaining cost, over a common part `κ`, and every other being the same, then under the bounded premise R for
`l'` there is an eligible law, `l'` with transfers among the parties, that gives every being exactly what `l` gives,
**provided each party's welfare under `l` is within reach** (`hreach`; it is wherever `l` is eligible). So if `l` is
justified, so is that law. The added condition is needed: the scheme's target is fixed (each party ends with exactly its
welfare under `l`), and no eligible law gives a party a welfare beyond every eligible law's. -/
theorem coase_zero_tc_veil {G : Finset W.Being} {l l' : C.Law} {κ : C.State → ℝ} {S d d' : ℝ}
    (hR : BoundedRedistributable C G l') (hreach : ∀ s, ∀ b ∈ G, WithinReach C s b (C.welfare l s b))
    (hd : d ≤ S) (hd' : d' ≤ S)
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
  have hr : ∀ s, ∀ b ∈ G, WithinReach C s b
      (C.welfare l' s b + (fun s b => C.welfare l s b - C.welfare l' s b) s b) := by
    intro s b hb
    have e : C.welfare l' s b + (fun s b => C.welfare l s b - C.welfare l' s b) s b = C.welfare l s b := by
      show _ + (_ - _) = _; ring
    rw [e]
    exact hreach s b hb
  obtain ⟨l'', hl'', hw⟩ := hR.withTransfers _ hτ hr
  have heq : ∀ s b, C.welfare l'' s b = C.welfare l s b := by
    intro s b
    rw [hw s b]
    by_cases hb : b ∈ G
    · rw [ite_eq_left hb]
      ring
    · rw [ite_eq_right hb, add_zero, hout s b hb]
  exact ⟨l'', hl'', hw, heq, fun h => Contract.justified_congr h hl'' heq⟩

/-- **The reach condition of `coase_zero_tc_veil` holds wherever `l` is eligible.** -/
theorem coase_zero_tc_veil_of_feasible {G : Finset W.Being} {l l' : C.Law} {κ : C.State → ℝ} {S d d' : ℝ}
    (hR : BoundedRedistributable C G l') (hlf : l ∈ C.feasible) (hd : d ≤ S) (hd' : d' ≤ S)
    (hl : ∀ s, total C G l s = κ s + reached S d 0) (hl' : ∀ s, total C G l' s = κ s + reached S d' 0)
    (hout : ∀ s b, b ∉ G → C.welfare l s b = C.welfare l' s b) :
    ∃ l'' ∈ C.feasible, WithTransfers C G l'' l' (fun s b => C.welfare l s b - C.welfare l' s b) ∧
      (∀ s b, C.welfare l'' s b = C.welfare l s b) ∧ (C.Justified l → C.Justified l'') :=
  coase_zero_tc_veil hR (fun _ _ _ => Contract.withinReach_of_between hlf hlf le_rfl le_rfl) hd hd' hl hl' hout

/-- **(b) With zero transaction costs a justified assignment is matched by redistribution (every chooser, given
transfers within reach; no added condition).** The part of `coase_zero_tc_veil` the veil uses: if `l` is justified,
`l'` with transfers among the parties gives every being exactly what `l` gives, and is justified too. -/
theorem coase_zero_tc_veil_of_justified {G : Finset W.Being} {l l' : C.Law} {κ : C.State → ℝ} {S d d' : ℝ}
    (hR : BoundedRedistributable C G l') (hd : d ≤ S) (hd' : d' ≤ S)
    (hl : ∀ s, total C G l s = κ s + reached S d 0) (hl' : ∀ s, total C G l' s = κ s + reached S d' 0)
    (hout : ∀ s b, b ∉ G → C.welfare l s b = C.welfare l' s b) (hj : C.Justified l) :
    ∃ l'' ∈ C.feasible, WithTransfers C G l'' l' (fun s b => C.welfare l s b - C.welfare l' s b) ∧
      (∀ s b, C.welfare l'' s b = C.welfare l s b) ∧ C.Justified l'' := by
  obtain ⟨l'', hl'', hw, heq, hJ⟩ := coase_zero_tc_veil_of_feasible hR hj.1 hd hd' hl hl' hout
  exact ⟨l'', hl'', hw, heq, hJ hj⟩

section Data

variable {ι : Type*}

/-- **(e) Ex post, the veil rejects exclusion from an existing non-rival good (every chooser, given transfers within
reach).** Under the bounded premise R for the open-access law `lo`: if the users `G` get the total value of the good
over a common part `κ` under `lo`, and only the excluded surplus under the exclusive law `lx`, and some user values the
good below the price, then `lx` is not justified. No added condition. -/
theorem exclusion_not_justified [Nonempty C.State] {G : Finset W.Being} {lx lo : C.Law} {U : Finset ι}
    {θ : ι → ℝ} {p : ℝ} {κ : C.State → ℝ} (hR : BoundedRedistributable C G lo)
    (hout : ∀ s b, b ∉ G → C.welfare lx s b ≤ C.welfare lo s b)
    (hx : ∀ s, total C G lx s = κ s + excluded θ U p) (ho : ∀ s, total C G lo s = κ s + ∑ i ∈ U, θ i)
    (hθ : ∀ i ∈ U, 0 ≤ θ i) (hloss : ∃ i ∈ U, 0 < θ i ∧ θ i < p) : ¬ C.Justified lx :=
  hR.not_justified_of_surplus hout hx ho (exclusion_loss_strict hθ hloss)

/-- **(e) The veil rejects free use of personal data where control is worth more (every chooser, given transfers
within reach).** Under the bounded premise R for the control law `lc`: if the parties `G` get the summed surplus of the
uses under each law over a common part `κ`, and control gains more on harmful uses than it loses on beneficial ones,
the free-use law `lf` is not justified. No added condition. -/
theorem free_use_not_justified [Nonempty C.State] {G : Finset W.Being} {lf lc : C.Law} {U : Finset ι}
    {v h : ι → ℝ} {τc τs : ℝ} {κ : C.State → ℝ} (hc : 0 ≤ τc) (hs : 0 ≤ τs) (hR : BoundedRedistributable C G lc)
    (hout : ∀ s b, b ∉ G → C.welfare lf s b ≤ C.welfare lc s b)
    (hf : ∀ s, total C G lf s = κ s + ∑ i ∈ U, freeSurplus (v i) (h i) τs)
    (hcl : ∀ s, total C G lc s = κ s + ∑ i ∈ U, consentSurplus (v i) (h i) τc)
    (hgain : ∑ i ∈ U.filter (fun i => ¬ v i ≤ h i), min (v i - h i) τc <
      ∑ i ∈ U.filter (fun i => v i ≤ h i), min (h i - v i) τs) : ¬ C.Justified lf := by
  refine hR.not_justified_of_surplus hout hf hcl ?_
  have := control_minus_free U v h hc hs
  linarith

end Data

end Lex.Property.Bounded

namespace Lex.Cyberspace.Bounded

variable {W : World} {C : Contract W}

/-- **(a) No exclusion from an existing non-rival digital object (every chooser, given transfers within reach).**
Under the bounded premise R for the open law, excluding from an existing object users who value it below the price is
not justified. No added condition. -/
theorem nonrival_exclusion_rejected {ι : Type*} [Nonempty C.State] {G : Finset W.Being} {lx lo : C.Law}
    {U : Finset ι} {θ : ι → ℝ} {p : ℝ} {κ : C.State → ℝ} (hR : Contract.BoundedRedistributable C G lo)
    (hout : ∀ s b, b ∉ G → C.welfare lx s b ≤ C.welfare lo s b)
    (hx : ∀ s, Contract.total C G lx s = κ s + Property.excluded θ U p)
    (ho : ∀ s, Contract.total C G lo s = κ s + ∑ i ∈ U, θ i) (hθ : ∀ i ∈ U, 0 ≤ θ i)
    (hloss : ∃ i ∈ U, 0 < θ i ∧ θ i < p) : ¬ C.Justified lx :=
  Property.Bounded.exclusion_not_justified hR hout hx ho hθ hloss

end Lex.Cyberspace.Bounded

namespace Lex.HumanRights.Bounded

variable {W : World} {C : Contract W}

open Classical in
/-- **With burden sharing, every chooser rejects the return (given transfers within reach).** Let the bounded premise
R hold for the admitting law among a group `G` that contains the mover. If in every state admission gains the mover at
least `H s` and costs the rest of `G` at most `H s` in all, strictly less in some state, and leaves everyone outside `G`
no worse off, the returning law is not justified. No added condition. -/
theorem return_rejected_with_sharing {G : Finset W.Being} {l l' : C.Law} {b : W.Being} {H : C.State → ℝ}
    (hR : Contract.BoundedRedistributable C G l') (hb : b ∈ G)
    (hout : ∀ s c, c ∉ G → C.welfare l s c ≤ C.welfare l' s c)
    (hgain : ∀ s, H s ≤ C.welfare l' s b - C.welfare l s b)
    (hloss : ∀ s, ∑ c ∈ G.erase b, (C.welfare l s c - C.welfare l' s c) ≤ H s)
    (hstrict : ∃ s, ∑ c ∈ G.erase b, (C.welfare l s c - C.welfare l' s c) < H s) : ¬ C.Justified l := by
  have hdiff : ∀ s, Contract.total C G l' s - Contract.total C G l s =
      (C.welfare l' s b - C.welfare l s b) - ∑ c ∈ G.erase b, (C.welfare l s c - C.welfare l' s c) := by
    intro s
    unfold Contract.total
    rw [← Finset.add_sum_erase G _ hb, ← Finset.add_sum_erase G (fun c => C.welfare l s c) hb,
      Finset.sum_sub_distrib]
    ring
  refine hR.not_justified_of_redistribution hout (fun s => ?_) ?_
  · have := hdiff s
    linarith [hgain s, hloss s]
  · obtain ⟨s, hs⟩ := hstrict
    refine ⟨s, ?_⟩
    have := hdiff s
    linarith [hgain s]

/-- **Fixed quotas that cost more are rejected by every chooser (given transfers within reach).** Let the bounded
premise R hold for the law that allocates hosting by a market in quotas among the members `G` of the polities. If the
members' total welfare is a common part less the hosting cost, and the market allocation costs strictly less than the
fixed quotas, while those outside `G` are no worse off, the law of fixed quotas is not justified. No added
condition. -/
theorem quotas_not_justified [Nonempty C.State] {G : Finset W.Being} {l l' : C.Law} {κ0 : C.State → ℝ}
    {cFixed cMarket : ℝ} (hR : Contract.BoundedRedistributable C G l')
    (hout : ∀ s b, b ∉ G → C.welfare l s b ≤ C.welfare l' s b)
    (hl : ∀ s, Contract.total C G l s = κ0 s - cFixed) (hl' : ∀ s, Contract.total C G l' s = κ0 s - cMarket)
    (hlt : cMarket < cFixed) : ¬ C.Justified l :=
  hR.not_justified_of_surplus (κ := κ0) (x := -cFixed) (y := -cMarket) hout (fun s => by rw [hl]; ring)
    (fun s => by rw [hl']; ring) (by linarith)

end Lex.HumanRights.Bounded
