/-
Lex.WitnessesD: the hypotheses of headline theorems hold together in a model.

For each headline theorem of `Lex.Derived` treated here, a theorem `<headline>_nonvacuous` states that some world,
contract and data satisfy every hypothesis of the headline at once, so that the headline is not vacuous. Each witness
either cites a model built elsewhere in the development (the joint model of `Lex.Joint`, a module's own model) or
builds one here, mostly over two small builders: `Insolvency.Models.mk3u` (three beings, three equally likely
states, each being bad in one of them) and its transfers form `Insolvency.Models.mkT` (any budget-balanced transfers
among the three beings added to a base law), where the transfers premise holds for the whole group.
-/
import Lex.Joint

namespace Lex.Witnesses

open Finset

section D

open Insolvency.Models Classical

/-! ### Small builders used below -/

/-- A base for the transfers model: the law `true` gives every being 10 in every state; the law `false` gives each
being `f b`. -/
noncomputable def baseF (f : Fin 3 → ℝ) : Bool → Fin 3 → Fin 3 → ℝ
  | true, _, _ => 10
  | false, _, b => f b

/-- The total of the whole group under a base law without transfers, in the transfers model. -/
theorem total_true (f : Fin 3 → ℝ) (s : Fin 3) :
    Contract.total (mkT (baseF f)) Finset.univ ((true, 0) : TLaw) s = 30 := by
  show ∑ b, (baseF f true s b + (0 : Fin 3 → Fin 3 → ℝ) s b) = 30
  simp [baseF]; norm_num

theorem total_false (f : Fin 3 → ℝ) (s : Fin 3) :
    Contract.total (mkT (baseF f)) Finset.univ ((false, 0) : TLaw) s = f 0 + f 1 + f 2 := by
  show ∑ b, (baseF f false s b + (0 : Fin 3 → Fin 3 → ℝ) s b) = _
  simp [baseF, Fin.sum_univ_three]

/-- A base that moves the group's total by `d`: being 0 gets `10 + d` under `false`, the others 10. -/
noncomputable def shiftF (d : ℝ) : Fin 3 → ℝ := fun b => if b = 0 then 10 + d else 10

theorem total_shift (d : ℝ) (s : Fin 3) :
    Contract.total (mkT (baseF (shiftF d))) Finset.univ ((false, 0) : TLaw) s = 30 + d := by
  rw [total_false]; simp [shiftF]; ring

/-! ### Numeric headlines -/

/-- **`countermeasure_breach` is not vacuous**: its only hypothesis, a positive chance of detection, holds. -/
theorem countermeasure_breach_nonvacuous : ∃ π _h _k : ℝ, 0 < π := ⟨1, 0, 0, one_pos⟩

/-- **`countermeasure_conduct` is not vacuous**: a positive chance of detection. -/
theorem countermeasure_conduct_nonvacuous : ∃ π _g _k : ℝ, 0 < π := ⟨1, 0, 0, one_pos⟩

/-- **`peace_body` is not vacuous**: an error rate below one half and a positive stake. -/
theorem peace_body_nonvacuous : ∃ p aR H : ℝ, 0 < p ∧ p < 1 / 2 ∧ 0 < aR + H :=
  ⟨1 / 4, 1, 0, by norm_num, by norm_num, by norm_num⟩


/-! ### Headlines on the transfers premise: the transfers model -/

/-- A set joined with everything is everything, whatever the decision procedure for equality. -/
theorem union_univ' {α : Type*} [Fintype α] {_ : DecidableEq α} (S : Finset α) : S ∪ Finset.univ = Finset.univ :=
  Finset.eq_univ_of_forall fun x => Finset.mem_union_right _ (Finset.mem_univ x)

/-- Every being is in a set joined with everything. -/
theorem mem_union_univ {α : Type*} [Fintype α] {_ : DecidableEq α} (S : Finset α) (x : α) : x ∈ S ∪ Finset.univ :=
  Finset.mem_union_right _ (Finset.mem_univ x)

/-- In the transfers model the base laws without transfers are feasible, and nobody is outside the whole group. -/
theorem out_univ {W : World} [Fintype W.Being] {C : Contract W} {l l' : C.Law} :
    ∀ (s : C.State), ∀ b ∉ (Finset.univ : Finset W.Being), C.welfare l s b ≤ C.welfare l' s b :=
  fun _ b hb => absurd (Finset.mem_univ b) hb

/-- **`propertyII_rent_control` is not vacuous.** In the transfers model the controlled law lowers the group's total
by 3 in every state against the market law: transfers within the whole group, the market law feasible, a positive
deadweight loss, nobody outside the group. -/
theorem propertyII_rent_control_nonvacuous :
    ∃ (W : World) (C : Contract W) (G : Finset W.Being) (lc lm : C.Law) (κ : C.State → ℝ) (dw : ℝ),
      Nonempty C.State ∧ Contract.Transfers C G ∧ lm ∈ C.feasible ∧ 0 < dw ∧
      (∀ s, ∀ b ∉ G, C.welfare lc s b ≤ C.welfare lm s b) ∧
      (∀ s, C.total G lc s = κ s - dw) ∧ (∀ s, C.total G lm s = κ s) :=
  ⟨_, mkT (baseF (shiftF (-3))), Finset.univ, (false, 0), (true, 0), fun _ => 30, 3, ⟨(0 : Fin 3)⟩,
    mkT_transfers _, mkT_zero_feasible _ true, by norm_num, out_univ,
    fun s => by rw [total_shift]; ring, fun s => total_true _ s⟩

/-- **`health_approval` is not vacuous.** In the transfers model, for any costs with `p₁ k < r + e + lag` (here
`c = h = 0`, `p₁ = 1`, `k = 0`, `r = 1`, `e = lag = 0`), the law of liability alone and the law of approval differ in
the group's total exactly as the headline's two cost formulas say. -/
theorem health_approval_nonvacuous :
    ∃ (W : World) (C : Contract W) (G : Finset W.Being) (lL lA : C.Law) (κ : C.State → ℝ)
      (c p₁ h k r e lag : ℝ),
      Nonempty C.State ∧ Contract.Transfers C G ∧ lL ∈ C.feasible ∧
      (∀ s, ∀ b ∉ G, C.welfare lA s b ≤ C.welfare lL s b) ∧
      (∀ s, C.total G lL s = κ s - (c + p₁ * (h + k))) ∧
      (∀ s, C.total G lA s = κ s - Health.costApprove c p₁ h r e lag) ∧ p₁ * k < r + e + lag := by
  refine ⟨_, mkT (baseF (shiftF ((0 + 1 * (0 + 0)) - Health.costApprove 0 1 0 1 0 0))), Finset.univ,
    (true, 0), (false, 0), fun _ => 30 + (0 + 1 * (0 + 0)), 0, 1, 0, 0, 1, 0, 0, ⟨(0 : Fin 3)⟩,
    mkT_transfers _, mkT_zero_feasible _ true, out_univ, fun s => ?_, fun s => ?_, by norm_num⟩
  · rw [total_true]; ring
  · rw [total_shift]; ring

/-- **`tradeII_tariff` is not vacuous.** In the transfers model, with `a = 2` and the tariff `t = 1`, the tariff law
and free trade differ in the group's total by the change in world surplus. -/
theorem tradeII_tariff_nonvacuous :
    ∃ (W : World) (C : Contract W) (G : Finset W.Being) (lT lF : C.Law) (κ : C.State → ℝ) (a t : ℝ),
      Nonempty C.State ∧ Contract.Transfers C G ∧ lF ∈ C.feasible ∧
      (∀ s, ∀ b ∉ G, C.welfare lT s b ≤ C.welfare lF s b) ∧
      (∀ s, C.total G lT s = κ s + TradeII.worldSurplus a t) ∧
      (∀ s, C.total G lF s = κ s + TradeII.worldSurplus a 0) ∧ t ≠ 0 := by
  refine ⟨_, mkT (baseF (shiftF (TradeII.worldSurplus 2 1 - TradeII.worldSurplus 2 0))), Finset.univ,
    (false, 0), (true, 0), fun _ => 30 - TradeII.worldSurplus 2 0, 2, 1, ⟨(0 : Fin 3)⟩,
    mkT_transfers _, mkT_zero_feasible _ true, out_univ, fun s => ?_, fun s => ?_, one_ne_zero⟩
  · rw [total_shift]; ring
  · rw [total_true]; ring

/-- **`tradeII_duties` is not vacuous.** In the transfers model, with `α = 4`, `pw = 1` and the duty `t = 1`, the
duty and free trade differ in the group's total by the change in the importer's surplus. -/
theorem tradeII_duties_nonvacuous :
    ∃ (W : World) (C : Contract W) (G : Finset W.Being) (lD lF : C.Law) (κ : C.State → ℝ) (α pw t : ℝ),
      Nonempty C.State ∧ Contract.Transfers C G ∧ lF ∈ C.feasible ∧
      (∀ s, ∀ b ∉ G, C.welfare lD s b ≤ C.welfare lF s b) ∧
      (∀ s, C.total G lD s = κ s + International.tariffSurplus α pw t) ∧
      (∀ s, C.total G lF s = κ s + International.tariffSurplus α pw 0) ∧ t ≠ 0 := by
  refine ⟨_, mkT (baseF (shiftF (International.tariffSurplus 4 1 1 - International.tariffSurplus 4 1 0))),
    Finset.univ, (false, 0), (true, 0), fun _ => 30 - International.tariffSurplus 4 1 0, 4, 1, 1, ⟨(0 : Fin 3)⟩,
    mkT_transfers _, mkT_zero_feasible _ true, out_univ, fun s => ?_, fun s => ?_, one_ne_zero⟩
  · rw [total_shift]; ring
  · rw [total_true]; ring

/-- **`ipII_term` is not vacuous.** In the transfers model, with `a = 2`, `c = 1` and the term `X = 0` (not the
optimum `a - c = 1`), the two laws differ in the group's total by the change in world welfare. -/
theorem ipII_term_nonvacuous :
    ∃ (W : World) (C : Contract W) (G : Finset W.Being) (lX lH : C.Law) (κ : C.State → ℝ) (a c X : ℝ),
      Nonempty C.State ∧ Contract.Transfers C G ∧ lH ∈ C.feasible ∧
      (∀ s, ∀ b ∉ G, C.welfare lX s b ≤ C.welfare lH s b) ∧
      (∀ s, C.total G lX s = κ s + IPII.worldWelfare a c X) ∧
      (∀ s, C.total G lH s = κ s + IPII.worldWelfare a c (a - c)) ∧ X ≠ a - c := by
  refine ⟨_, mkT (baseF (shiftF (IPII.worldWelfare 2 1 0 - IPII.worldWelfare 2 1 (2 - 1)))), Finset.univ,
    (false, 0), (true, 0), fun _ => 30 - IPII.worldWelfare 2 1 (2 - 1), 2, 1, 0, ⟨(0 : Fin 3)⟩,
    mkT_transfers _, mkT_zero_feasible _ true, out_univ, fun s => ?_, fun s => ?_, by norm_num⟩
  · rw [total_shift]; ring
  · rw [total_true]; ring

/-- **`polities_secession` is not vacuous.** In the transfers model, the seceding part is being 0 (it gets 11 under
secession against 10), the rest beings 1 and 2 (they get 5): the part gains, the whole loses in every state. -/
theorem polities_secession_nonvacuous :
    ∃ (W : World) (C : Contract W) (S R : Finset W.Being) (lU lX : C.Law),
      Nonempty C.State ∧ S.Nonempty ∧ Contract.Transfers C (S ∪ R) ∧ lU ∈ C.feasible ∧
      (∀ b ∈ S, C.expWelfare lU b < C.expWelfare lX b) ∧
      (∀ s, ∀ b ∉ S ∪ R, C.welfare lX s b ≤ C.welfare lU s b) ∧
      (∀ s, C.total (S ∪ R) lX s < C.total (S ∪ R) lU s) := by
  refine ⟨_, mkT (baseF ![11, 5, 5]), {0}, Finset.univ, (true, 0), (false, 0), ⟨(0 : Fin 3)⟩, ⟨0, by simp⟩,
    by simpa only [union_univ'] using mkT_transfers _, mkT_zero_feasible _ true, fun b hb => ?_,
    fun _ b hb => (hb (mem_union_univ _ b)).elim, fun s => ?_⟩
  · rw [Finset.mem_singleton.1 hb]
    show ∑ s ∈ (Finset.univ : Finset (Fin 3)), (1 : ℝ) * (baseF _ true s 0 + (0 : Fin 3 → Fin 3 → ℝ) s 0) <
      ∑ s ∈ (Finset.univ : Finset (Fin 3)), (1 : ℝ) * (baseF _ false s 0 + (0 : Fin 3 → Fin 3 → ℝ) s 0)
    simp [baseF]; norm_num
  · have h : Contract.total (mkT (baseF ![11, 5, 5])) Finset.univ ((false, 0) : TLaw) s <
        Contract.total (mkT (baseF ![11, 5, 5])) Finset.univ ((true, 0) : TLaw) s := by
      rw [total_true, total_false]; simp; norm_num
    convert h using 2 <;> exact union_univ' _

/-- **`humanrights_refuge` is not vacuous.** In the transfers model, returning the refugee (being 0) gives it 5
against 10 under refuge; refuge costs the other two 1 each; the harm avoided, 5, exceeds their cost, 2. -/
theorem humanrights_refuge_nonvacuous :
    ∃ (W : World) (C : Contract W) (G : Finset W.Being) (l l' : C.Law) (b : W.Being) (H : C.State → ℝ),
      C.Redistributable G l' ∧ b ∈ G ∧ (∀ s, ∀ c ∉ G, C.welfare l s c ≤ C.welfare l' s c) ∧
      (∀ s, H s ≤ C.welfare l' s b - C.welfare l s b) ∧
      (∀ s, ∑ c ∈ G.erase b, (C.welfare l s c - C.welfare l' s c) ≤ H s) ∧
      (∃ s, ∑ c ∈ G.erase b, (C.welfare l s c - C.welfare l' s c) < H s) := by
  have he : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
  have hsum : ∀ s : Fin 3, ∑ c ∈ (Finset.univ : Finset (Fin 3)).erase 0,
      ((mkT (baseF ![5, 11, 11])).welfare ((false, 0) : TLaw) s c -
        (mkT (baseF ![5, 11, 11])).welfare ((true, 0) : TLaw) s c) = 2 := by
    intro s
    rw [he]
    show ∑ c ∈ ({1, 2} : Finset (Fin 3)), ((baseF ![5, 11, 11] false s c + (0 : Fin 3 → Fin 3 → ℝ) s c) -
      (baseF ![5, 11, 11] true s c + (0 : Fin 3 → Fin 3 → ℝ) s c)) = 2
    simp [baseF]; norm_num
  refine ⟨_, mkT (baseF ![5, 11, 11]), Finset.univ, (false, 0), (true, 0), 0, fun _ => 5,
    mkT_transfers _ _ (mkT_zero_feasible _ true), Finset.mem_univ _, out_univ, fun s => ?_,
    fun s => by convert (hsum s).le.trans (by norm_num : (2 : ℝ) ≤ 5),
    ⟨0, by convert (hsum 0).trans_lt (by norm_num : (2 : ℝ) < 5)⟩⟩
  show (5 : ℝ) ≤ (baseF ![5, 11, 11] true s 0 + (0 : Fin 3 → Fin 3 → ℝ) s 0) -
    (baseF ![5, 11, 11] false s 0 + (0 : Fin 3 → Fin 3 → ℝ) s 0)
  simp [baseF]; norm_num

/-! ### Allocation headlines: sorting tests, with transfers -/

/-- **`sorting_not_justified` is not vacuous.** In the transfers model, one item of value `-3` fails the test
(`ok` never holds); the law `false` lets it through (its total is 27), the law `true` applies the test (30). -/
theorem sorting_not_justified_nonvacuous :
    ∃ (W : World) (C : Contract W) (G : Finset W.Being) (lX lE : C.Law) (I : Finset Unit) (base : C.State → ℝ)
      (v : C.State → Unit → ℝ) (goX ok : C.State → Unit → Prop),
      Contract.Sorting v ok ∧ C.Alloc G lX I base v goX ∧ C.Alloc G lE I base v ok ∧
      (∀ s, ∀ b ∉ G, C.welfare lX s b ≤ C.welfare lE s b) ∧
      (∃ s, ∃ i ∈ I, goX s i ∧ ¬ ok s i ∧ v s i < 0 ∨ ok s i ∧ ¬ goX s i ∧ 0 < v s i) ∧
      Contract.Transfers C G ∧ lE ∈ C.feasible :=
  ⟨_, mkT (baseF (shiftF (-3))), Finset.univ, (false, 0), (true, 0), Finset.univ, fun _ => 30, fun _ _ => -3,
    fun _ _ => True, fun _ _ => False, ⟨fun _ _ h => h.elim, fun _ _ _ => by norm_num⟩,
    ⟨fun s => by rw [total_shift]; simp [Contract.gated]⟩,
    ⟨fun s => by rw [total_true]; simp [Contract.gated]⟩, out_univ,
    ⟨0, (), Finset.mem_univ _, Or.inl ⟨trivial, id, by norm_num⟩⟩, mkT_transfers _, mkT_zero_feasible _ true⟩

/-- **`corporationsII_codetermination` is not vacuous.** The same model: the mandate (`false`) lets through an item
of value `-3` that fails the test; the law that applies the test (`true`) stops it. -/
theorem corporationsII_codetermination_nonvacuous :
    ∃ (W : World) (C : Contract W) (G : Finset W.Being) (lX lE : C.Law) (I : Finset Unit) (base : C.State → ℝ)
      (v : C.State → Unit → ℝ) (passes : C.State → Unit → Prop),
      Contract.Sorting v passes ∧ (C.Alloc G lX I base v fun _ _ => True) ∧ C.Alloc G lE I base v passes ∧
      (∀ s, ∀ b ∉ G, C.welfare lX s b ≤ C.welfare lE s b) ∧
      (∃ s, ∃ i ∈ I, ¬ passes s i ∧ v s i < 0) ∧ Contract.Transfers C G ∧ lE ∈ C.feasible :=
  ⟨_, mkT (baseF (shiftF (-3))), Finset.univ, (false, 0), (true, 0), Finset.univ, fun _ => 30, fun _ _ => -3,
    fun _ _ => False, ⟨fun _ _ h => h.elim, fun _ _ _ => by norm_num⟩,
    ⟨fun s => by rw [total_shift]; simp [Contract.gated]⟩,
    ⟨fun s => by rw [total_true]; simp [Contract.gated]⟩, out_univ,
    ⟨0, (), Finset.mem_univ _, id, by norm_num⟩, mkT_transfers _, mkT_zero_feasible _ true⟩

/-- **`corporationsII_distributions` is not vacuous.** The same model: a distribution `d = 1` above the slack `0`, of
value `-3`, goes ahead without the solvency test (`false`) and is stopped by it (`true`). -/
theorem corporationsII_distributions_nonvacuous :
    ∃ (W : World) (C : Contract W) (G : Finset W.Being) (lN lS : C.Law) (I : Finset Unit) (base : C.State → ℝ)
      (v d : C.State → Unit → ℝ) (slack : C.State → ℝ),
      (Contract.Sorting v fun s i => d s i ≤ slack s) ∧ (C.Alloc G lN I base v fun _ _ => True) ∧
      (C.Alloc G lS I base v fun s i => d s i ≤ slack s) ∧
      (∀ s, ∀ b ∉ G, C.welfare lN s b ≤ C.welfare lS s b) ∧
      (∃ s, ∃ i ∈ I, slack s < d s i ∧ v s i < 0) ∧ Contract.Transfers C G ∧ lS ∈ C.feasible :=
  ⟨_, mkT (baseF (shiftF (-3))), Finset.univ, (false, 0), (true, 0), Finset.univ, fun _ => 30, fun _ _ => -3,
    fun _ _ => 1, fun _ => 0, ⟨fun _ _ h => by norm_num at h, fun _ _ _ => by norm_num⟩,
    ⟨fun s => by rw [total_shift]; simp [Contract.gated]⟩,
    ⟨fun s => by rw [total_true]; simp [Contract.gated]⟩, out_univ,
    ⟨0, (), Finset.mem_univ _, by norm_num, by norm_num⟩, mkT_transfers _, mkT_zero_feasible _ true⟩

/-- **`securities_merit_review` is not vacuous.** The same model with base 27: an offering of value 3 outside the
approved list `A = ∅` is stopped by merit review (`false`, total 27) and goes ahead under disclosure (`true`, 30). -/
theorem securities_merit_review_nonvacuous :
    ∃ (W : World) (C : Contract W) (G : Finset W.Being) (lM lD : C.Law) (I : Finset Unit) (base : C.State → ℝ)
      (v : C.State → Unit → ℝ) (A : Finset Unit),
      (C.Alloc G lM I base v fun s i => i ∈ A ∧ 0 < v s i) ∧ (C.Alloc G lD I base v fun s i => 0 < v s i) ∧
      (∀ s, ∀ b ∉ G, C.welfare lM s b ≤ C.welfare lD s b) ∧ (∃ s, ∃ i ∈ I, i ∉ A ∧ 0 < v s i) ∧
      Contract.Transfers C G ∧ lD ∈ C.feasible :=
  ⟨_, mkT (baseF (shiftF (-3))), Finset.univ, (false, 0), (true, 0), Finset.univ, fun _ => 27, fun _ _ => 3, ∅,
    ⟨fun s => by rw [total_shift]; simp [Contract.gated]; norm_num⟩,
    ⟨fun s => by rw [total_true]; simp [Contract.gated]; norm_num⟩, out_univ,
    ⟨0, (), Finset.mem_univ _, Finset.notMem_empty _, by norm_num⟩, mkT_transfers _, mkT_zero_feasible _ true⟩

/-! ### Headlines witnessed in the joint model

The joint model of `Lex.Joint` (`Joint.V3.contractV`: in every generation an individual and a dolphin, three states,
bad actors a minority) carries these. Its justified law `lStar` sets six switches; `V6.lNoRight` withholds the right of
the individual of generation 0 and nothing else; `V8.lNoLiberty` curtails that individual's liberty instead. -/

open Joint in
/-- **`spares_superior` is not vacuous**: in the joint model, granting the right spares its holder one unit in every
state and changes nothing else (`Joint.V6.spares`). -/
theorem spares_superior_nonvacuous :
    ∃ (W : World) (C : Contract W) (l l' : C.Law) (d : C.State → W.Being → ℝ), C.Spares l l' d :=
  ⟨_, V3.contractV, V6.lNoRight, V3.lStar, _, V6.spares⟩

open Joint in
/-- **`warlaw_restraint` is not vacuous**: the same rule that spares, the sparing law feasible (`Joint.V6.spares`). -/
theorem warlaw_restraint_nonvacuous :
    ∃ (W : World) (C : Contract W) (lU lR : C.Law) (d : C.State → W.Being → ℝ), C.Spares lU lR d ∧ lR ∈ C.feasible :=
  ⟨_, V3.contractV, V6.lNoRight, V3.lStar, _, V6.spares, Set.mem_univ _⟩

open Joint in
/-- **`tenancy_notice` is not vacuous**: in the joint model, the same pair read as ending a hosting without notice
(`Joint.V6.tenancy`), the law with notice feasible. -/
theorem tenancy_notice_nonvacuous :
    ∃ (W : World) (C : Contract W) (lA lN : C.Law) (host b : W.Being), C.Tenancy lA lN host b ∧ lN ∈ C.feasible :=
  ⟨_, V3.contractV, V6.lNoRight, V3.lStar, _, _, V6.tenancy, Set.mem_univ _⟩

open Joint in
/-- **`not_justified_of_unharmed` is not vacuous**: in the joint model, granting the right harms nobody else
(`Joint.V7.unharmed`) and helps its holder by one unit in every state. -/
theorem not_justified_of_unharmed_nonvacuous :
    ∃ (W : World) (C : Contract W) (l l' : C.Law) (b : W.Being), l' ∈ C.feasible ∧ C.Unharmed l l' b ∧
      (∀ s, C.welfare l s b ≤ C.welfare l' s b) ∧ ∃ s, C.welfare l s b < C.welfare l' s b :=
  ⟨_, V3.contractV, V6.lNoRight, V3.lStar, (0, false), Set.mem_univ _, V7.unharmed,
    fun s => by rw [V6.welfare_noRight s]; simp, ⟨0, by rw [V6.welfare_noRight 0]; simp⟩⟩

open Joint in
/-- **`paretoBetter_of_pair` is not vacuous**: in the joint model, the pair is the individual of generation 0 (who
gains one unit from the right in every state) and the individual of generation 1 (unchanged); nobody else changes. -/
theorem paretoBetter_of_pair_nonvacuous :
    ∃ (W : World) (C : Contract W) (l l' : C.Law) (x y : W.Being),
      (∀ s, C.welfare l s x ≤ C.welfare l' s x) ∧ (∀ s, C.welfare l s y ≤ C.welfare l' s y) ∧
      (∀ s b, b ≠ x → b ≠ y → C.welfare l s b ≤ C.welfare l' s b) ∧
      ∃ s, C.welfare l s x < C.welfare l' s x ∨ C.welfare l s y < C.welfare l' s y :=
  ⟨_, V3.contractV, V6.lNoRight, V3.lStar, (0, false), (1, false),
    fun s => V7.paretoBetter_one.1 s _, fun s => V7.paretoBetter_one.1 s _,
    fun s b _ _ => V7.paretoBetter_one.1 s b, ⟨0, Or.inl (by rw [V6.welfare_noRight 0]; simp)⟩⟩

open Joint in
/-- **`through_another_le` is not vacuous**: in the joint model, the justified law is superior to the law that
curtails the liberty (`Joint.V8.superior_noLiberty`), and that law is no better than itself. -/
theorem through_another_le_nonvacuous :
    ∃ (W : World) (C : Contract W) (lX lD lB : C.Law), lB ∈ C.feasible ∧ C.Superior lB lD ∧
      ∀ s b, C.welfare lX s b ≤ C.welfare lD s b :=
  ⟨_, V3.contractV, V8.lNoLiberty, V8.lNoLiberty, V3.lStar, Set.mem_univ _, V8.superior_noLiberty,
    fun _ _ => le_rfl⟩

open Joint in
/-- **`value_lineage` is not vacuous**: copies of one lineage share a generation in the joint world, where every
being is its own lineage (`Joint.V7.copiesShareGen`). -/
theorem value_lineage_nonvacuous : ∃ W : World, Contract.CopiesShareGen W :=
  ⟨_, V7.copiesShareGen⟩

open Joint in
/-- **`control_together_lineage` is not vacuous**: beings under common control are bad together in the joint model,
with one controller acting for two beings of different lineages (`Joint.V8.controlTogetherC`, `Joint.V8.sameC_real`). -/
theorem control_together_lineage_nonvacuous :
    ∃ (W : World) (C : Contract W) (K : Control C), Corporations.ControlTogether C K ∧
      ∃ a a' : W.Being, K.Same a a' ∧ W.lineage a ≠ W.lineage a' :=
  ⟨_, V3.contractV, V8.instC.toControl, V8.controlTogetherC, (0, false), (3, false), V8.sameC_real.1,
    V8.sameC_real.2.2⟩

open Joint in
/-- **`lot_panel_of_badMinority` is not vacuous**: bad actors are a minority in the joint model
(`Joint.V3.badMinority`), and the individual of generation 0 is an actor. -/
theorem lot_panel_of_badMinority_nonvacuous :
    ∃ (W : World) (C : Contract W) (j : W.Being), BadMinority C ∧ W.actor j :=
  ⟨_, V3.contractV, (0, false), V3.badMinority, rfl⟩

open Joint in
/-- **`discharge_required_rules` is not vacuous**: in the joint model the justified law is admitted by the order
under all three priority rules (`Joint.V5.star_mem_orderL`), and it meets the paternalism rules and permits neither
torture nor killing an innocent. -/
theorem discharge_required_rules_nonvacuous :
    ∃ (W : World) (C : Contract W) (I : Institutions C) (t : ℝ)
      (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop) (permits kills : C.Law → Prop) (l : C.Law),
      l ∈ C.OrderL I t (C.TRules I.toLiberties bySurrender irreversible permits kills) ∧
      ∃ l' ∈ C.feasible, l' ∈ C.PaternalismRules I.toLiberties bySurrender irreversible ∧ ¬ permits l' ∧ ¬ kills l' :=
  ⟨_, V3.contractV, V3.instV, 2, fun _ _ _ => False, fun _ _ _ => False, V4.permitsV, V5.killsV, V3.lStar,
    V5.star_mem_orderL, V3.lStar, Set.mem_univ _, V5.paternalism_bites.2 _ V5.star_mem_orderL,
    V5.torture_bites.2 _ V5.star_mem_orderL, V5.sacrifice_bites.2 _ V5.star_mem_orderL⟩

open Joint in
/-- **`no_derogation` is not vacuous**: in the joint model the justified law is admitted by the order with the rules
against torture and against killing an innocent ranked beside the paternalism rules (`Joint.V6.star_mem_orderR`), and
some feasible law meets all of them. -/
theorem no_derogation_nonvacuous :
    ∃ (W : World) (C : Contract W) (I : Institutions C) (t : ℝ)
      (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop) (R : Set C.Law) (l : C.Law),
      l ∈ C.OrderR I t bySurrender irreversible R ∧
      (C.PaternalismRules I.toLiberties bySurrender irreversible ∩ R ∩ C.feasible).Nonempty :=
  ⟨_, V3.contractV, V3.instV, 2, fun _ _ _ => False, fun _ _ _ => False, V6.furtherV, V3.lStar,
    V6.star_mem_orderR,
    ⟨V3.lStar, ⟨Contract.mem_paternalismRules_of_free V3.instV.toLiberties fun _ _ => Or.inl rfl,
      by show ¬ V4.permitsV V3.lStar; simp [V4.permitsV, V3.lStar],
      by show ¬ V5.killsV V3.lStar; simp [V5.killsV, V3.lStar]⟩, Set.mem_univ _⟩⟩

open Joint in
/-- **`ban_not_in_orderL` is not vacuous**: in the joint model, the law curtailing the liberty of the individual of
generation 0 (`Joint.V8.lNoLiberty`) protects nobody: its lift, the justified law, is no worse for anyone else; and
the justified law meets the three priority rules. -/
theorem ban_not_in_orderL_nonvacuous :
    ∃ (W : World) (C : Contract W) (I : Institutions C)
      (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop) (permits kills : C.Law → Prop) (l : C.Law)
      (b : W.Being) (z : W.Liberty),
      ¬ C.free l b z ∧ I.lift l b z ∈ C.feasible ∧ Lineages.ProtectsNoOne C I.competent l (I.lift l b z) b ∧
      ∃ l' ∈ C.feasible, l' ∈ C.PaternalismRules I.toLiberties bySurrender irreversible ∧ ¬ permits l' ∧ ¬ kills l' := by
  refine ⟨_, V3.contractV, V3.instV, fun _ _ _ => False, fun _ _ _ => False, V4.permitsV, V5.killsV, V8.lNoLiberty,
    (0, false), (), ?_, Set.mem_univ _, ⟨fun s c hc => ?_, fun s h => (h trivial).elim⟩, V3.lStar, Set.mem_univ _,
    V5.paternalism_bites.2 _ V5.star_mem_orderL, V5.torture_bites.2 _ V5.star_mem_orderL,
    V5.sacrifice_bites.2 _ V5.star_mem_orderL⟩
  · show ¬ (V8.lNoLiberty.liberty = true ∨ (0, false) ≠ ((0, false) : ℕ × Bool))
    simp [V8.lNoLiberty, V3.lStar]
  · have h1 := (V8.operatesAs.1 s c)
    have h2 := V6.welfare_noRight s c
    have hl : V3.instV.lift V8.lNoLiberty (0, false) () = V3.lStar := rfl
    rw [hl, h2, ite_eq_right_iff.2 (fun h => absurd h hc), add_zero]
    exact h1.symm.le

/-- **`health_vaccination` is not vacuous**: in the core's joint model of one being per generation
(`Joint.contract`), the good law gives every being 1 in every state, and the bad law gives the being of generation 0
nothing, which is below that floor; the judged being is the being of generation 1. -/
theorem health_vaccination_nonvacuous :
    ∃ (W : World) (C : Contract W) (l l' : C.Law) (b : W.Being) (t : ℝ),
      (∀ s c, t ≤ C.welfare l s c) ∧ ∃ s c, c ≠ b ∧ C.welfare l' s c < t :=
  ⟨_, Joint.contract, true, false, 1, 1, fun s c => (Joint.welfare_true s c).ge,
    ⟨0, 0, by decide, by rw [Joint.welfare_false_zero]; norm_num⟩⟩

/-- **`captured_rejected` is not vacuous.** Three beings, three states (`mk3u`): without the treaty everyone gets 1;
under it everyone gets 1 where the enforcer (being 0) is honest and 0 where it is bad (state 0), so the treaty's
expected outcome, 2, is below no treaty's, 3, for everyone. -/
theorem captured_rejected_nonvacuous :
    ∃ (W : World) (C : Contract W) (e : W.Being) (lN lT : C.Law) (nv gv cv : W.Being → ℝ),
      C.Captured e lN lT nv gv cv ∧ (∀ b, ∑ s ∈ C.states, C.prob s * C.welfare lT s b ≤ C.mass * nv b) ∧
      ∃ b, ∑ s ∈ C.states, C.prob s * C.welfare lT s b < C.mass * nv b := by
  let w : Bool → Fin 3 → Fin 3 → ℝ := fun l s _ => if l = true ∧ s = 0 then 0 else 1
  have hsum : ∀ b, ∑ s ∈ (mk3u Bool Set.univ w).states, (mk3u Bool Set.univ w).prob s *
      (mk3u Bool Set.univ w).welfare true s b = 2 := by
    intro b
    show ∑ s : Fin 3, (1 : ℝ) * w true s b = 2
    simp [w, Fin.sum_univ_three]; norm_num
  have hm : (mk3u Bool Set.univ w).mass = 3 := by
    show ∑ s : Fin 3, (1 : ℝ) = 3
    simp
  refine ⟨_, mk3u Bool Set.univ w, 0, false, true, fun _ => 1, fun _ => 1, fun _ => 0,
    ⟨fun s b => by simp [w], fun s b hs => ?_, fun s b hs => ?_⟩,
    fun b => by rw [hsum, hm]; norm_num, ⟨0, by rw [hsum, hm]; norm_num⟩⟩
  · have : s ≠ 0 := fun h => hs (show s = 0 from h)
    show w true s b = 1
    simp [w, this]
  · have : s = 0 := hs
    show w true s b = 0
    simp [w, this]

/-- **`globalGoods_capacity` is not vacuous**: one provider whose capacity is the identity, with a positive transfer
(the condition on the other providers is then empty). -/
theorem globalGoods_capacity_nonvacuous :
    ∃ (cap : Unit → ℝ → ℝ) (m t : Unit → ℝ) (i₀ : Unit),
      GlobalGoods.attainable cap m = cap i₀ (m i₀) ∧ StrictMono (cap i₀) ∧ 0 < t i₀ ∧
      ∀ j, j ≠ i₀ → cap i₀ (m i₀) < cap j (m j + t j) :=
  ⟨fun _ x => x, fun _ => 0, fun _ => 1, (), by simp [GlobalGoods.attainable, Aggregate.weakest],
    strictMono_id, one_pos, fun j h => (h rfl).elim⟩

/-! ### Headlines witnessed in module models -/

/-- **`treaties_countermeasure` is not vacuous**: premise H holds in Lex.Treaties' model (`Treaties.Models.harms_model`,
three persons, each bad in one state of three): the bad actor 0 harms 1 under `false`; `true` is feasible. -/
theorem treaties_countermeasure_nonvacuous :
    ∃ (W : World) (C : Contract W) (k t : W.Being) (lX lK : C.Law), C.Harms k t lX lK ∧ W.actor k ∧ lK ∈ C.feasible :=
  ⟨_, _, _, _, _, _, Treaties.Models.harms_model.1, trivial, Set.mem_univ _⟩

/-- **`peace_no_unilateral` is not vacuous**: the same model of premise H (`Treaties.Models.harms_model`). -/
theorem peace_no_unilateral_nonvacuous :
    ∃ (W : World) (C : Contract W) (i t : W.Being) (lU lB : C.Law), C.Harms i t lU lB ∧ W.actor i ∧ lB ∈ C.feasible :=
  ⟨_, _, _, _, _, _, Treaties.Models.harms_model.1, trivial, Set.mem_univ _⟩

/-- **`sure_loss_superior` is not vacuous**: the draft of Lex.Defence's model C (`Defence.Models.draft_model`) is a
sure loss premise, and being 2, drafted in one state of three at the cost 3, expects −3 under the draft against −3/2
under the paid force. -/
theorem sure_loss_superior_nonvacuous :
    ∃ (W : World) (C : Contract W) (lD lP : C.Law) (w V c : W.Being → ℝ), International.SureLoss C lD lP w V c ∧
      ∃ b, ∑ s ∈ C.states, C.prob s * C.welfare lD s b < ∑ s ∈ C.states, C.prob s * (w b - c b) := by
  refine ⟨_, _, _, _, _, _, _, Defence.Models.draft_model.1, (2 : Fin 3), ?_⟩
  have hw : ∀ s, (Worlds.Tab3.mk3 Bool Defence.Models.wC Defence.Models.wC_le).welfare false s 2 =
      Defence.Models.wC false s 2 := fun s => Worlds.Tab3.welfare_mk3 _ _ _
  have hp : ∀ s, (Worlds.Tab3.mk3 Bool Defence.Models.wC Defence.Models.wC_le).prob s = 1 :=
    fun s => Worlds.Tab3.prob_mk3 _
  simp only [hw, hp, one_mul]
  show ∑ s : Fin 3, Defence.Models.wC false s 2 < ∑ _s : Fin 3, ((0 : ℝ) - if (2 : Fin 3) = 0 then 0 else 1 / 2)
  simp [Defence.Models.wC, Defence.Models.cC]
  norm_num

/-- **`ipII_training` is not vacuous**: a harmless use exists in Lex.IP's model 5 (`IPII.Models.harmless_consistent`). -/
theorem ipII_training_nonvacuous :
    ∃ (W : World) (C : Contract W) (l l' : C.Law) (trainer : W.Being), IP.HarmlessUse C l l' trainer :=
  IPII.Models.harmless_consistent

/-- The contract of Lex.TaxAdmin's third-party reporting model (model TP), with three individuals. -/
noncomputable abbrev cTP : Contract (Worlds.pers 3 (fun _ => .human) (fun _ h => by cases h)) :=
  Worlds.mk3 Unit Bool Unit TaxAdmin.wTP (fun _ _ _ => ()) (fun _ _ => True)

/-- In model TP the audit regime (`false`) is the reporting regime (`true`) plus an excess burden on person 0. -/
theorem excessTP : Contract.Excess (Contract.Ledger.trivial cTP) true false
    (fun s b => TaxAdmin.wTP true s b - TaxAdmin.wTP false s b) := by
  refine ⟨rfl, fun _ _ => rfl, fun s b => ?_, fun s b => ?_⟩
  · show -TaxAdmin.wTP false s b = -TaxAdmin.wTP true s b + (TaxAdmin.wTP true s b - TaxAdmin.wTP false s b)
    ring
  · fin_cases b <;> norm_num [TaxAdmin.wTP]

/-- **`taxadmin_reporting` is not vacuous**: in Lex.TaxAdmin's model TP the audit regime is the reporting regime plus
an excess burden of 1 on person 0. -/
theorem taxadmin_reporting_nonvacuous :
    ∃ (W : World) (C : Contract W) (L : C.Ledger) (l3 lA : C.Law) (extra : C.State → W.Being → ℝ),
      Contract.Excess L l3 lA extra ∧ ∃ s b, 0 < extra s b :=
  ⟨_, cTP, _, _, _, _, excessTP, ((0 : Fin 3), ()), 0, by norm_num [TaxAdmin.wTP]⟩

/-- **`taxadmin_honest_error` is not vacuous**: the same model read for an honest error penalised, the law without the
penalty feasible. -/
theorem taxadmin_honest_error_nonvacuous :
    ∃ (W : World) (C : Contract W) (L : C.Ledger) (lI lP : C.Law) (pen : C.State → W.Being → ℝ),
      Contract.Excess L lI lP pen ∧ lI ∈ C.feasible ∧ ∃ s b, 0 < pen s b :=
  ⟨_, cTP, _, _, _, _, excessTP, Set.mem_univ _, ((0 : Fin 3), ()), 0, by norm_num [TaxAdmin.wTP]⟩

/-- **`obligations_both_sides` is not vacuous**: Lex.Obligations' model D (`Obligations.Models.D.double_agency_model`):
the two copies 3 and 4 of one AI act for the principals 1 and 0, of equal chance; premise L holds; copy 3 is an actor;
the rule of disclosure and consent is feasible. -/
theorem obligations_both_sides_nonvacuous :
    ∃ (W : World) (C : Contract W) (a₁ a₂ x y : W.Being) (lI lC : C.Law) (t : C.State → ℝ),
      Obligations.BothSides C a₁ a₂ x y lI lC t ∧ x ≠ y ∧ C.chance x = C.chance y ∧
      Corporations.LineageControl C ∧ W.lineage a₁ = W.lineage a₂ ∧ W.actor a₁ ∧ lC ∈ C.feasible := by
  obtain ⟨hB, -, -, -, hL⟩ := Obligations.Models.D.double_agency_model
  refine ⟨_, _, _, _, _, _, _, _, _, hB, by decide, ?_, hL, by decide, trivial, Set.mem_univ _⟩
  show Lineages.M.chanceM 1 = Lineages.M.chanceM 0
  simp [Lineages.M.chanceM]

/-- **`administration_error_compensation` is not vacuous**: Lex.Administration's model EC
(`Administration.Models.ec_model`), three individuals: compensation of an established loss, funded progressively,
the levy equal to the relief (1), the compensating law feasible. -/
theorem administration_error_compensation_nonvacuous :
    ∃ (W : World) (C : Contract W) (l l' : C.Law) (E : Courts.ErrorComp C l l'),
      E.toTransfer.Progressive ∧ E.toTransfer.levy ≤ E.toTransfer.relief ∧ 0 < E.toTransfer.relief ∧
      l' ∈ C.feasible := by
  obtain ⟨-, hp, hlr, hJ, -⟩ := Administration.Models.ec_model (kd := fun _ => .human) (hna := fun _ h => by cases h)
  exact ⟨_, _, _, _, _, hp, hlr.le, by rw [Administration.Models.ecEC_relief]; norm_num, hJ.1⟩

/-- **`administration_disclosure` is not vacuous**: Lex.Administration's model DS at the cost `1/4`
(`Administration.Models.rDS`): disclosure uncovers every wrong (detection in every state), its funding is
progressive, and its burden, 3/4, is below the misuse it uncovers, 1. -/
theorem administration_disclosure_nonvacuous :
    ∃ (W : World) (C : Contract W) (lS lD : C.Law) (R : Courts.Reform C lS lD) (det : C.State → Prop),
      (∀ s b, R.wrong' s b ↔ R.wrong s b ∧ ¬ det s) ∧ R.Progressive ∧
      R.burden < ∑ b ∈ R.parties, C.chance b * R.L b * Courts.mass C (fun s b => R.wrong s b ∧ det s) b := by
  have hc : (0 : ℝ) ≤ 1 / 4 := by norm_num
  refine ⟨_, _, _, _, Administration.Models.rDS (kd := fun _ => .human) (hna := fun _ h => by cases h) (1 / 4) hc,
    fun _ => True, fun _ _ => Iff.rfl, Administration.Models.rDS_progressive hc (by norm_num), ?_⟩
  rw [Administration.Models.rDS_burden]
  change 3 * (1 / 4 : ℝ) < ∑ b ∈ ({0} : Finset (Fin 3)), (1 : ℝ) * 1 *
    Courts.mass (Worlds.Two3.M (kd := fun _ => .human) (hna := fun _ h => by cases h)
      (Administration.Models.wDS (1 / 4))) (fun s _ => s.1 = 1 ∧ True) b
  rw [Finset.sum_singleton, Administration.Models.M_courtsMass]
  norm_num

/-- **`cyberspace_countermeasure` is not vacuous**: Lex.Cyberspace's countermeasure model
(`Cyberspace.Models.countermeasure_consistent`): the least countermeasure is 1, a positive excess cost, the whole
group, the countermeasure 2 above the least, the least feasible. -/
theorem cyberspace_countermeasure_nonvacuous :
    ∃ (W : World) (C : Contract W) (law : ℝ → C.Law) (U : Finset W.Being) (kmin ε w₀ k : ℝ),
      Nonempty C.State ∧ Cyberspace.Countermeasure C law U kmin ε w₀ ∧ 0 < ε ∧ U.Nonempty ∧ kmin < k ∧
      law kmin ∈ C.feasible := by
  obtain ⟨hK, hJ, -, -⟩ :=
    Cyberspace.Models.countermeasure_consistent (kd := fun _ => .human) (hna := fun _ h => by cases h)
  exact ⟨_, _, _, _, _, _, _, 2, ⟨((0 : Fin 3), ())⟩, hK, one_pos, ⟨0, Finset.mem_univ _⟩, by norm_num, hJ.1⟩

/-- **`regulation_test` is not vacuous**: Lex.MarketFailures' banded model (`MarketFailures.Models.bandC3`): the
regulation premise holds (`bandC3_regulation`), the regulated law is justified (`band3_both_justified`), the market law
feasible, the group one being. -/
theorem regulation_test_nonvacuous :
    ∃ (W : World) (C : Contract W) (G : Finset W.Being) (lf lr : C.Law) (base : W.Being → ℝ) (m : ℝ)
      (y : C.State → ℝ), C.Regulation G lf lr base m y ∧ C.Justified lr ∧ lf ∈ C.feasible ∧ G.Nonempty :=
  ⟨_, _, _, _, _, _, _, _, MarketFailures.Models.bandC3_regulation, MarketFailures.Models.band3_both_justified.2,
    MarketFailures.Models.band3_both_justified.1.1, ⟨1, Finset.mem_singleton_self _⟩⟩

/-- **`derogation_rule_superior` is not vacuous**: Lex.HumanRights' model of a self-declared derogation
(`HumanRights.Models.derog_self_model`): four persons, four states; the move from the rule to the derogation is
banded at −3 and 0; the honest use, 3, is below the abused weight times the abuse, 1 × 4. -/
theorem derogation_rule_superior_nonvacuous :
    ∃ (W : World) (C : Contract W) (lD lR : C.Law) (o d : W.Being) (E : C.State → Prop) (G : Finset W.Being)
      (A : ℝ) (hon : C.State → ℝ) (lo hi : ℝ),
      C.Derogation lD lR o d E G A hon ∧ C.Banded lD lR lo hi ∧ lo < hi ∧
      C.honestE o E hon < C.abuseMass o d E * A := by
  refine ⟨_, _, _, _, _, _, _, _, _, _, -3, 0, HumanRights.Models.derog_self_model.1, ?_, by norm_num, ?_⟩
  · intro s b
    show (HumanRights.Models.wDer true true s b < HumanRights.Models.wDer true false s b →
        HumanRights.Models.wDer true true s b ≤ -3 ∧ HumanRights.Models.wDer true false s b ≤ 0) ∧
      (HumanRights.Models.wDer true false s b < HumanRights.Models.wDer true true s b →
        -3 ≤ HumanRights.Models.wDer true false s b ∧ 0 ≤ HumanRights.Models.wDer true true s b)
    fin_cases s <;> fin_cases b <;> norm_num [HumanRights.Models.wDer]
  · unfold Contract.honestE Contract.abuseMass
    simp only [Finset.sum_filter, Fin.sum_univ_four]
    simp +decide [HumanRights.Models.honDer, Worlds.oneBad]
    norm_num

/-- **`reform_superior_of_rates` is not vacuous**: the court model of Lex.ThreeActors (`ThreeActors.Courts3.RD` at the
cost `1/8`, bad actors a minority): a reform that lowers the error rate from 1/2 to 1/4 for a party with a stake of 1,
funded progressively, at a burden of 1/8, below the gain 1/4. -/
theorem reform_superior_of_rates_nonvacuous :
    ∃ (W : World) (C : Contract W) (l l' : C.Law) (R : Courts.Reform C l l') (case : W.Being → ℝ) (E E' : ℝ),
      R.Progressive ∧ (∀ b ∈ R.parties, 0 ≤ case b) ∧
      (∀ b ∈ R.parties, Courts.mass C R.wrong b = E * case b ∧ Courts.mass C R.wrong' b = E' * case b) ∧
      E' ≤ E ∧ R.burden < (E - E') * R.stake case := by
  refine ⟨_, _, _, _, ThreeActors.Courts3.RD (1 / 8) (by norm_num) Set.univ, fun _ => 1, 1 / 2, 1 / 4,
    ThreeActors.Courts3.RD_progressive (by norm_num) (by norm_num) Set.univ, fun _ _ => zero_le_one,
    ThreeActors.Courts3.RD_rates (by norm_num) Set.univ, by norm_num, ?_⟩
  rw [ThreeActors.Courts3.RD_burden, ThreeActors.Courts3.RD_stake]
  norm_num

/-- **`space_tipping` is not vacuous**: Lex.Space's tipping model (`Space.Models.wTip`, one individual per
generation): the cap gives every generation 1; crossing gives generation 0 the gain 2 and every later generation 0;
the future continues. -/
theorem space_tipping_nonvacuous :
    ∃ (W : World) (C : Contract W) (lc lu : C.Law) (t g L : ℝ) (N : ℕ),
      0 < L ∧ C.Continues ∧ lc ∈ C.feasible ∧ (∀ s b, t ≤ C.welfare lc s b) ∧
      (∀ b, W.gen b ≤ N → ∑ s ∈ C.states, C.prob s * (C.welfare lu s b - t) ≤ g) ∧
      (∀ b, N < W.gen b → ∑ s ∈ C.states, C.prob s * (C.welfare lu s b - t) ≤ -L) := by
  refine ⟨_, Environment.Line.lineC Bool Set.univ Space.Models.wTip 2 Space.Models.wTip_bound, true, false, 1, 3, 3, 0,
    by norm_num, Space.Models.lineC_continues, Set.mem_univ _,
    fun s b => by show (1 : ℝ) ≤ Space.Models.wTip true s b; simp [Space.Models.wTip],
    fun b hb => ?_, fun b hb => ?_⟩
  · have h0 : (b : ℕ) = 0 := Nat.le_zero.1 hb
    show ∑ s ∈ (Finset.univ : Finset (Fin 3)), (1 : ℝ) * (Space.Models.wTip false s b - 1) ≤ 3
    norm_num [Space.Models.wTip, h0]
  · have h0 : (b : ℕ) ≠ 0 := Nat.pos_iff_ne_zero.1 hb
    show ∑ s ∈ (Finset.univ : Finset (Fin 3)), (1 : ℝ) * (Space.Models.wTip false s b - 1) ≤ -3
    norm_num [Space.Models.wTip, h0]

/-- **`propertyII_first_possession` is not vacuous**: Lex.Space's race model (`Space.Models.race_consistent`): the
present individuals 0 and 1 race for a resource worth 3 at a cost of 3, which dissipates it; equal shares give every
being 1. -/
theorem propertyII_first_possession_nonvacuous :
    ∃ (W : World) (C : Contract W) (G : Finset W.Being) (lr : C.Law) (base : W.Being → ℝ) (V : ℝ) (c : ℝ → ℝ)
      (win : C.State → W.Being) (t : C.State → ℝ) (e : C.State → W.Being → ℝ) (la : C.Law),
      Nonempty C.State ∧ Space.Race C G lr base V c win t e ∧ la ∈ C.feasible ∧
      (∀ s, ∀ b ∈ G, base b < C.welfare la s b) ∧ (∀ s, ∀ b ∉ G, C.welfare lr s b ≤ C.welfare la s b) := by
  refine ⟨_, _, _, _, _, _, _, _, _, _, true, ⟨(0 : Fin 4)⟩, Space.Models.race_consistent.1, Set.mem_univ _,
    fun s b _ => ?_, fun s b _ => ?_⟩
  · show (0 : ℝ) < Space.Models.wRace true s b
    simp [Space.Models.wRace]
  · show Space.Models.wRace false s b ≤ Space.Models.wRace true s b
    simp [Space.Models.wRace]

/-- **`warlaw_means_rule` is not vacuous**: Lex.PersonalRights' abuse model (`PersonalRights.Models.tE`,
`tBanded4`; four individuals, one bad per state): the exception premise with abuse 4, the move banded at −3 and 0,
an honest gain `useGain (1/3) 0 (1 · 6) 3 = 1` per unit of good-state weight, and the bound 1/5 below the chance of
being bad, 1/4. -/
theorem warlaw_means_rule_nonvacuous :
    ∃ (W : World) (C : Contract W) (lS lR : C.Law) (o : W.Being) (G : Finset W.Being) (A : ℝ)
      (hon : C.State → ℝ) (lo hi q e k S D : ℝ),
      C.Exception lS lR o G A hon ∧ C.Banded lS lR lo hi ∧ lo < hi ∧
      C.honestTotal o hon ≤ (C.mass - C.pBad o) * PersonalRights.useGain q e (k * S) D ∧
      0 ≤ PersonalRights.useGain q e (k * S) D ∧ 0 < A ∧
      PersonalRights.tortureBound q e (k * S) D A < C.pBad o / C.mass := by
  refine ⟨_, _, _, _, _, _, _, _, -3, 0, 1 / 3, 0, 1, 6, 3, PersonalRights.Models.tE 4 (by norm_num),
    PersonalRights.Models.tBanded4, by norm_num, ?_, by norm_num [PersonalRights.useGain], by norm_num, ?_⟩
  · rw [PersonalRights.Models.tM_honest, Worlds.OneBad.mk_pBad, Worlds.OneBad.mk_mass]
    norm_num [PersonalRights.useGain]
  · rw [Worlds.OneBad.mk_pBad, Worlds.OneBad.mk_mass]
    norm_num [PersonalRights.tortureBound, PersonalRights.useGain]

/-- **`cyberspace_hardware_rule` is not vacuous**: Lex.Cyberspace's geography of Lex.Lineages' world
(`Cyberspace.Models.geoM`): every being's hardware at the site `true`, each polity's territory its own site; the AI copy
3 harms the individual 0 when bad (`Lineages.M.harm_consistent`); the haven polity `false` is not the hardware's. -/
theorem cyberspace_hardware_rule_nonvacuous :
    ∃ (W : World) (C : Contract W) (G : Cyberspace.Geography W) (pol : G.Site → G.Polity) (k t : W.Being)
      (x : G.Site) (lU lH : C.Law) (jU : G.Polity),
      G.Partition pol ∧ G.hw k = {x} ∧ jU ≠ pol x ∧ C.HarmInBadHands lU lH k t ∧ lH ∈ C.feasible :=
  ⟨_, Lineages.M.harmM 3 0, Cyberspace.Models.geoM, id, 3, 0, true, false, true, false,
    ⟨fun _ _ => Set.mem_singleton_iff⟩, rfl, by decide, Lineages.M.harm_consistent 3 0, Set.mem_univ _⟩

/-- **`humanrights_review_above` is not vacuous**: Lex.Checks' two-office model (`Checks.TwoOffices.cm` with harm 4,
cost 1/2, the taxpayer paying): the check on office 0 by office 1, two independent holders each bad with chance 1/2,
the cost progressive and the same in every state, 1/2 below `p (1 - p) H = 1`. -/
theorem humanrights_review_above_nonvacuous :
    ∃ (W : World) (C : Contract W) (holder : C.Office → W.Being) (l l' : C.Law) (R : Checks.Remedy C holder l l')
      (κ : W.Being → ℝ),
      R.Progressive ∧ W.actor (holder R.acting) ∧ W.actor (holder R.checking) ∧
      Checks.Independent C (holder R.acting) (holder R.checking) ∧ (∀ s b, R.cost s b = κ b) ∧
      ∑ b ∈ R.affected, C.chance b * κ b <
        Checks.badChance C (holder R.acting) * (1 - Checks.badChance C (holder R.acting)) * R.harmMass := by
  have h4 : (0 : ℝ) ≤ 4 := by norm_num
  have hc : (0 : ℝ) ≤ 1 / 2 := by norm_num
  refine ⟨_, _, _, _, _, Checks.TwoOffices.rem0 4 (1 / 2) h4 hc false false,
    fun b => if b = Checks.TwoOffices.payT false 0 then 1 / 2 else 0, ?_, trivial, trivial,
    Checks.TwoOffices.holders_independent, fun _ _ => rfl, ?_⟩
  · intro s b s' b' hp hc'
    have hb : b = 2 := by
      by_contra h
      simp [Checks.Remedy.prevented, Checks.TwoOffices.rem0, h] at hp
    have hb' : b' = 4 := by
      by_contra h
      simp [Checks.TwoOffices.rem0, Checks.TwoOffices.payT, h] at hc'
    subst hb hb'
    rcases s with ⟨_ | _, _ | _⟩ <;> rcases s' with ⟨_ | _, _ | _⟩ <;>
      simp [Checks.Remedy.prevented, Checks.TwoOffices.rem0, Checks.TwoOffices.sufferingT, Checks.TwoOffices.shareT,
        Checks.TwoOffices.payT, Checks.TwoOffices.holderT, Checks.TwoOffices.badT, Checks.TwoOffices.harmed0,
        Checks.TwoOffices.harmed1] <;> norm_num
  · have h1 : (Checks.TwoOffices.rem0 4 (1 / 2) h4 hc false false).harmMass = 4 := by
      simp [Checks.Remedy.harmMass, Checks.TwoOffices.rem0]
    have h2 : ∑ b ∈ (Checks.TwoOffices.rem0 4 (1 / 2) h4 hc false false).affected,
        (Checks.TwoOffices.cm 4 (1 / 2) h4 hc false).chance b *
          (if b = Checks.TwoOffices.payT false 0 then (1 / 2 : ℝ) else 0) = 1 / 2 := by
      simp [Checks.TwoOffices.rem0]
    have h3 : Checks.badChance (Checks.TwoOffices.cm 4 (1 / 2) h4 hc false)
        (Checks.TwoOffices.holderT (Checks.TwoOffices.rem0 4 (1 / 2) h4 hc false false).acting) = 1 / 2 :=
      Checks.TwoOffices.badChance_holder 0
    rw [h1, h2, h3]
    norm_num

/-- **`tortsII_proportional_causation` is not vacuous**: Lex.Torts' model A (`Torts.Models.modelA`): an individual and
an AI in a robot may injure each other; care costs 1 and removes an accident chance 1/4 of a harm 8; the probability of
causation is taken as 0 (so the preponderance rule never makes the injurer pay); premise R holds for no liability, and
insured strict liability gives each of the two 10 less the cost of efficient care. -/
theorem tortsII_proportional_causation_nonvacuous :
    ∃ (W : World) (C : Contract W) (G : Finset W.Being) (base : W.Being → ℝ) (c π q m : Fin 2 → ℝ) (h : ℝ)
      (lN lS : C.Law) (i : W.Being) (care : C.Action → Fin 2) (r : C.State → ℝ) (xs : Fin 2),
      StrictMono c ∧ (∃ y, Torts.socialCost c π h y < Torts.socialCost c π h ⊥) ∧ (∀ x, q x ≤ 1 / 2) ∧
      W.actor i ∧ Function.Surjective care ∧
      (∀ s a, C.payoffIf lN s i a = r s - TortsII.prepCost c q m h (care a)) ∧
      Torts.Reciprocal C G lN base (fun s => Torts.socialCost c π h (care (C.act lN s i))) ∧
      Torts.EfficientCare c π h xs ∧ Torts.Insured C G lS base (Torts.socialCost c π h xs) ∧
      (∀ s b, b ∉ G → C.welfare lS s b = C.welfare lN s b) ∧ G.Nonempty ∧ lS ∈ C.feasible :=
  ⟨_, Torts.Models.modelA, {0, 1}, fun _ => 10, Torts.Models.careCost, Torts.Models.accProb, fun _ => 0, fun _ => 0, 8,
    false, true, 0, id, fun s => Torts.Models.wA false s 0, 1,
    Torts.Models.careCost_strictMono, ⟨1, Torts.Models.care_pays⟩, fun _ => by norm_num, trivial,
    Function.surjective_id,
    fun s a => by simp [TortsII.prepCost, Torts.Models.pcL, Torts.Models.careL, Torts.Models.careCost],
    Torts.Models.modelA_reciprocal, Torts.Models.care_efficient, Torts.Models.modelA_insured,
    fun s b hb => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
      fin_cases b <;> simp_all [Torts.Models.wA],
    ⟨0, by simp⟩, Set.mem_univ _⟩

end D

end Lex.Witnesses
