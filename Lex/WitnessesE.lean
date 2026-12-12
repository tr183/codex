/-
Lex.WitnessesE: the hypotheses of headline theorems hold together (part E).

A theorem of the form "if H₁, …, Hₙ then P" says nothing if no model meets H₁, …, Hₙ at once. For each headline
theorem of `Lex.Derived` in this part (conflict of laws, transitions, population, the premise shapes of the last
chapters, the reform and error tools, the benchmark questions), this module proves `<headline>_nonvacuous`: some
concrete world, contract, laws and numbers meet every hypothesis of the headline at once, so the headline applies to
something. Where an existing module model already meets them, the witness cites it. Where a headline has no
hypothesis beyond its data (an identity or an equivalence that holds for all values), no witness is needed and none
is given; the table of witnesses says so.

The contracts used are the module models: the four-being model of `Lex.Polities` (`Polities.Models.mk`, with any
laws and any welfare table, and `Polities.Models.mkT`, its laws with lump-sum transfers, where the transfers premise
holds for every group), the joint model of `Lex.Joint`, the court model of `Lex.Courts`, the agency and tort models
of `Lex.Corporations` and the race model of `Lex.Space`.
-/
import Lex.Joint

open Finset

namespace Lex.Witnesses

namespace E

open Polities.Models

/-- A contract of the four-being model with two laws, `false` and `true`, both feasible, and the welfare table `w`. -/
noncomputable abbrev cB (w : Bool → Fin 4 → Fin 4 → ℝ) : Contract world := mk Bool Set.univ w (fun _ _ _ => True)

/-- An even base: each of the four beings gets a quarter of the total `X β` under the base law `β`. -/
noncomputable def even (X : Bool → ℝ) : Bool → Fin 4 → ℝ := fun β _ => X β / 4

/-- The law `(β, 0)` (the base law `β`, no transfers) is feasible in the model with transfers. -/
theorem base_feasible (base : Bool → Fin 4 → ℝ) (β : Bool) :
    ((β, 0) : TL) ∈ (mkT base).feasible := fun s => by simp

/-- Under the even base, the four beings' total under the law `(β, 0)` is `X β`. -/
theorem total_even (X : Bool → ℝ) (β : Bool) (s : Fin 4) :
    (mkT (even X)).total univ ((β, 0) : TL) s = X β := by
  show ∑ b ∈ univ, tw (even X) (β, 0) s b = X β
  simp [tw, even]
  ring

/-- Under any base, the total of beings 0 and 1 under the law `(β, 0)`. -/
theorem total_pair (base : Bool → Fin 4 → ℝ) (β : Bool) (s : Fin 4) :
    (mkT base).total {0, 1} ((β, 0) : TL) s = base β 0 + base β 1 := by
  show ∑ b ∈ ({0, 1} : Finset (Fin 4)), tw base (β, 0) s b = _
  rw [Finset.sum_pair (by decide)]
  simp [tw]

/-- Laws indexed by a real number (a rate), with lump-sum transfers: the base gives each of the four beings a quarter
of `F τ`. -/
abbrev RL := ℝ × (Fin 4 → Fin 4 → ℝ)

/-- Welfare under a rate law with transfers. -/
noncomputable def rw4 (F : ℝ → ℝ) (l : RL) (s b : Fin 4) : ℝ := F l.1 / 4 + l.2 s b

/-- The contract with rate laws: the feasible laws are those whose transfers balance in every state. -/
noncomputable abbrev mkR (F : ℝ → ℝ) : Contract world :=
  mk RL {l | ∀ s, ∑ b, l.2 s b = 0} (rw4 F) (fun _ _ _ => True)

/-- **The transfers premise holds in the model with rate laws**, for every group. -/
theorem mkR_transfers (F : ℝ → ℝ) (G : Finset (Fin 4)) : Contract.Transfers (mkR F) G := by
  intro l' hl' τ hτ
  refine ⟨(l'.1, fun s b => l'.2 s b + if b ∈ G then τ s b else 0), ?_, ?_⟩
  · intro s
    show ∑ b, (l'.2 s b + if b ∈ G then τ s b else 0) = 0
    rw [Finset.sum_add_distrib, hl' s, Finset.sum_ite_mem, Finset.univ_inter, zero_add]
    exact hτ s
  · intro s b
    show rw4 F _ s b = rw4 F l' s b + _
    simp only [rw4]
    split_ifs <;> ring

/-- Under a rate law without transfers the four beings' total is `F τ`. -/
theorem total_rate (F : ℝ → ℝ) (τ : ℝ) (s : Fin 4) : (mkR F).total univ ((τ, 0) : RL) s = F τ := by
  show ∑ b ∈ univ, rw4 F (τ, 0) s b = F τ
  simp [rw4]
  ring

/-- One being (being 0) loses 1 under `false` and nobody else is affected: the basic harm table. -/
noncomputable def harm0 (l : Bool) (_s b : Fin 4) : ℝ := if l = false ∧ b = 0 then -1 else 0

end E

open E Polities.Models

/-! ## Contract models -/

/-- **`conflictOfLaws_recognition` is not vacuous.** In the four-being model, recognizing the foreign judgment
(`false`) costs being 0 one unit in every state, the condition (`true`) costs nobody anything; being 0 is an actor, is
bad in state 0, and suffers there: premise H holds. -/
theorem conflictOfLaws_recognition_nonvacuous :
    ∃ (W : World) (C : Contract W) (k t : W.Being) (lU lC : C.Law),
      C.Harms k t lU lC ∧ W.actor k ∧ lC ∈ C.feasible :=
  ⟨_, cB harm0, 0, 0, false, true,
    { le := fun s => by show harm0 false s 0 ≤ harm0 true s 0; simp [harm0]
      lt_of_bad := fun s _ => by show harm0 false s 0 < harm0 true s 0; simp [harm0]
      others := fun s c hc => by show harm0 false s c ≤ harm0 true s c; simp [harm0, hc] },
    trivial, Set.mem_univ _⟩

/-- **`conflictOfLaws_double_criminality` is not vacuous.** In the four-being model, the law `false` forbids being 0
a self-regarding liberty worth 1 to it in every state; the lift (`true`) frees it and costs nobody else anything; the
foreign law `lX` is the forbidding law itself. -/
theorem conflictOfLaws_double_criminality_nonvacuous :
    ∃ (W : World) (C : Contract W) (lift : C.Law → W.Being → W.Liberty → C.Law) (l lX : C.Law) (b : W.Being)
      (x : W.Liberty),
      (∀ s, C.welfare l s b ≤ C.welfare (lift l b x) s b) ∧ lift l b x ∈ C.feasible ∧
        Criminal.SelfRegarding C lift l b x ∧ Criminal.OfUse C lift l b x ∧
        (∀ s c, C.welfare lX s c ≤ C.welfare l s c) :=
  ⟨_, cB harm0, fun _ _ _ => true, false, false, 0, (),
    fun s => by show harm0 false s 0 ≤ harm0 true s 0; simp [harm0], Set.mem_univ _,
    fun s c hc => by show harm0 false s c ≤ harm0 true s c; simp [harm0, hc],
    ⟨0, by show harm0 false 0 0 < harm0 true 0 0; simp [harm0]⟩, fun _ _ => le_rfl⟩

/-- **`transitions_grandfathering` is not vacuous.** In the four-being model with transfers, the permanent
grandfathering law and the law that ends it give the group the common part `0` less the two grandfathering costs of
the one plant `0`, whose cost of change `0` is below the threshold `1`. -/
theorem transitions_grandfathering_nonvacuous :
    ∃ (W : World) (C : Contract W) (_ : Nonempty C.State) (G : Finset W.Being) (lP lE : C.Law) (κ : C.State → ℝ)
      (P : Finset ℕ) (h : ℝ) (c : ℕ → ℝ) (t : ℕ),
      C.Transfers G ∧ lE ∈ C.feasible ∧ (∀ s, ∀ b ∉ G, C.welfare lP s b ≤ C.welfare lE s b) ∧
        (∀ s, C.total G lP s = κ s - Transitions.gfCost P P h c) ∧
        (∀ s, C.total G lE s = κ s - Transitions.gfCost P (Transitions.effSet P h c) h c) ∧ t ∈ P ∧ c t < h := by
  let X : Bool → ℝ := fun β => if β then -Transitions.gfCost {0} (Transitions.effSet {0} 1 (fun _ => 0)) 1
    (fun _ => 0) else -Transitions.gfCost {0} {0} 1 (fun _ => 0)
  refine ⟨_, mkT (even X), ⟨(0 : Fin 4)⟩, univ, ((false, 0) : TL), ((true, 0) : TL), fun _ => 0, {0}, 1,
    fun _ => 0, 0, mkT_transfers _ _, base_feasible _ _, fun s b hb => absurd (mem_univ b) hb,
    fun s => ?_, fun s => ?_, mem_singleton_self _, one_pos⟩
  · rw [total_even]; simp [X]
  · rw [total_even]; simp [X]

/-- **`population_floor` is not vacuous.** In the joint model, premise NC holds at the level `3` with the dolphin of
generation 2 a candidate that the justified law does not create; the overusing law creates it at welfare 1, below the
threshold `2 ≤ 3`, and leaves nobody else better off (`Lex.Joint.V8.ncV`, `Lex.Joint.V8.nc_rejects`). -/
theorem population_floor_nonvacuous :
    ∃ (W : World) (C : Contract W) (z t : ℝ) (N : Population.NeverCreated C z) (lC lN : C.Law) (b : W.Being)
      (_ : C.State),
      t ≤ z ∧ lN ∈ C.feasible ∧ ¬ N.created lN b ∧ (∀ s, C.welfare lC s b < t) ∧
        (∀ s c, c ≠ b → C.welfare lC s c ≤ C.welfare lN s c) :=
  ⟨_, Joint.V3.contractV, 3, 2, Joint.V8.ncV, Joint.V3.lDeplete, Joint.V3.lStar, (2, true), 0, by norm_num,
    Set.mem_univ _, Joint.V8.ncV_real.1, fun s => by rw [Joint.V8.deplete_dolphin]; norm_num,
    fun s c _ => Joint.V3.le_star rfl s c⟩

/-- **`saving_not_justified` is not vacuous.** In the joint model, granting the right to the individual of
generation 0 saves it 1 in every state and leaves every other being as it was (`Lex.Joint.V8.saving`). -/
theorem saving_not_justified_nonvacuous :
    ∃ (W : World) (C : Contract W) (l l' : C.Law) (d : W.Being) (κ : C.State → ℝ),
      C.Saving l l' d κ ∧ l' ∈ C.feasible :=
  ⟨_, Joint.V3.contractV, _, _, _, _, Joint.V8.saving, Set.mem_univ _⟩

/-- **`commercialFinance_anti_assignment` is not vacuous**: the same saving in the joint model
(`Lex.Joint.V8.saving`). -/
theorem commercialFinance_anti_assignment_nonvacuous :
    ∃ (W : World) (C : Contract W) (lK lV : C.Law) (d : W.Being) (κ : C.State → ℝ),
      C.Saving lK lV d κ ∧ lV ∈ C.feasible :=
  saving_not_justified_nonvacuous

/-- **`burns_not_justified` is not vacuous.** In the four-being model with transfers, the law `false` gives the four
beings together 1 less than the law `true` in every state, and the transfers premise holds for them. -/
theorem burns_not_justified_nonvacuous :
    ∃ (W : World) (C : Contract W) (G : Finset W.Being) (lX lE : C.Law) (L : C.State → ℝ),
      C.Burns G lX lE L ∧ C.Transfers G ∧ lE ∈ C.feasible :=
  ⟨_, mkT (even fun β => if β then 1 else 0), univ, ((false, 0) : TL), ((true, 0) : TL), fun _ => 1,
    { out := fun s b hb => absurd (mem_univ b) hb
      total_eq := fun s => by rw [total_even, total_even]; simp
      cost_nonneg := fun _ => zero_le_one
      cost_pos := ⟨0, one_pos⟩ }, mkT_transfers _ _, base_feasible _ _⟩

/-- **`securitiesII_batch_auctions` is not vacuous**: the same cost burnt by the race to trade first, in the
four-being model with transfers. -/
theorem securitiesII_batch_auctions_nonvacuous :
    ∃ (W : World) (C : Contract W) (G : Finset W.Being) (lC lB : C.Law) (L : C.State → ℝ),
      C.Burns G lC lB L ∧ C.Transfers G ∧ lB ∈ C.feasible :=
  burns_not_justified_nonvacuous

/-- **`not_justified_of_loss` is not vacuous.** In the four-being model with transfers, the market's surplus `0`
loses 1 under `false` and nothing under `true`. -/
theorem not_justified_of_loss_nonvacuous :
    ∃ (W : World) (C : Contract W) (_ : Nonempty C.State) (G : Finset W.Being) (k0 : C.State → ℝ) (l l' : C.Law)
      (x L L' : ℝ),
      C.Transfers G ∧ l' ∈ C.feasible ∧ C.Surplus G k0 l (x - L) ∧ C.Surplus G k0 l' (x - L') ∧
        (∀ s, ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b) ∧ L' < L :=
  ⟨_, mkT (even fun β => if β then 0 else -1), ⟨(0 : Fin 4)⟩, univ, fun _ => 0, ((false, 0) : TL),
    ((true, 0) : TL), 0, 1, 0, mkT_transfers _ _, base_feasible _ _,
    fun s => by rw [total_even]; norm_num, fun s => by rw [total_even]; norm_num,
    fun s b hb => absurd (mem_univ b) hb, zero_lt_one⟩

/-- **`equalityII_permanent_preference` is not vacuous.** In the four-being model with transfers, the permanent
preference yields the surplus `0` and the measure that ends it the surplus `1 - 0`. -/
theorem equalityII_permanent_preference_nonvacuous :
    ∃ (W : World) (C : Contract W) (_ : Nonempty C.State) (G : Finset W.Being) (k0 : C.State → ℝ) (lP lM : C.Law)
      (x0 Sp Sgood K : ℝ),
      C.Transfers G ∧ lM ∈ C.feasible ∧ C.Surplus G k0 lP (x0 + Sp) ∧ C.Surplus G k0 lM (x0 + Sgood - K) ∧
        (∀ s, ∀ b ∉ G, C.welfare lP s b ≤ C.welfare lM s b) ∧ Sp < Sgood - K :=
  ⟨_, mkT (even fun β => if β then 1 else 0), ⟨(0 : Fin 4)⟩, univ, fun _ => 0, ((false, 0) : TL),
    ((true, 0) : TL), 0, 0, 1, 0, mkT_transfers _ _, base_feasible _ _,
    fun s => by rw [total_even]; norm_num, fun s => by rw [total_even]; norm_num,
    fun s b hb => absurd (mem_univ b) hb, by norm_num⟩

/-- **`taxFinance_no_structuring` is not vacuous.** In the four-being model with transfers, the law `false` makes the
group spend `1` on structuring that the law `true` spares. -/
theorem taxFinance_no_structuring_nonvacuous :
    ∃ (W : World) (C : Contract W) (_ : Nonempty C.State) (G : Finset W.Being) (l l' : C.Law) (S k : ℝ),
      C.Transfers G ∧ 0 < k ∧ l' ∈ C.feasible ∧ (∀ s, ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b) ∧
        (∀ s, C.total G l s - (S - k) = C.total G l' s - S) :=
  ⟨_, mkT (even fun β => if β then 1 else 0), ⟨(0 : Fin 4)⟩, univ, ((false, 0) : TL), ((true, 0) : TL), 0, 1,
    mkT_transfers _ _, one_pos, base_feasible _ _, fun s b hb => absurd (mem_univ b) hb,
    fun s => by rw [total_even, total_even]; norm_num⟩

/-- **`culturalProperty_stolen_work` is not vacuous.** In the four-being model with transfers between the owner (0)
and the buyer (1), keeping the work costs the pair `borne 1 1`, returning it `borne 0 1`, and the other beings are
not affected. -/
theorem culturalProperty_stolen_work_nonvacuous :
    ∃ (W : World) (C : Contract W) (_ : Nonempty C.State) (_ : DecidableEq W.Being) (o bu : W.Being)
      (lKeep lReturn : C.Law) (κ : C.State → ℝ) (k a L : ℝ),
      C.Transfers {o, bu} ∧ lReturn ∈ C.feasible ∧ k < a ∧ k < L ∧
        (∀ s, ∀ c ∉ ({o, bu} : Finset W.Being), C.welfare lKeep s c ≤ C.welfare lReturn s c) ∧
        (∀ s, C.total {o, bu} lKeep s = κ s - PropertyII.borne a L) ∧
        (∀ s, C.total {o, bu} lReturn s = κ s - PropertyII.borne k L) := by
  let base : Bool → Fin 4 → ℝ := fun β b =>
    if b = 0 then (if β then -PropertyII.borne 0 1 else -PropertyII.borne 1 1) else 0
  refine ⟨_, mkT base, ⟨(0 : Fin 4)⟩, inferInstance, 0, 1, ((false, 0) : TL), ((true, 0) : TL), fun _ => 0, 0, 1, 1,
    mkT_transfers _ _, base_feasible _ _, one_pos, one_pos, fun s c _ => ?_, fun s => ?_, fun s => ?_⟩
  · show tw base (false, 0) s c ≤ tw base (true, 0) s c
    by_cases hc : c = 0
    · subst hc; simp_all
    · simp [tw, base, hc]
  · rw [total_pair]; simp [base]
  · rw [total_pair]; simp [base]

/-- **`transport_cargo_liability` is not vacuous.** In the four-being model with transfers between the carrier (0)
and the shipper (1), the unlimited liability rule (`false`) leaves the pair a joint cost of 1, the default rule
(`true`) none. -/
theorem transport_cargo_liability_nonvacuous :
    ∃ (W : World) (C : Contract W) (_ : DecidableEq W.Being) (x y : W.Being) (lU lD : C.Law)
      (κ c c' : C.State → ℝ),
      C.JointCost x y lU lD κ c c' ∧ x ≠ y ∧ C.Transfers {x, y} ∧ lD ∈ C.feasible ∧ (∀ s, c' s ≤ c s) ∧
        ∃ s, c' s < c s := by
  let base : Bool → Fin 4 → ℝ := fun β b => if β = false ∧ b = 0 then -1 else 0
  refine ⟨_, mkT base, inferInstance, 0, 1, ((false, 0) : TL), ((true, 0) : TL), fun _ => 0, fun _ => 1,
    fun _ => 0, ⟨fun s => ?_, fun s => ?_, fun s b h0 _ => ?_⟩, by decide, mkT_transfers _ _, base_feasible _ _,
    fun _ => zero_le_one, ⟨0, one_pos⟩⟩
  · show tw base (false, 0) s 0 + tw base (false, 0) s 1 = 0 - 1
    simp [tw, base]
  · show tw base (true, 0) s 0 + tw base (true, 0) s 1 = 0 - 0
    simp [tw, base]
  · show tw base (false, 0) s b ≤ tw base (true, 0) s b
    simp [tw, base, h0]

/-- **`transport_general_average` is not vacuous.** In the four-being model, without general average (`false`) the
ship's owner (being 0) bears the jettison, 1, alone; with it (`true`) the venture's members 0 and 1 share it at the
mean `0`. -/
theorem transport_general_average_nonvacuous :
    ∃ (W : World) (C : Contract W) (G : Finset W.Being) (lN lGA : C.Law) (m : C.State → ℝ) (w0 : ℝ),
      (∀ b ∈ G, C.chance b = w0) ∧ (∀ s, ∀ b ∈ G, C.welfare lGA s b = m s) ∧
        (∀ s, ∑ b ∈ G, C.welfare lN s b ≤ G.card * m s) ∧ (∀ s, ∀ b ∉ G, C.welfare lN s b = C.welfare lGA s b) ∧
        (∃ s₀, ∃ b₀ ∈ G, C.welfare lN s₀ b₀ < m s₀) ∧ lGA ∈ C.feasible := by
  refine ⟨_, cB harm0, {0, 1}, false, true, fun _ => 0, 1, fun _ _ => rfl, fun s b _ => ?_, fun s => ?_,
    fun s b hb => ?_, ⟨0, 0, by simp, ?_⟩, Set.mem_univ _⟩
  · show harm0 true s b = 0; simp [harm0]
  · show ∑ b ∈ ({0, 1} : Finset (Fin 4)), harm0 false s b ≤ _
    rw [Finset.sum_pair (by decide)]; simp [harm0]
  · show harm0 false s b = harm0 true s b
    have : b ≠ 0 := fun h => hb (by simp [h])
    simp [harm0, this]
  · show harm0 false 0 0 < 0; simp [harm0]

/-- **`rectification_heirs` is not vacuous.** In the four-being model, sanctioning the heir (being 0) for its
ancestor's wrong (`false`) costs it 1 and changes nothing for anyone else. -/
theorem rectification_heirs_nonvacuous :
    ∃ (W : World) (C : Contract W) (l l' : C.Law) (heir : W.Being),
      l' ∈ C.feasible ∧ (∀ s, C.welfare l s heir ≤ C.welfare l' s heir) ∧
        (∃ s, C.welfare l s heir < C.welfare l' s heir) ∧
        (∀ s b, b ≠ heir → C.welfare l s b = C.welfare l' s b) :=
  ⟨_, cB harm0, false, true, 0, Set.mem_univ _,
    fun s => by show harm0 false s 0 ≤ harm0 true s 0; simp [harm0],
    ⟨0, by show harm0 false 0 0 < harm0 true 0 0; simp [harm0]⟩,
    fun s b hb => by show harm0 false s b = harm0 true s b; simp [harm0, hb]⟩

/-- **`directHarmOnly_of_only` is not vacuous.** In the four-being model, freeing being 0's conduct (from `false` to
`true`) costs the others nothing, with no disapproval at all: welfare is all felt. -/
theorem directHarmOnly_of_only_nonvacuous :
    ∃ (W : World) (C : Contract W) (D : Disapproval C) (l l' : C.Law) (t : W.Being), D.Only l l' t :=
  ⟨_, cB harm0,
    { felt := fun l s c => harm0 l s c
      disapproval := fun _ _ _ => 0
      disapproval_nonneg := fun _ _ _ => le_rfl
      welfare_eq := fun _ _ _ => (add_zero _).symm }, false, true, 0,
    fun s c hc => by simp [harm0, hc]⟩

/-- **`not_race_of_gain` is not vacuous.** In the four-being model, being 0, one of the racers, gets 0 under the law
`true`, more than the base `-1`. -/
theorem not_race_of_gain_nonvacuous :
    ∃ (W : World) (C : Contract W) (G : Finset W.Being) (l : C.Law) (base : W.Being → ℝ) (s : C.State)
      (b : W.Being), b ∈ G ∧ base b < C.welfare l s b :=
  ⟨_, cB harm0, {0}, true, fun _ => -1, 0, 0, mem_singleton_self _, by
    show (-1 : ℝ) < harm0 true 0 0; simp [harm0]⟩

/-- **`grandfathering_not_first_possession` is not vacuous.** With the benefit `A X = 3 - X`, no unit cost, present
use `E = 1` and the sustainable stock `Xs = 3/2` (surplus `2 < 9/4`), a user with share `ei = 1` has base `2`, and in
the four-being model the law `true` gives being 0 its proportional quota `9/4`. -/
theorem grandfathering_not_first_possession_nonvacuous :
    ∃ (W : World) (C : Contract W) (G : Finset W.Being) (l : C.Law) (base : W.Being → ℝ) (s : C.State)
      (b : W.Being) (A : ℝ → ℝ) (cu Xs E ei : ℝ),
      b ∈ G ∧ 0 < E ∧ 0 < ei ∧ Property.surplus A cu E < Property.surplus A cu Xs ∧
        base b = ei * (A E - cu) ∧ C.welfare l s b = ei * Xs / E * (A Xs - cu) :=
  ⟨_, cB fun _ _ _ => 9 / 4, {0}, true, fun _ => 2, 0, 0, fun X => 3 - X, 0, 3 / 2, 1, 1,
    mem_singleton_self _, one_pos, one_pos, by norm_num [Property.surplus], by norm_num,
    by show (9 / 4 : ℝ) = _; norm_num⟩

/-- **`resources_appropriation` is not vacuous.** The race model of `Lex.Space` (`Lex.Space.Models.race_consistent`):
two present individuals race for a resource worth 3 and dissipate it; equal shares (`true`) give every being 1, more
than its base 0. -/
theorem resources_appropriation_nonvacuous :
    ∃ (W : World) (C : Contract W) (_ : Nonempty C.State) (G : Finset W.Being) (lr : C.Law) (base : W.Being → ℝ)
      (V : ℝ) (c : ℝ → ℝ) (win : C.State → W.Being) (t : C.State → ℝ) (e : C.State → W.Being → ℝ) (la : C.Law),
      Space.Race C G lr base V c win t e ∧ la ∈ C.feasible ∧ (∀ s, ∀ b ∈ G, base b < C.welfare la s b) ∧
        (∀ s, ∀ b ∉ G, C.welfare lr s b ≤ C.welfare la s b) :=
  ⟨_, _, ⟨(0 : Fin 4)⟩, _, _, _, _, _, _, _, _, true, Space.Models.race_consistent.1, Set.mem_univ _,
    fun s b _ => by show (0 : ℝ) < Space.Models.wRace true s b; simp [Space.Models.wRace],
    fun s b _ => by
      show Space.Models.wRace false s b ≤ Space.Models.wRace true s b; simp [Space.Models.wRace]⟩

/-- **`reform_superior_of_gap` is not vacuous.** The court model of `Lex.Courts` (`Lex.Courts.parts_consistent`):
a publicly funded reform of burden `1/8`, progressive, lowers the party's chance of a wrong judgment from `1/2` to
`1/4`; with the stake 1 and the gap `g = 1/4`, the burden is below `g` times the stake. -/
theorem reform_superior_of_gap_nonvacuous :
    ∃ (W : World) (C : Contract W) (l l' : C.Law) (R : Courts.Reform C l l') (case : W.Being → ℝ) (E E' g : ℝ),
      R.Progressive ∧ (∀ b ∈ R.parties, 0 ≤ case b) ∧
        (∀ b ∈ R.parties, Courts.mass C R.wrong b = E * case b ∧ Courts.mass C R.wrong' b = E' * case b) ∧
        0 ≤ g ∧ g ≤ E - E' ∧ R.burden < g * R.stake case := by
  refine ⟨_, _, _, _, Courts.RD (1 / 8) (by norm_num) Set.univ, fun _ => 1, 1 / 2, 1 / 4, 1 / 4,
    Courts.RD_progressive (by norm_num) (by norm_num) _, fun _ _ => zero_le_one,
    Courts.RD_rates (by norm_num) _, by norm_num, by norm_num, ?_⟩
  rw [Courts.RD_burden, Courts.RD_stake]
  norm_num

/-- **`together_mass` is not vacuous**, but only degenerately here: in the four-being model one actor is bad in
each state, so two beings bad in the same states are the same being. -/
theorem together_mass_nonvacuous :
    ∃ (W : World) (C : Contract W) (a b : W.Being), ∀ s, C.bad s a ↔ C.bad s b :=
  ⟨_, cB harm0, 0, 0, fun _ => Iff.rfl⟩

/-- **`corporationsIII_say_on_pay` is not vacuous.** The agency model of `Lex.Corporations`
(`Lex.Corporations.Models.agency_consistent`): governance costs 1 and removes an agency cost of `λ D = 2`. -/
theorem corporationsIII_say_on_pay_nonvacuous :
    ∃ (W : World) (C : Contract W) (O : Finset W.Being) (M : W.Being) (lN lG : C.Law) (base : W.Being → ℝ)
      (u0 V lam D κ sN sG : ℝ),
      Corporations.Agency C O M lN lG base u0 V lam D κ sN sG ∧ κ < lam * D ∧ O.Nonempty ∧ Nonempty C.State :=
  ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, Corporations.Models.agency_consistent.1, by norm_num,
    ⟨0, mem_singleton_self _⟩, ⟨0⟩⟩

/-- **`nationalSecurity_classification` is not vacuous.** The joint model of `Lex.Joint` (`Lex.Joint.V3.remedyV`):
without the check, the bad holder of office 0 harms the individual of generation 1; a second holder under other
control can stop it; the check is worth its cost and progressive. -/
theorem nationalSecurity_classification_nonvacuous :
    ∃ (W : World) (C : Contract W) (holder : C.Office → W.Being) (l l' : C.Law) (R : Checks.Remedy C holder l l'),
      R.Progressive ∧ R.Worth ∧ l' ∈ C.feasible :=
  ⟨_, _, _, _, _, Joint.V3.remedyV Joint.V3.lNoCheck rfl, Joint.V3.progressive _ rfl, Joint.V3.worth _ rfl,
    Set.mem_univ _⟩

/-- **`benchmark_v55_negligent_debt` is not vacuous.** The tort model of `Lex.Corporations`
(`Lex.Corporations.Models.tort_consistent`, with care `true` efficient and `false` not): the shield's law leaves the
group the reciprocal social cost of no care, the insured law the cost of efficient care. -/
theorem benchmark_v55_negligent_debt_nonvacuous :
    ∃ (X : Type) (W : World) (C : Contract W) (c q : X → ℝ) (h : ℝ) (xD xs : X) (G : Finset W.Being)
      (lD lX : C.Law) (base : W.Being → ℝ) (b0 : W.Being),
      Corporations.EfficientCare c q h xs ∧ ¬ Corporations.EfficientCare c q h xD ∧
        Corporations.Reciprocal C G lD base (Corporations.socialCost c q h xD) ∧
        Corporations.Insured C G lX base (Corporations.socialCost c q h xs) ∧
        (∀ s, ∀ b ∉ G, C.welfare lX s b = C.welfare lD s b) ∧ b0 ∈ G ∧ C.states.Nonempty ∧ lX ∈ C.feasible :=
  ⟨Bool, _, Corporations.Models.cT, _, _, _, false, true, univ, false, true, _, 0,
    Corporations.judgmentProof_example.1, Corporations.judgmentProof_example.2.1,
    Corporations.Models.tort_consistent.1, Corporations.Models.tort_consistent.2.1,
    fun _ b hb => absurd (mem_univ b) hb, mem_univ _, ⟨0, mem_univ _⟩, Set.mem_univ _⟩

/-- **`benchmark_i67_unlike_polities` is not vacuous.** Two polities of equal size (`m = 1/2`) with unlike costs of
protection (`e = 1, 2`); the profile of terms `xs = (2, 1)` is optimal at the benefit parameter `a = 7/2` (the world
term is `3/2`, the gap `2`). In the four-being model with transfers the uniform law (`false`, uniform term 0) and the
optimal profile (`true`) give the group the corresponding world welfares. -/
theorem benchmark_i67_unlike_polities_nonvacuous :
    ∃ (J : Type) (_ : Fintype J) (W : World) (C : Contract W) (_ : Nonempty C.State) (G : Finset W.Being)
      (lu lo : C.Law) (κ : C.State → ℝ) (a u : ℝ) (m e xs : J → ℝ) (i j : J),
      C.Transfers G ∧ lo ∈ C.feasible ∧ (∀ s, ∀ b ∉ G, C.welfare lu s b ≤ C.welfare lo s b) ∧
        (∀ s, C.total G lu s = κ s + BenchmarkGapsII.wW a m e fun _ => u) ∧
        (∀ s, C.total G lo s = κ s + BenchmarkGapsII.wW a m e xs) ∧ BenchmarkGapsII.Opt a m e xs ∧
        (∀ j, 0 < m j * e j) ∧ a - BenchmarkGapsII.worldTerm m xs ≠ 0 ∧ e i ≠ e j := by
  let m : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let e : Fin 2 → ℝ := ![1, 2]
  let xs : Fin 2 → ℝ := ![2, 1]
  let X : Bool → ℝ := fun β => if β then BenchmarkGapsII.wW (7 / 2) m e xs
    else BenchmarkGapsII.wW (7 / 2) m e fun _ => 0
  refine ⟨Fin 2, inferInstance, _, mkT (even X), ⟨(0 : Fin 4)⟩, univ, ((false, 0) : TL), ((true, 0) : TL),
    fun _ => 0, 7 / 2, 0, m, e, xs, 0, 1, mkT_transfers _ _, base_feasible _ _,
    fun s b hb => absurd (mem_univ b) hb, fun s => ?_, fun s => ?_, ?_, ?_, ?_, ?_⟩
  · rw [total_even]; simp [X]
  · rw [total_even]; simp [X]
  · intro j
    fin_cases j <;> norm_num [BenchmarkGapsII.worldTerm, Fin.sum_univ_two, m, e, xs]
  · intro j
    fin_cases j <;> norm_num [m, e]
  · norm_num [BenchmarkGapsII.worldTerm, Fin.sum_univ_two, m, xs]
  · norm_num [e]

open Classical in
/-- **`benchmark_i11_targeted_lending` is not vacuous.** In the four-being model, in every state a default happens;
the collective sanction (`false`) costs every being 1, the targeted sanction (`true`) reaches only the officials, here
none; lending and the base are 0. -/
theorem benchmark_i11_targeted_lending_nonvacuous :
    ∃ (W : World) (C : Contract W) (R : Finset W.Being) (lC lT : C.Law) (base : C.State → W.Being → ℝ)
      (v : W.Being → ℝ → ℝ) (dflt : C.State → Prop) (bC : W.Being → ℝ),
      (∀ b, 0 ≤ bC b) ∧
        (∀ s b, C.welfare lC s b = base s b + v b (∑ r ∈ R, bC r) - if dflt s then bC b else 0) ∧
        (∀ s b, C.welfare lT s b = base s b + v b (∑ r ∈ R, bC r) - if dflt s ∧ b ∈ R then bC b else 0) ∧
        (∃ s b, dflt s ∧ b ∉ R ∧ 0 < bC b) ∧ lT ∈ C.feasible := by
  classical
  exact ⟨_, cB fun l _ _ => if l then 0 else -1, ∅, false, true, fun _ _ => 0, fun _ _ => 0, fun _ => True,
    fun _ => 1, fun _ => zero_le_one, fun s b => by show (if false = true then (0 : ℝ) else -1) = _; simp,
    fun s b => by show (if true = true then (0 : ℝ) else -1) = _; simp, ⟨0, 0, trivial, by simp, one_pos⟩,
    Set.mem_univ _⟩

/-- **`benchmark_x8_bequest_subsidy` is not vacuous.** One family (`k = 1`), `β = 1`, `η = ω = 1`; in the four-being
model whose laws are a rate with transfers, the law at the rate `τ` gives the group the family total at `τ`; every
rate law is feasible with balanced transfers, the one at `tauStar` among them. -/
theorem benchmark_x8_bequest_subsidy_nonvacuous :
    ∃ (W : World) (C : Contract W) (_ : Nonempty C.State) (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (k : ι → ℝ)
      (η ω β : ℝ) (G : Finset W.Being) (inhL : ℝ → C.Law) (κ : C.State → ℝ),
      (∀ i, 0 < k i) ∧ 0 < β ∧ C.Transfers G ∧ inhL (BenchmarkGapsII.tauStar η ω β) ∈ C.feasible ∧
        (∀ τ τ' s, ∀ b ∉ G, C.welfare (inhL τ) s b = C.welfare (inhL τ') s b) ∧
        (∀ τ s, C.total G (inhL τ) s = κ s + ∑ i, BenchmarkGapsII.famTot η ω β (k i) τ) := by
  let F : ℝ → ℝ := fun τ => ∑ _i : Unit, BenchmarkGapsII.famTot 1 1 1 1 τ
  refine ⟨_, mkR F, ⟨(0 : Fin 4)⟩, Unit, inferInstance, inferInstance, fun _ => 1, 1, 1, 1, univ,
    fun τ => ((τ, 0) : RL), fun _ => 0, fun _ => one_pos, one_pos, mkR_transfers _ _, fun s => by simp,
    fun _ _ s b hb => absurd (mem_univ b) hb, fun τ s => ?_⟩
  rw [total_rate]
  simp [F]

/-! ## Choosers and numbers -/

/-- **`transitions_no_relief` is not vacuous**: the utilitarian chooser and any chance `p ∈ [0, 1]`. -/
theorem transitions_no_relief_nonvacuous : ∃ (φ : ℝ → ℝ) (p : ℝ), Chooser φ ∧ 0 ≤ p ∧ p ≤ 1 :=
  ⟨id, 1 / 2, chooser_id, by norm_num, by norm_num⟩

/-- **`err_le` is not vacuous**: the utilitarian chooser, `q = 1`, `r = 1`, `a = 1`, `b = 2`. -/
theorem err_le_nonvacuous :
    ∃ (φ : ℝ → ℝ) (q r a b : ℝ), Chooser φ ∧ 0 ≤ q ∧ 0 ≤ r ∧ 0 ≤ a ∧ a ≤ b ∧ q * a ≤ r * b :=
  ⟨id, 1, 1, 1, 2, chooser_id, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- **`spread_n` is not vacuous**: the utilitarian chooser and `n = 2`. -/
theorem spread_n_nonvacuous : ∃ (φ : ℝ → ℝ) (n : ℝ), Chooser φ ∧ 1 ≤ n :=
  ⟨id, 2, chooser_id, by norm_num⟩

/-- **`select_optimal` is not vacuous**: a set of two candidates and one of its subsets. -/
theorem select_optimal_nonvacuous : ∃ I A : Finset ℕ, A ⊆ I ∧ A ≠ I :=
  ⟨{0, 1}, {0}, by simp, by decide⟩

/-- **`disinterested_adopts_iff` is not vacuous**: one disinterested owner with stake 1 and gain coefficient 1, and
the quorum `q = 1/2`. -/
theorem disinterested_adopts_iff_nonvacuous :
    ∃ (J : Finset ℕ) (x θ : ℕ → ℝ) (q : ℝ),
      J.Nonempty ∧ (∀ i ∈ J, 0 < x i) ∧ (∀ i ∈ J, 0 < θ i) ∧ 0 ≤ q ∧ q < 1 :=
  ⟨{0}, fun _ => 1, fun _ => 1, 1 / 2, ⟨0, mem_singleton_self _⟩, fun _ _ => one_pos, fun _ _ => one_pos,
    by norm_num, by norm_num⟩

/-- **`basicIncome_no_work_condition` is not vacuous**: wage and value of time both 1, and the condition `p = 0`.
(The contract `autoC X w q` is the module's own; its hypotheses are numeric.) -/
theorem basicIncome_no_work_condition_nonvacuous :
    ∃ _X w q p : ℝ, 0 < q ∧ 0 < w ∧ w ≤ q ∧ p ≤ w - q :=
  ⟨0, 1, 1, 0, one_pos, one_pos, le_rfl, by norm_num⟩

/-- **`remedies_interim_relief` is not vacuous, with relief granted strictly better**: the utilitarian chooser, the
plaintiff right with chance `1/2`, harms `Hd = 1` from a wrong grant and `Hp = 2` from a wrong denial. -/
theorem remedies_interim_relief_nonvacuous :
    ∃ (φ : ℝ → ℝ) (p Hp Hd : ℝ), Chooser φ ∧ 0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ Hd ∧ Hd ≤ Hp ∧
      Remedies.errGrant p Hd < Remedies.errDeny p Hp :=
  ⟨id, 1 / 2, 2, 1, chooser_id, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num [Remedies.errGrant, Remedies.errDeny]⟩

/-- **`taxFinance_realization` is not vacuous**: any nonzero return factor, `R = 2`. -/
theorem taxFinance_realization_nonvacuous : ∃ R : ℝ, R ≠ 0 := ⟨2, two_ne_zero⟩

/-- **`limitation_claims_not_registered_right` is not vacuous**: no discounting past the first period (`δ = 0`),
cost `k = 1`, no late loss (`L = 0`), the strictly decreasing `a T = -T` and `c = 1`. -/
theorem limitation_claims_not_registered_right_nonvacuous :
    ∃ (δ L k : ℝ) (e : ℕ → ℝ) (a : ℝ → ℝ) (c : ℝ),
      δ < 1 ∧ 0 < k ∧ (∀ t, 0 ≤ L * e t) ∧ StrictAnti a ∧ 0 < c :=
  ⟨0, 0, 1, fun _ => 0, fun x => -x, 1, zero_lt_one, one_pos, fun _ => by simp, fun _ _ h => neg_lt_neg h,
    one_pos⟩

/-- **`civil_measure_net_restores` is not vacuous**: any positive chance of a claim, `p = 1`. -/
theorem civil_measure_net_restores_nonvacuous : ∃ p : ℝ, 0 < p := ⟨1, one_pos⟩

/-- **`civil_measure_eq_multiplier_iff` is not vacuous**: any positive chance of a claim, `p = 1`. -/
theorem civil_measure_eq_multiplier_iff_nonvacuous : ∃ p : ℝ, 0 < p := ⟨1, one_pos⟩

/-- **`multiplier_with_sanction_overdeters` is not vacuous.** Two care levels: no care (`false`, cost 0, accident
chance 1) and care (`true`, cost 1, chance 0); harm `h = 3/2`, so care is efficient; with `p = 1` and a sanction
`r S = 1` on top of the full multiplier, care also minimizes the injurer's cost. -/
theorem multiplier_with_sanction_overdeters_nonvacuous :
    ∃ (c π : Bool → ℝ) (h p r S : ℝ) (x xs : Bool),
      0 < p ∧ 0 < r * S ∧ Minimizes (fun y => c y + π y * (p * (h / p) + r * S)) x ∧
        Torts.EfficientCare c π h xs :=
  ⟨fun y => if y then 1 else 0, fun y => if y then 0 else 1, 3 / 2, 1, 1, 1, true, true, one_pos,
    by norm_num, fun y => by cases y <;> norm_num,
    fun y => by cases y <;> norm_num [Torts.socialCost]⟩

/-- **`benchmark_v14_apportionment` is not vacuous.** Injurer and victim each choose no care (`false`) or care
(`true`); care costs each 1, the accident (harm `h = 3`) happens only if neither takes care; the injurer's care is
efficient, with the victim taking none. -/
theorem benchmark_v14_apportionment_nonvacuous :
    ∃ (c d : Bool → ℝ) (π : Bool → Bool → ℝ) (h : ℝ) (xs ys : Bool),
      Monotone d ∧ Torts.Efficient2 c d π h xs ys :=
  ⟨fun y => if y then 1 else 0, fun y => if y then 1 else 0, fun a b => if a || b then 0 else 1, 3, true,
    false, fun a b hab => by cases a <;> cases b <;> first | exact absurd hab (by decide) | norm_num,
    fun a b => by cases a <;> cases b <;> norm_num [Torts.socialCost2]⟩

/-- **`benchmark_i85_induced_claims` is not vacuous**: harm `H = 1`, no cost of a meritless claim (`k = 0`), no
inducement (`ε = 0`), only meritorious claims (`qR = 1`, `qN = 0`). -/
theorem benchmark_i85_induced_claims_nonvacuous :
    ∃ H k εR εN qR qN : ℝ, 0 < qR + qN ∧ 0 < (H - k) * (1 + εR) + k * (1 + εN) :=
  ⟨1, 0, 0, 0, 1, 0, by norm_num, by norm_num⟩

end Lex.Witnesses
