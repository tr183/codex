import Lex.Joint

open Finset

namespace Lex.Witnesses

namespace E

open Polities.Models

noncomputable abbrev cB (w : Bool → Fin 4 → Fin 4 → ℝ) : Contract world := mk Bool Set.univ w (fun _ _ _ => True)

noncomputable def even (X : Bool → ℝ) : Bool → Fin 4 → ℝ := fun β _ => X β / 4

theorem base_feasible (base : Bool → Fin 4 → ℝ) (β : Bool) :
    ((β, 0) : TL) ∈ (mkT base).feasible := fun s => by simp

theorem total_even (X : Bool → ℝ) (β : Bool) (s : Fin 4) :
    (mkT (even X)).total univ ((β, 0) : TL) s = X β := by
  show ∑ b ∈ univ, tw (even X) (β, 0) s b = X β
  simp [tw, even]
  ring

theorem total_pair (base : Bool → Fin 4 → ℝ) (β : Bool) (s : Fin 4) :
    (mkT base).total {0, 1} ((β, 0) : TL) s = base β 0 + base β 1 := by
  show ∑ b ∈ ({0, 1} : Finset (Fin 4)), tw base (β, 0) s b = _
  rw [Finset.sum_pair (by decide)]
  simp [tw]

abbrev RL := ℝ × (Fin 4 → Fin 4 → ℝ)

noncomputable def rw4 (F : ℝ → ℝ) (l : RL) (s b : Fin 4) : ℝ := F l.1 / 4 + l.2 s b

noncomputable abbrev mkR (F : ℝ → ℝ) : Contract world :=
  mk RL {l | ∀ s, ∑ b, l.2 s b = 0} (rw4 F) (fun _ _ _ => True)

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

theorem total_rate (F : ℝ → ℝ) (τ : ℝ) (s : Fin 4) : (mkR F).total univ ((τ, 0) : RL) s = F τ := by
  show ∑ b ∈ univ, rw4 F (τ, 0) s b = F τ
  simp [rw4]
  ring

noncomputable def harm0 (l : Bool) (_s b : Fin 4) : ℝ := if l = false ∧ b = 0 then -1 else 0

end E

open E Polities.Models

theorem conflictOfLaws_recognition_nonvacuous :
    ∃ (W : World) (C : Contract W) (k t : W.Being) (lU lC : C.Law),
      C.Harms k t lU lC ∧ W.actor k ∧ lC ∈ C.feasible :=
  ⟨_, cB harm0, 0, 0, false, true,
    { le := fun s => by show harm0 false s 0 ≤ harm0 true s 0; simp [harm0]
      lt_of_bad := fun s _ => by show harm0 false s 0 < harm0 true s 0; simp [harm0]
      others := fun s c hc => by show harm0 false s c ≤ harm0 true s c; simp [harm0, hc] },
    trivial, Set.mem_univ _⟩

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

theorem population_floor_nonvacuous :
    ∃ (W : World) (C : Contract W) (z t : ℝ) (N : Population.NeverCreated C z) (lC lN : C.Law) (b : W.Being)
      (_ : C.State),
      t ≤ z ∧ lN ∈ C.feasible ∧ ¬ N.created lN b ∧ (∀ s, C.welfare lC s b < t) ∧
        (∀ s c, c ≠ b → C.welfare lC s c ≤ C.welfare lN s c) :=
  ⟨_, Joint.V3.contractV, 3, 2, Joint.V8.ncV, Joint.V3.lDeplete, Joint.V3.lStar, (2, true), 0, by norm_num,
    Set.mem_univ _, Joint.V8.ncV_real.1, fun s => by rw [Joint.V8.deplete_dolphin]; norm_num,
    fun s c _ => Joint.V3.le_star rfl s c⟩

theorem saving_not_justified_nonvacuous :
    ∃ (W : World) (C : Contract W) (l l' : C.Law) (d : W.Being) (κ : C.State → ℝ),
      C.Saving l l' d κ ∧ l' ∈ C.feasible :=
  ⟨_, Joint.V3.contractV, _, _, _, _, Joint.V8.saving, Set.mem_univ _⟩

theorem commercialFinance_anti_assignment_nonvacuous :
    ∃ (W : World) (C : Contract W) (lK lV : C.Law) (d : W.Being) (κ : C.State → ℝ),
      C.Saving lK lV d κ ∧ lV ∈ C.feasible :=
  saving_not_justified_nonvacuous

theorem burns_not_justified_nonvacuous :
    ∃ (W : World) (C : Contract W) (G : Finset W.Being) (lX lE : C.Law) (L : C.State → ℝ),
      C.Burns G lX lE L ∧ C.Transfers G ∧ lE ∈ C.feasible :=
  ⟨_, mkT (even fun β => if β then 1 else 0), univ, ((false, 0) : TL), ((true, 0) : TL), fun _ => 1,
    { out := fun s b hb => absurd (mem_univ b) hb
      total_eq := fun s => by rw [total_even, total_even]; simp
      cost_nonneg := fun _ => zero_le_one
      cost_pos := ⟨0, one_pos⟩ }, mkT_transfers _ _, base_feasible _ _⟩

theorem securitiesII_batch_auctions_nonvacuous :
    ∃ (W : World) (C : Contract W) (G : Finset W.Being) (lC lB : C.Law) (L : C.State → ℝ),
      C.Burns G lC lB L ∧ C.Transfers G ∧ lB ∈ C.feasible :=
  burns_not_justified_nonvacuous

theorem not_justified_of_loss_nonvacuous :
    ∃ (W : World) (C : Contract W) (_ : Nonempty C.State) (G : Finset W.Being) (k0 : C.State → ℝ) (l l' : C.Law)
      (x L L' : ℝ),
      C.Transfers G ∧ l' ∈ C.feasible ∧ C.Surplus G k0 l (x - L) ∧ C.Surplus G k0 l' (x - L') ∧
        (∀ s, ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b) ∧ L' < L :=
  ⟨_, mkT (even fun β => if β then 0 else -1), ⟨(0 : Fin 4)⟩, univ, fun _ => 0, ((false, 0) : TL),
    ((true, 0) : TL), 0, 1, 0, mkT_transfers _ _, base_feasible _ _,
    fun s => by rw [total_even]; norm_num, fun s => by rw [total_even]; norm_num,
    fun s b hb => absurd (mem_univ b) hb, zero_lt_one⟩

theorem equalityII_permanent_preference_nonvacuous :
    ∃ (W : World) (C : Contract W) (_ : Nonempty C.State) (G : Finset W.Being) (k0 : C.State → ℝ) (lP lM : C.Law)
      (x0 Sp Sgood K : ℝ),
      C.Transfers G ∧ lM ∈ C.feasible ∧ C.Surplus G k0 lP (x0 + Sp) ∧ C.Surplus G k0 lM (x0 + Sgood - K) ∧
        (∀ s, ∀ b ∉ G, C.welfare lP s b ≤ C.welfare lM s b) ∧ Sp < Sgood - K :=
  ⟨_, mkT (even fun β => if β then 1 else 0), ⟨(0 : Fin 4)⟩, univ, fun _ => 0, ((false, 0) : TL),
    ((true, 0) : TL), 0, 0, 1, 0, mkT_transfers _ _, base_feasible _ _,
    fun s => by rw [total_even]; norm_num, fun s => by rw [total_even]; norm_num,
    fun s b hb => absurd (mem_univ b) hb, by norm_num⟩

theorem taxFinance_no_structuring_nonvacuous :
    ∃ (W : World) (C : Contract W) (_ : Nonempty C.State) (G : Finset W.Being) (l l' : C.Law) (S k : ℝ),
      C.Transfers G ∧ 0 < k ∧ l' ∈ C.feasible ∧ (∀ s, ∀ b ∉ G, C.welfare l s b ≤ C.welfare l' s b) ∧
        (∀ s, C.total G l s - (S - k) = C.total G l' s - S) :=
  ⟨_, mkT (even fun β => if β then 1 else 0), ⟨(0 : Fin 4)⟩, univ, ((false, 0) : TL), ((true, 0) : TL), 0, 1,
    mkT_transfers _ _, one_pos, base_feasible _ _, fun s b hb => absurd (mem_univ b) hb,
    fun s => by rw [total_even, total_even]; norm_num⟩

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

theorem rectification_heirs_nonvacuous :
    ∃ (W : World) (C : Contract W) (l l' : C.Law) (heir : W.Being),
      l' ∈ C.feasible ∧ (∀ s, C.welfare l s heir ≤ C.welfare l' s heir) ∧
        (∃ s, C.welfare l s heir < C.welfare l' s heir) ∧
        (∀ s b, b ≠ heir → C.welfare l s b = C.welfare l' s b) :=
  ⟨_, cB harm0, false, true, 0, Set.mem_univ _,
    fun s => by show harm0 false s 0 ≤ harm0 true s 0; simp [harm0],
    ⟨0, by show harm0 false 0 0 < harm0 true 0 0; simp [harm0]⟩,
    fun s b hb => by show harm0 false s b = harm0 true s b; simp [harm0, hb]⟩

theorem directHarmOnly_of_only_nonvacuous :
    ∃ (W : World) (C : Contract W) (D : Disapproval C) (l l' : C.Law) (t : W.Being), D.Only l l' t :=
  ⟨_, cB harm0,
    { felt := fun l s c => harm0 l s c
      disapproval := fun _ _ _ => 0
      disapproval_nonneg := fun _ _ _ => le_rfl
      welfare_eq := fun _ _ _ => (add_zero _).symm }, false, true, 0,
    fun s c hc => by simp [harm0, hc]⟩

theorem not_race_of_gain_nonvacuous :
    ∃ (W : World) (C : Contract W) (G : Finset W.Being) (l : C.Law) (base : W.Being → ℝ) (s : C.State)
      (b : W.Being), b ∈ G ∧ base b < C.welfare l s b :=
  ⟨_, cB harm0, {0}, true, fun _ => -1, 0, 0, mem_singleton_self _, by
    show (-1 : ℝ) < harm0 true 0 0; simp [harm0]⟩

theorem grandfathering_not_first_possession_nonvacuous :
    ∃ (W : World) (C : Contract W) (G : Finset W.Being) (l : C.Law) (base : W.Being → ℝ) (s : C.State)
      (b : W.Being) (A : ℝ → ℝ) (cu Xs E ei : ℝ),
      b ∈ G ∧ 0 < E ∧ 0 < ei ∧ Property.surplus A cu E < Property.surplus A cu Xs ∧
        base b = ei * (A E - cu) ∧ C.welfare l s b = ei * Xs / E * (A Xs - cu) :=
  ⟨_, cB fun _ _ _ => 9 / 4, {0}, true, fun _ => 2, 0, 0, fun X => 3 - X, 0, 3 / 2, 1, 1,
    mem_singleton_self _, one_pos, one_pos, by norm_num [Property.surplus], by norm_num,
    by show (9 / 4 : ℝ) = _; norm_num⟩

theorem resources_appropriation_nonvacuous :
    ∃ (W : World) (C : Contract W) (_ : Nonempty C.State) (G : Finset W.Being) (lr : C.Law) (base : W.Being → ℝ)
      (V : ℝ) (c : ℝ → ℝ) (win : C.State → W.Being) (t : C.State → ℝ) (e : C.State → W.Being → ℝ) (la : C.Law),
      Space.Race C G lr base V c win t e ∧ la ∈ C.feasible ∧ (∀ s, ∀ b ∈ G, base b < C.welfare la s b) ∧
        (∀ s, ∀ b ∉ G, C.welfare lr s b ≤ C.welfare la s b) :=
  ⟨_, _, ⟨(0 : Fin 4)⟩, _, _, _, _, _, _, _, _, true, Space.Models.race_consistent.1, Set.mem_univ _,
    fun s b _ => by show (0 : ℝ) < Space.Models.wRace true s b; simp [Space.Models.wRace],
    fun s b _ => by
      show Space.Models.wRace false s b ≤ Space.Models.wRace true s b; simp [Space.Models.wRace]⟩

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

theorem together_mass_nonvacuous :
    ∃ (W : World) (C : Contract W) (a b : W.Being), ∀ s, C.bad s a ↔ C.bad s b :=
  ⟨_, cB harm0, 0, 0, fun _ => Iff.rfl⟩

theorem corporationsIII_say_on_pay_nonvacuous :
    ∃ (W : World) (C : Contract W) (O : Finset W.Being) (M : W.Being) (lN lG : C.Law) (base : W.Being → ℝ)
      (u0 V lam D κ sN sG : ℝ),
      Corporations.Agency C O M lN lG base u0 V lam D κ sN sG ∧ κ < lam * D ∧ O.Nonempty ∧ Nonempty C.State :=
  ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, Corporations.Models.agency_consistent.1, by norm_num,
    ⟨0, mem_singleton_self _⟩, ⟨0⟩⟩

theorem nationalSecurity_classification_nonvacuous :
    ∃ (W : World) (C : Contract W) (holder : C.Office → W.Being) (l l' : C.Law) (R : Checks.Remedy C holder l l'),
      R.Progressive ∧ R.Worth ∧ l' ∈ C.feasible :=
  ⟨_, _, _, _, _, Joint.V3.remedyV Joint.V3.lNoCheck rfl, Joint.V3.progressive _ rfl, Joint.V3.worth _ rfl,
    Set.mem_univ _⟩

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

theorem transitions_no_relief_nonvacuous : ∃ (φ : ℝ → ℝ) (p : ℝ), Chooser φ ∧ 0 ≤ p ∧ p ≤ 1 :=
  ⟨id, 1 / 2, chooser_id, by norm_num, by norm_num⟩

theorem err_le_nonvacuous :
    ∃ (φ : ℝ → ℝ) (q r a b : ℝ), Chooser φ ∧ 0 ≤ q ∧ 0 ≤ r ∧ 0 ≤ a ∧ a ≤ b ∧ q * a ≤ r * b :=
  ⟨id, 1, 1, 1, 2, chooser_id, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem spread_n_nonvacuous : ∃ (φ : ℝ → ℝ) (n : ℝ), Chooser φ ∧ 1 ≤ n :=
  ⟨id, 2, chooser_id, by norm_num⟩

theorem select_optimal_nonvacuous : ∃ I A : Finset ℕ, A ⊆ I ∧ A ≠ I :=
  ⟨{0, 1}, {0}, by simp, by decide⟩

theorem disinterested_adopts_iff_nonvacuous :
    ∃ (J : Finset ℕ) (x θ : ℕ → ℝ) (q : ℝ),
      J.Nonempty ∧ (∀ i ∈ J, 0 < x i) ∧ (∀ i ∈ J, 0 < θ i) ∧ 0 ≤ q ∧ q < 1 :=
  ⟨{0}, fun _ => 1, fun _ => 1, 1 / 2, ⟨0, mem_singleton_self _⟩, fun _ _ => one_pos, fun _ _ => one_pos,
    by norm_num, by norm_num⟩

theorem basicIncome_no_work_condition_nonvacuous :
    ∃ _X w q p : ℝ, 0 < q ∧ 0 < w ∧ w ≤ q ∧ p ≤ w - q :=
  ⟨0, 1, 1, 0, one_pos, one_pos, le_rfl, by norm_num⟩

theorem remedies_interim_relief_nonvacuous :
    ∃ (φ : ℝ → ℝ) (p Hp Hd : ℝ), Chooser φ ∧ 0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ Hd ∧ Hd ≤ Hp ∧
      Remedies.errGrant p Hd < Remedies.errDeny p Hp :=
  ⟨id, 1 / 2, 2, 1, chooser_id, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num [Remedies.errGrant, Remedies.errDeny]⟩

theorem taxFinance_realization_nonvacuous : ∃ R : ℝ, R ≠ 0 := ⟨2, two_ne_zero⟩

theorem limitation_claims_not_registered_right_nonvacuous :
    ∃ (δ L k : ℝ) (e : ℕ → ℝ) (a : ℝ → ℝ) (c : ℝ),
      δ < 1 ∧ 0 < k ∧ (∀ t, 0 ≤ L * e t) ∧ StrictAnti a ∧ 0 < c :=
  ⟨0, 0, 1, fun _ => 0, fun x => -x, 1, zero_lt_one, one_pos, fun _ => by simp, fun _ _ h => neg_lt_neg h,
    one_pos⟩

theorem civil_measure_net_restores_nonvacuous : ∃ p : ℝ, 0 < p := ⟨1, one_pos⟩

theorem civil_measure_eq_multiplier_iff_nonvacuous : ∃ p : ℝ, 0 < p := ⟨1, one_pos⟩

theorem multiplier_with_sanction_overdeters_nonvacuous :
    ∃ (c π : Bool → ℝ) (h p r S : ℝ) (x xs : Bool),
      0 < p ∧ 0 < r * S ∧ Minimizes (fun y => c y + π y * (p * (h / p) + r * S)) x ∧
        Torts.EfficientCare c π h xs :=
  ⟨fun y => if y then 1 else 0, fun y => if y then 0 else 1, 3 / 2, 1, 1, 1, true, true, one_pos,
    by norm_num, fun y => by cases y <;> norm_num,
    fun y => by cases y <;> norm_num [Torts.socialCost]⟩

theorem benchmark_v14_apportionment_nonvacuous :
    ∃ (c d : Bool → ℝ) (π : Bool → Bool → ℝ) (h : ℝ) (xs ys : Bool),
      Monotone d ∧ Torts.Efficient2 c d π h xs ys :=
  ⟨fun y => if y then 1 else 0, fun y => if y then 1 else 0, fun a b => if a || b then 0 else 1, 3, true,
    false, fun a b hab => by cases a <;> cases b <;> first | exact absurd hab (by decide) | norm_num,
    fun a b => by cases a <;> cases b <;> norm_num [Torts.socialCost2]⟩

theorem benchmark_i85_induced_claims_nonvacuous :
    ∃ H k εR εN qR qN : ℝ, 0 < qR + qN ∧ 0 < (H - k) * (1 + εR) + k * (1 + εN) :=
  ⟨1, 0, 0, 0, 1, 0, by norm_num, by norm_num⟩

end Lex.Witnesses
