import Lex.Axioms

open Finset

namespace Lex.Assemble

variable {W : World}

open Classical in

structure Veil (W : World) where
  State : Type
  states : Finset State
  mem_states : ∀ s, s ∈ states := by intro s; exact Finset.mem_univ s
  prob : State → ℝ := fun _ => 1
  prob_pos : ∀ s, 0 < prob s := by intro; norm_num
  bad : State → W.Being → Prop
  bad_actor : ∀ s b, bad s b → W.actor b := by intros; trivial
  some_bad : ∀ s, ∃ b, bad s b
  some_good : ∀ s, ∃ b, W.actor b ∧ ¬ bad s b
  bad_possible : ∀ b, W.actor b → (∃ s, bad s b) ∧ ∃ s, ¬ bad s b
  chance : W.Being → ℝ := fun _ => 1
  chance_pos : ∀ b, 0 < chance b := by intro; norm_num
  standing : W.Lineage → ℝ := fun _ => 1
  standing_split : ∀ L, ∑ b ∈ (W.finite_lineage L).toFinset, chance b = standing L := by intro; simp
  copies_equal : ∀ b b', W.lineage b = W.lineage b' → chance b = chance b' := by intros; rfl
  persons_equal : ∀ b b', W.kind b ≠ .animal → W.kind b' ≠ .animal →
    standing (W.lineage b) = standing (W.lineage b') := by intros; rfl
  animal_lower : ∀ b b', W.kind b = .animal → W.kind b' = .human →
    standing (W.lineage b) < standing (W.lineage b')

theorem Veil.lt_two_mul_filter (V : Veil W) (b : W.Being) (hb : W.actor b) (p : V.State → Prop)
    {_ : DecidablePred p} (hp : ∀ s, p s) :
    ∑ s ∈ V.states, V.prob s < 2 * ∑ s ∈ V.states.filter p, V.prob s := by
  obtain ⟨⟨s, -⟩, -⟩ := V.bad_possible b hb
  rw [Finset.filter_true_of_mem fun s _ => hp s]
  have : 0 < ∑ s ∈ V.states, V.prob s := Finset.sum_pos (fun s _ => V.prob_pos s) ⟨s, V.mem_states s⟩
  linarith

structure Economy (W : World) (L S : Type) where
  welfare : L → S → W.Being → ℝ
  suffering : L → S → W.Being → ℝ
  share : L → S → W.Being → ℝ
  good : W.Being → ℝ → ℝ → ℝ
  env : L → S → Place → ℕ → ℝ
  use : L → S → Place → ℕ → ℝ
  regen : Place → ℝ → ℝ
  suffering_nonneg : ∀ l s b, 0 ≤ suffering l s b := by intros; first | exact le_rfl | exact le_max_right _ _
  suffering_sentient : ∀ l s b, ¬ W.sentient b → suffering l s b = 0 := by
    intro _ _ _ h; first | rfl | exact absurd trivial h
  consents : L → S → W.Being → Prop := fun _ _ _ => False
  consents_party : ∀ l s b, consents l s b → W.party b := by intro _ _ _ h; exact h.elim
  welfare_eq : ∀ l s b, welfare l s b = good b (share l s b) (env l s (W.place b) (W.gen b)) - suffering l s b
  good_mono_share : ∀ b e, Monotone fun s => good b s e
  good_mono_env : ∀ b s, Monotone (good b s) := by intro _ _ _ _ _; exact le_rfl
  use_nonneg : ∀ l s p n, 0 ≤ use l s p n := by intros; first | exact le_rfl | norm_num
  env_nonneg : ∀ l s p n, 0 ≤ env l s p n := by intros; first | exact le_rfl | norm_num
  env_step : ∀ l s p n, env l s p (n + 1) = regen p (env l s p n) - use l s p n := by intros; first | ring | norm_num
  regen_mono : ∀ p, Monotone (regen p)
  share_nonneg : ∀ l s b, 0 ≤ share l s b := by intros; first | exact le_rfl | exact le_max_right _ _
  budget : ∀ l s p n (g : Finset W.Being), (∀ b ∈ g, W.place b = p ∧ W.gen b = n) →
    ∑ b ∈ g, share l s b ≤ use l s p n

noncomputable abbrev Economy.table {L S : Type} [Fintype W.Being] (w : L → S → W.Being → ℝ)
    (hsent : ∀ l s b, ¬ W.sentient b → max (-(w l s b)) 0 = 0) : Economy W L S where
  welfare l s b := w l s b
  suffering l s b := max (-(w l s b)) 0
  share l s b := max (w l s b) 0
  good _ x _ := x
  env l s _ _ := ∑ c : W.Being, max (w l s c) 0
  use l s _ _ := ∑ c : W.Being, max (w l s c) 0
  regen _ x := 2 * x
  suffering_nonneg _ _ _ := le_max_right _ _
  suffering_sentient := hsent
  consents _ _ _ := False
  consents_party _ _ _ h := h.elim
  welfare_eq l s b := (max_zero_sub_eq_self (w l s b)).symm
  good_mono_share _ _ _ _ h := h
  good_mono_env _ _ _ _ _ := le_rfl
  use_nonneg _ _ _ _ := Finset.sum_nonneg fun _ _ => le_max_right _ _
  env_nonneg _ _ _ _ := Finset.sum_nonneg fun _ _ => le_max_right _ _
  env_step _ _ _ _ := by ring
  regen_mono _ a b h := by show 2 * a ≤ 2 * b; linarith
  share_nonneg _ _ _ := le_max_right _ _
  budget _ _ _ _ g _ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ g) fun _ _ _ => le_max_right _ _

noncomputable abbrev Economy.offset {L S : Type} (w : L → S → W.Being → ℝ) (K M : ℝ)
    (hK : ∀ l s b, 0 ≤ w l s b + K) (hM : 0 ≤ M)
    (hbudget : ∀ l s p n (g : Finset W.Being), (∀ b ∈ g, W.place b = p ∧ W.gen b = n) →
      ∑ b ∈ g, (w l s b + K) ≤ M) : Economy W L S where
  welfare l s b := w l s b
  suffering _ _ _ := 0
  share l s b := w l s b + K
  good _ x _ := x - K
  env _ _ _ _ := 0
  use _ _ _ _ := M
  regen _ x := x + M
  suffering_nonneg _ _ _ := le_rfl
  suffering_sentient _ _ _ _ := rfl
  consents _ _ _ := False
  consents_party _ _ _ h := h.elim
  welfare_eq _ _ _ := by ring
  good_mono_share _ _ _ _ h := sub_le_sub_right h _
  good_mono_env _ _ := monotone_const
  use_nonneg _ _ _ _ := hM
  env_nonneg _ _ _ _ := le_rfl
  env_step _ _ _ _ := by ring
  regen_mono _ a b h := by show a + M ≤ b + M; linarith
  share_nonneg := hK
  budget := hbudget

noncomputable abbrev Economy.pain {L S : Type} (σ : L → S → W.Being → ℝ) (hσ : ∀ l s b, 0 ≤ σ l s b)
    (hsent : ∀ l s b, ¬ W.sentient b → σ l s b = 0) : Economy W L S where
  welfare l s b := -σ l s b
  suffering := σ
  share _ _ _ := 0
  good _ x e := x + e
  env _ _ _ _ := 0
  use _ _ _ _ := 0
  regen _ x := x
  suffering_nonneg := hσ
  suffering_sentient := hsent
  welfare_eq _ _ _ := by simp
  good_mono_share _ _ _ _ h := by simpa using h
  good_mono_env _ _ _ _ h := by simpa using h
  env_step _ _ _ _ := by simp
  regen_mono _ _ _ h := h
  budget _ _ _ _ _ _ := by simp

open Classical in

structure Incentives (W : World) (L : Type) (V : Veil W) (welfare : L → V.State → W.Being → ℝ) where
  Action : Type
  act : L → V.State → W.Being → Action
  payoffIf : L → V.State → W.Being → Action → ℝ
  malice : L → V.State → W.Being → ℝ
  malice_nonneg : ∀ l s b, 0 ≤ malice l s b
  malice_good : ∀ l s b, ¬ V.bad s b → malice l s b = 0
  payoff_act : ∀ l s b, payoffIf l s b (act l s b) = welfare l s b + malice l s b
  selfish : V.State → W.Being → Prop
  self_interest : ∀ l s b, W.actor b → selfish s b → ∀ a, payoffIf l s b a ≤ payoffIf l s b (act l s b)
  mostly_selfish : ∀ b, W.actor b →
    ∑ s ∈ V.states, V.prob s < 2 * ∑ s ∈ V.states.filter (selfish · b), V.prob s

noncomputable abbrev Incentives.passive {L : Type} (V : Veil W) (welfare : L → V.State → W.Being → ℝ) :
    Incentives W L V welfare where
  Action := Unit
  act _ _ _ := ()
  payoffIf l s b _ := welfare l s b
  malice _ _ _ := 0
  malice_nonneg _ _ _ := le_rfl
  malice_good _ _ _ _ := rfl
  payoff_act _ _ _ := (add_zero _).symm
  selfish _ _ := True
  self_interest _ _ _ _ _ _ := le_rfl
  mostly_selfish b hb := V.lt_two_mul_filter b hb _ fun _ => trivial

noncomputable abbrev Incentives.best {L : Type} (V : Veil W) (welfare : L → V.State → W.Being → ℝ) {A : Type}
    (act : L → V.State → W.Being → A) (pay : L → V.State → W.Being → A → ℝ)
    (hact : ∀ l s b, pay l s b (act l s b) = welfare l s b)
    (hmax : ∀ l s b a, pay l s b a ≤ pay l s b (act l s b)) : Incentives W L V welfare where
  Action := A
  act := act
  payoffIf := pay
  malice _ _ _ := 0
  malice_nonneg _ _ _ := le_rfl
  malice_good _ _ _ _ := rfl
  payoff_act l s b := by rw [add_zero]; exact hact l s b
  selfish _ _ := True
  self_interest l s b _ _ a := hmax l s b a
  mostly_selfish b hb := V.lt_two_mul_filter b hb _ fun _ => trivial

structure Institutions (W : World) (L S : Type) (F : Set L) where
  holds : L → W.Being → W.Right → Prop := fun _ _ _ => True
  free : L → W.Being → W.Liberty → Prop := fun _ _ _ => True
  Measure : Type := Unit
  inForce : L → Measure → Prop := fun _ _ => False
  without : L → Measure → L := fun l _ => l
  without_feasible : ∀ l m, l ∈ F → inForce l m → without l m ∈ F := by
    intro _ m hl h; first | exact hl | exact h.elim | exact m.elim
  Office : Type := Unit
  Act : Type := Unit
  coercive : Act → Prop := fun _ => False
  checks : L → Office → Office → Prop := fun _ _ _ => True
  needs : L → Act → Set Office := fun _ _ => Set.univ
  power : L → S → Domain → (W.Being ⊕ W.Entity) → ℝ := fun _ _ _ _ => 0
  power_nonneg : ∀ l s d h, 0 ≤ power l s d h := by intros; exact le_rfl
  power_total : ∀ l s d (H : Finset (W.Being ⊕ W.Entity)), ∑ h ∈ H, power l s d h ≤ 1 := by intros; simp
  Level : Type := Unit
  Task : Type := Unit
  smaller : Level → Level → Prop := fun _ _ => False
  scope : Level → Set W.Being := fun _ => Set.univ
  affected : Task → Set W.Being := fun _ => Set.univ
  able : Level → Task → Prop := fun _ _ => True
  assigned : L → Task → Level := by exact fun _ _ => ()
  smaller_scope : ∀ j k, smaller j k → scope j ⊆ scope k := by intro _ _ h; exact h.elim
  smaller_irrefl : ∀ j, ¬ smaller j j := by intro _ h; exact h
  able_scope : ∀ j t, able j t → affected t ⊆ scope j := by intros; exact Set.subset_univ _

noncomputable abbrev Institutions.basic {L S : Type} {F : Set L}
    (free : L → W.Being → W.Liberty → Prop := fun _ _ _ => True) (chk : Prop := True) (nd : Set Unit := Set.univ)
    (aff : Set W.Being := Set.univ) : Institutions W L S F where
  holds _ _ _ := True
  free := free
  Measure := Unit
  inForce _ _ := False
  without l _ := l
  without_feasible _ _ hl _ := hl
  Office := Unit
  Act := Unit
  coercive _ := False
  checks _ _ _ := chk
  needs _ _ := nd
  power _ _ _ _ := 0
  power_nonneg _ _ _ _ := le_rfl
  power_total _ _ _ _ := by simp
  Level := Unit
  Task := Unit
  smaller _ _ := False
  scope _ := Set.univ
  affected _ := aff
  able _ _ := True
  assigned _ _ := ()
  smaller_scope _ _ h := h.elim
  smaller_irrefl _ h := h
  able_scope _ _ _ := Set.subset_univ _

noncomputable abbrev assemble (L : Type) (F : Set L) (V : Veil W) (E : Economy W L V.State)
    (I : Incentives W L V E.welfare := Incentives.passive V E.welfare)
    (N : Institutions W L V.State F := Institutions.basic) : Contract W where
  Law := L
  feasible := F
  State := V.State
  states := V.states
  mem_states := V.mem_states
  prob := V.prob
  prob_pos := V.prob_pos
  bad := V.bad
  bad_actor := V.bad_actor
  some_bad := V.some_bad
  some_good := V.some_good
  bad_possible := V.bad_possible
  chance := V.chance
  chance_pos := V.chance_pos
  standing := V.standing
  standing_split := V.standing_split
  copies_equal := V.copies_equal
  persons_equal := V.persons_equal
  animal_lower := V.animal_lower
  welfare := E.welfare
  suffering := E.suffering
  share := E.share
  good := E.good
  env := E.env
  use := E.use
  regen := E.regen
  suffering_nonneg := E.suffering_nonneg
  suffering_sentient := E.suffering_sentient
  consents := E.consents
  consents_party := E.consents_party
  welfare_eq := E.welfare_eq
  good_mono_share := E.good_mono_share
  good_mono_env := E.good_mono_env
  use_nonneg := E.use_nonneg
  env_nonneg := E.env_nonneg
  env_step := E.env_step
  regen_mono := E.regen_mono
  share_nonneg := E.share_nonneg
  budget := E.budget
  Action := I.Action
  act := I.act
  payoffIf := I.payoffIf
  malice := I.malice
  malice_nonneg := I.malice_nonneg
  malice_good := I.malice_good
  payoff_act := I.payoff_act
  selfish := I.selfish
  self_interest := I.self_interest
  mostly_selfish := I.mostly_selfish
  holds := N.holds
  free := N.free
  Measure := N.Measure
  inForce := N.inForce
  without := N.without
  without_feasible := N.without_feasible
  Office := N.Office
  Act := N.Act
  coercive := N.coercive
  checks := N.checks
  needs := N.needs
  power := N.power
  power_nonneg := N.power_nonneg
  power_total := N.power_total
  Level := N.Level
  Task := N.Task
  smaller := N.smaller
  scope := N.scope
  affected := N.affected
  able := N.able
  assigned := N.assigned
  smaller_scope := N.smaller_scope
  smaller_irrefl := N.smaller_irrefl
  able_scope := N.able_scope

end Lex.Assemble
