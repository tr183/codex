import Lex.Assemble
import Lex.Axioms

open Finset

namespace Lex.Existence

open Contract (JustifiedFallback JustifiedTieBreak)

section PriorityRules

variable {W : World} {C : Contract W}

theorem exists_maxFreedom (hfin : C.feasible.Finite) (hne : C.feasible.Nonempty) :
    ∃ l ∈ C.feasible, C.MaxFreedom l := by
  obtain ⟨l₀, h₀⟩ := hne
  let r : C.Law → C.Law → Prop := fun l' l =>
    (∀ c y, C.free l c y → C.free l' c y) ∧ ∃ b x, C.free l' b x ∧ ¬ C.free l b x
  have irr : ∀ l, ¬ r l l := fun l ⟨_, _, _, h, h'⟩ => h' h
  have tr : ∀ a b c, r a b → r b c → r a c := fun _ _ _ ⟨hab, _⟩ ⟨hbc, b, x, hb, hc⟩ =>
    ⟨fun c y h => hab c y (hbc c y h), b, x, hab b x hb, hc⟩
  obtain ⟨m, hm, -, hmax⟩ := exists_maximal_above r irr tr hfin h₀
  exact ⟨m, hm, fun b x hbx l' hl' hfree hkeep => absurd ⟨hkeep, b, x, hfree, hbx⟩ (hmax l' hl')⟩

theorem exists_justifiedWithin_maxFreedom (hfin : C.feasible.Finite) (hne : C.feasible.Nonempty) :
    ∃ l, C.JustifiedWithin {l | C.MaxFreedom l} l := by
  obtain ⟨l, hl, hf⟩ := exists_maxFreedom hfin hne
  exact Contract.exists_justifiedWithin_of_finite _ hfin ⟨l, hf, hl⟩

theorem protects_of_minimax {l : C.Law}
    (h : ∀ l' ∈ C.feasible, ∀ s b, C.suffering l' s b < C.suffering l s b →
      ∃ b', C.suffering l s b' < C.suffering l' s b' ∧ C.suffering l s b ≤ C.suffering l' s b') : C.Protects l :=
  fun s b l' hl' hlt => Or.inr (Or.inr (h l' hl' s b hlt))

theorem protects_of_no_suffering {l : C.Law} (h : ∀ s b, C.suffering l s b = 0) : C.Protects l :=
  fun s b l' _ hlt => absurd hlt (by rw [h]; exact not_lt.2 (C.suffering_nonneg l' s b))

theorem exists_justifiedWithin_protects_of_painless (hfin : C.feasible.Finite) {l₀ : C.Law}
    (h₀ : l₀ ∈ C.feasible) (h : ∀ s b, C.suffering l₀ s b = 0) :
    ∃ l, C.JustifiedWithin {l | C.Protects l} l :=
  Contract.exists_justifiedWithin_of_finite _ hfin ⟨l₀, protects_of_no_suffering h, h₀⟩

end PriorityRules

abbrev B := Fin 3

def kindE : B → Kind := ![.human, .ai, .human]
def substrateE : B → Substrate := ![.body, .robot, .body]
def genE : B → ℕ := ![0, 0, 1]

abbrev world : World where
  Being := B
  Entity := Unit
  kind := kindE
  substrate := substrateE
  place _ := .earth
  gen := genE
  sentient _ := True
  party _ := True
  actor _ := True
  members _ := {0}
  Right := Unit
  capable _ _ := True
  Liberty := Unit
  Lineage := B
  lineage b := b
  lives := fun b => by fin_cases b <;> simp [kindE, substrateE, Kind.Lives]
  entity_backed := fun _ => ⟨0, by simp⟩
  animal_sentient := fun _ _ => trivial
  animal_not_party := fun b hb => by fin_cases b <;> simp_all [kindE]
  earth_now := fun _ _ => rfl
  finite_upto := fun _ => Set.toFinite _
  lineage_kind := fun b b' h => by rw [show b = b' from h]
  finite_lineage := fun _ => Set.toFinite _
  lineage_single := fun _ _ h _ => h

def badE (s : Fin 2) (b : B) : Prop := (s = 0 ↔ b = 0)

structure EnvPath (L : Type) where
  env : L → ℕ → ℝ
  use : L → ℕ → ℝ
  regen : ℝ → ℝ
  env_nonneg : ∀ l n, 0 ≤ env l n
  use_ge : ∀ l n, 9 ≤ use l n
  step : ∀ l n, env l (n + 1) = regen (env l n) - use l n
  regen_mono : Monotone regen

def EnvPath.steady (L : Type) : EnvPath L where
  env _ _ := 10
  use _ _ := 10
  regen x := x + 10
  env_nonneg _ _ := by norm_num
  use_ge _ _ := by norm_num
  step _ _ := by norm_num
  regen_mono _ _ h := by simpa using h

structure Spec where
  L : Type
  F : Set L := Set.univ
  share : L → Fin 2 → B → ℝ := fun _ _ _ => 0
  share_nonneg : ∀ l s b, 0 ≤ share l s b := by intros; norm_num
  share_le : ∀ l s b, share l s b ≤ 3 := by intros; norm_num
  suffering : L → Fin 2 → B → ℝ := fun _ _ _ => 0
  suffering_nonneg : ∀ l s b, 0 ≤ suffering l s b := by intros; norm_num
  envp : EnvPath L := EnvPath.steady L
  holds : L → B → Prop := fun _ _ => True
  free : L → B → Prop := fun _ _ => True
  checks : L → Fin 2 → Fin 2 → Prop := fun _ o' o => o' ≠ o
  needs : L → Set (Fin 2) := fun _ => Set.univ
  assigned : L → Fin 2 := fun _ => 0

theorem Spec.budget_aux (σ : Spec) (l : σ.L) (s : Fin 2) (n : ℕ) (g : Finset B) :
    ∑ b ∈ g, σ.share l s b ≤ σ.envp.use l n := by
  have hg : (g.card : ℝ) ≤ 3 := by
    have := Finset.card_le_univ g
    simp at this
    exact_mod_cast this
  calc ∑ b ∈ g, σ.share l s b ≤ ∑ _b ∈ g, (3 : ℝ) := Finset.sum_le_sum fun b _ => σ.share_le l s b
    _ = 3 * g.card := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ 9 := by linarith
    _ ≤ σ.envp.use l n := σ.envp.use_ge l n

noncomputable abbrev Spec.contract (σ : Spec) : Contract world :=
  Assemble.assemble σ.L σ.F
    { State := Fin 2, states := Finset.univ, bad := badE
      some_bad := fun s => by fin_cases s
                              · exact ⟨0, by simp [badE]⟩
                              · exact ⟨1, by simp [badE]⟩
      some_good := fun s => by fin_cases s
                               · exact ⟨1, trivial, by simp [badE]⟩
                               · exact ⟨0, trivial, by simp [badE]⟩
      bad_possible := fun b _ => by
        fin_cases b
        · exact ⟨⟨0, by simp [badE]⟩, ⟨1, by simp [badE]⟩⟩
        · exact ⟨⟨1, by simp [badE]⟩, ⟨0, by simp [badE]⟩⟩
        · exact ⟨⟨1, by simp [badE]⟩, ⟨0, by simp [badE]⟩⟩
      animal_lower := fun b _ hb _ => by apply le_of_lt; fin_cases b <;> simp_all [kindE] }
    { welfare := fun l s b => σ.share l s b - σ.suffering l s b, suffering := σ.suffering, share := σ.share
      good := fun _ x _ => x, env := fun l _ _ n => σ.envp.env l n, use := fun l _ _ n => σ.envp.use l n
      regen := fun _ => σ.envp.regen, suffering_nonneg := σ.suffering_nonneg, welfare_eq := fun _ _ _ => rfl
      good_mono_share := fun _ _ _ _ h => h, use_nonneg := fun l _ _ n => le_trans (by norm_num) (σ.envp.use_ge l n)
      env_nonneg := fun l _ _ n => σ.envp.env_nonneg l n, env_step := fun l _ _ n => σ.envp.step l n
      regen_mono := fun _ => σ.envp.regen_mono, share_nonneg := σ.share_nonneg
      budget := fun l s _ n g _ => σ.budget_aux l s n g }
    (N := { holds := fun l b _ => σ.holds l b, free := fun l b _ => σ.free l b, Office := Fin 2
            coercive := fun _ => True, checks := σ.checks, needs := fun l _ => σ.needs l, Level := Fin 2
            smaller := fun j k => j < k, assigned := fun l _ => σ.assigned l
            smaller_scope := fun _ _ _ => subset_rfl, smaller_irrefl := fun j => lt_irrefl j })

namespace Spec

variable (σ : Spec)

@[simp] theorem feasible_def : σ.contract.feasible = σ.F := rfl

@[simp] theorem welfare_def (l : σ.L) (s : Fin 2) (b : B) :
    σ.contract.welfare l s b = σ.share l s b - σ.suffering l s b := rfl

@[simp] theorem suffering_def (l : σ.L) (s : Fin 2) (b : B) :
    σ.contract.suffering l s b = σ.suffering l s b := rfl

@[simp] theorem holds_def (l : σ.L) (b : B) (r : Unit) : σ.contract.holds l b r ↔ σ.holds l b := Iff.rfl

@[simp] theorem free_def (l : σ.L) (b : B) (x : Unit) : σ.contract.free l b x ↔ σ.free l b := Iff.rfl

@[simp] theorem checks_def (l : σ.L) (o' o : Fin 2) : σ.contract.checks l o' o ↔ σ.checks l o' o := Iff.rfl

@[simp] theorem needs_def (l : σ.L) (a : Unit) : σ.contract.needs l a = σ.needs l := rfl

@[simp] theorem assigned_def (l : σ.L) (t : Unit) : σ.contract.assigned l t = σ.assigned l := rfl

@[simp] theorem env_def (l : σ.L) (s : Fin 2) (p : Place) (n : ℕ) :
    σ.contract.env l s p n = σ.envp.env l n := rfl

@[simp] theorem consents_def (l : σ.L) (s : Fin 2) (b : B) : σ.contract.consents l s b ↔ False := Iff.rfl

@[simp] theorem prob_def (s : Fin 2) : σ.contract.prob s = 1 := rfl

@[simp] theorem power_def (l : σ.L) (s : Fin 2) (d : Domain) (h : B ⊕ Unit) : σ.contract.power l s d h = 0 := rfl

@[simp] theorem smaller_def (j k : Fin 2) : σ.contract.smaller j k ↔ j < k := Iff.rfl

@[simp] theorem able_def (j : Fin 2) (t : Unit) : σ.contract.able j t ↔ True := Iff.rfl

noncomputable def sum (φ : ℝ → ℝ) (l : σ.L) : ℝ :=
  ∑ s : Fin 2, ∑ b : B, φ (σ.share l s b - σ.suffering l s b)

theorem upto_eq {T : ℕ} (hT : 1 ≤ T) : world.upto T = Finset.univ := by
  ext b
  simp only [Finset.mem_univ, iff_true]
  apply (World.mem_upto world).2
  fin_cases b <;> simp [genE, hT]

theorem value_eq {T : ℕ} (hT : 1 ≤ T) (φ : ℝ → ℝ) (l : σ.L) : σ.contract.value T φ l = σ.sum φ l := by
  simp [Contract.value, upto_eq hT, sum]

variable {σ}

theorem superior_of_sum {l l' : σ.L} (hw : ∀ φ, Chooser φ → σ.sum φ l' ≤ σ.sum φ l)
    (hs : σ.sum id l' < σ.sum id l) : σ.contract.Superior l l' :=
  ⟨Filter.eventually_atTop.2 ⟨1, fun T hT φ hφ => by
      rw [σ.value_eq hT, σ.value_eq hT]; exact hw φ hφ⟩,
    id, chooser_id, Filter.eventually_atTop.2 ⟨1, fun T hT => by
      rw [σ.value_eq hT, σ.value_eq hT]; exact hs⟩⟩

theorem not_superior_of_sum {l l' : σ.L} (hw : ∀ φ, Chooser φ → σ.sum φ l ≤ σ.sum φ l') :
    ¬ σ.contract.Superior l l' := by
  rintro ⟨-, φ, hφ, hev⟩
  obtain ⟨T, hlt, hT⟩ := (hev.and (Filter.eventually_ge_atTop 1)).exists
  rw [σ.value_eq hT, σ.value_eq hT] at hlt
  exact absurd (hw φ hφ) (not_le.2 hlt)

end Spec

inductive RightLaw
  | none
  | first
  | second
  deriving DecidableEq

noncomputable abbrev σP1 : Spec where
  L := RightLaw
  share l _ b := if (l = .first ∧ b = 0) ∨ (l = .second ∧ b = 1) then 1 else 0
  share_nonneg _ _ _ := by split_ifs <;> norm_num
  share_le _ _ _ := by split_ifs <;> norm_num
  holds l b := (l = .first ∧ b = 0) ∨ (l = .second ∧ b = 1)

theorem P1_first_justified : σP1.contract.Justified .first := by
  refine ⟨Set.mem_univ _, fun l' _ => ?_⟩
  cases l'
  · exact Contract.not_superior_of_le fun s b => by fin_cases b <;> simp
  · exact Contract.superior_irrefl _
  · exact Spec.not_superior_of_sum fun φ _ => by
      simp [Spec.sum, Fin.sum_univ_three]; linarith

theorem P1_first_violates : ¬ σP1.contract.EqualRights .first := by
  intro h
  have := h () 0 1 trivial trivial
  simp at this

theorem P1_conflict :
    σP1.contract.Justified .first ∧ ¬ σP1.contract.EqualRights .first ∧
    σP1.contract.EqualRights .none ∧ ∀ l, σP1.contract.Justified l → ¬ σP1.contract.EqualRights l := by
  refine ⟨P1_first_justified, P1_first_violates, fun _ b b' _ _ => by simp, fun l hl h => ?_⟩
  cases l
  · refine hl.2 .first (Set.mem_univ _) (Contract.superior_of_paretoBetter
      ⟨fun s b => by fin_cases b <;> simp, 0, 0, by simp⟩)
  · exact P1_first_violates h
  · have := h () 0 1 trivial trivial
    simp at this

noncomputable abbrev σP3 : Spec where
  L := Bool
  share l _ _ := if l = true then 0 else 1
  share_nonneg _ _ _ := by split_ifs <;> norm_num
  share_le _ _ _ := by split_ifs <;> norm_num
  checks l o' o := l = true ∧ o' ≠ o
  needs l := if l = true then Set.univ else {0}

theorem P3_unchecked_justified : σP3.contract.Justified false := by
  refine ⟨Set.mem_univ _, fun l' _ => ?_⟩
  cases l'
  · exact Contract.superior_irrefl _
  · exact Contract.not_superior_of_le fun s b => by simp

theorem P3_checked_not_justified : ¬ σP3.contract.Justified true :=
  fun h => h.2 false (Set.mem_univ _) (Contract.superior_of_paretoBetter ⟨fun s b => by simp, 0, 0, by simp⟩)

theorem P3_unchecked_violates_a : ¬ ∀ o, ∃ o', o' ≠ o ∧ σP3.contract.checks false o' o := by
  intro h
  obtain ⟨o', -, h⟩ := h 0
  simp at h

theorem P3_unchecked_violates_b : ¬ ∀ a, σP3.contract.coercive a →
    ∃ o o', o ≠ o' ∧ o ∈ σP3.contract.needs false a ∧ o' ∈ σP3.contract.needs false a := by
  intro h
  obtain ⟨o, o', hne, ho, ho'⟩ := h () trivial
  simp at ho ho'
  exact hne (ho.trans ho'.symm)

theorem P3_checked : σP3.contract.Checked true := by
  refine ⟨fun o => ⟨if o = 0 then 1 else 0, by fin_cases o <;> simp⟩, fun _ _ => ⟨0, 1, by simp⟩, ?_⟩
  rintro d ⟨l', -, ⟨-, s, h, hlt⟩, -⟩
  simp at hlt

noncomputable abbrev σP4 : Spec where
  L := Bool
  share l _ _ := if l = true then 0 else 1
  share_nonneg _ _ _ := by split_ifs <;> norm_num
  share_le _ _ _ := by split_ifs <;> norm_num
  assigned l := if l = true then 0 else 1

theorem P4_central_justified : σP4.contract.Justified false := by
  refine ⟨Set.mem_univ _, fun l' _ => ?_⟩
  cases l'
  · exact Contract.superior_irrefl _
  · exact Contract.not_superior_of_le fun s b => by simp

theorem P4_local_not_justified : ¬ σP4.contract.Justified true :=
  fun h => h.2 false (Set.mem_univ _) (Contract.superior_of_paretoBetter ⟨fun s b => by simp, 0, 0, by simp⟩)

theorem P4_central_violates : ¬ σP4.contract.Subsidiary false := by
  intro h
  exact (h ()).2 0 (by simp) trivial

theorem P4_local : σP4.contract.Subsidiary true :=
  fun _ => ⟨trivial, fun j hj => by simp at hj⟩

noncomputable abbrev σP5 : Spec where
  L := Bool
  share l _ b := if l = false ∧ b = 0 then 2 else 0
  share_nonneg _ _ _ := by split_ifs <;> norm_num
  share_le _ _ _ := by split_ifs <;> norm_num
  suffering l _ b := if l = true then (if b = 1 then 2 else 0) else (if b = 0 then 3 else 0)
  suffering_nonneg _ _ _ := by split_ifs <;> norm_num

theorem P5_hurt_superior : σP5.contract.Superior false true := by
  apply Spec.superior_of_sum
  · intro φ hφ
    have := hφ.1 (show (-2 : ℝ) ≤ -1 by norm_num)
    simp [Spec.sum, Fin.sum_univ_three, show (2 : ℝ) - 3 = -1 by norm_num]
    linarith
  · simp [Spec.sum]
    norm_num

theorem P5_hurt_justified : σP5.contract.Justified false := by
  refine ⟨Set.mem_univ _, fun l' _ => ?_⟩
  cases l'
  · exact Contract.superior_irrefl _
  · exact Contract.superior_asymm P5_hurt_superior

theorem P5_hurt_violates : ¬ σP5.contract.Protects false := by
  intro h
  rcases h 0 0 true (Set.mem_univ _) (by simp) with hc | hw | ⟨b', -, hb'⟩
  · exact hc
  · simp [Contract.expWelfare] at hw
    norm_num at hw
  · fin_cases b' <;> norm_num at hb'

theorem P5_spare_protects : σP5.contract.Protects true := by
  intro s b l' _ hlt
  cases l'
  · refine Or.inr (Or.inr ⟨0, ?_, ?_⟩) <;> fin_cases b <;> norm_num
  · exact absurd hlt (lt_irrefl _)

noncomputable abbrev σP5u : Spec where
  L := Bool
  suffering l s b := if (l = true ∧ s = 0 ∧ b = 0) ∨ (l = false ∧ s = 1 ∧ b = 1) then 2 else 0
  suffering_nonneg _ _ _ := by split_ifs <;> norm_num

theorem P5_unsatisfiable (l : Bool) : ¬ σP5u.contract.Protects l := by
  intro h
  cases l
  · rcases h 1 1 true (Set.mem_univ _) (by simp) with hc | hw | ⟨b', -, hb'⟩
    · exact hc
    · simp [Contract.expWelfare] at hw
      norm_num at hw
    · norm_num at hb'
  · rcases h 0 0 false (Set.mem_univ _) (by simp) with hc | hw | ⟨b', -, hb'⟩
    · exact hc
    · simp [Contract.expWelfare] at hw
      norm_num at hw
    · norm_num at hb'

noncomputable abbrev σP7 : Spec where
  L := Bool
  suffering l _ b := if l = true ∧ b = 0 then 1 else 0
  suffering_nonneg _ _ _ := by split_ifs <;> norm_num
  free l b := l = true ∨ b ≠ 0

theorem P7_curtail_justified : σP7.contract.Justified false := by
  refine ⟨Set.mem_univ _, fun l' _ => ?_⟩
  cases l'
  · exact Contract.superior_irrefl _
  · exact Contract.not_superior_of_le fun s b => by fin_cases b <;> simp

theorem P7_free_not_justified : ¬ σP7.contract.Justified true :=
  fun h => h.2 false (Set.mem_univ _) (Contract.superior_of_paretoBetter
    ⟨fun s b => by fin_cases b <;> simp, 0, 0, by simp⟩)

theorem P7_curtail_violates : ¬ σP7.contract.MaxFreedom false := by
  intro h
  obtain ⟨s, b', hb', hlt⟩ := h 0 () (by simp) true (Set.mem_univ _) (by simp) (fun _ _ _ => by simp)
  fin_cases b' <;> simp at hb' hlt

theorem P7_free : σP7.contract.MaxFreedom true :=
  fun _ _ h => absurd (by simp) h

abbrev envE4 : EnvPath Bool where
  env l n := if l = true ∨ n = 0 then 10 else 9
  use l n := if l = false ∧ n = 0 then 11 else 10
  regen x := x + 10
  env_nonneg _ _ := by split_ifs <;> norm_num
  use_ge _ _ := by split_ifs <;> norm_num
  step l n := by cases l <;> cases n <;> norm_num
  regen_mono _ _ h := by simpa using h

noncomputable abbrev σE4 : Spec where
  L := Bool
  share l _ b := if l = false ∧ b = 0 then 1 else 0
  share_nonneg _ _ _ := by split_ifs <;> norm_num
  share_le _ _ _ := by split_ifs <;> norm_num
  envp := envE4

theorem E4_deplete_justified : σE4.contract.Justified false := by
  refine ⟨Set.mem_univ _, fun l' _ => ?_⟩
  cases l'
  · exact Contract.superior_irrefl _
  · exact Contract.not_superior_of_le fun s b => by fin_cases b <;> simp

theorem E4_keep_not_justified : ¬ σE4.contract.Justified true :=
  fun h => h.2 false (Set.mem_univ _) (Contract.superior_of_paretoBetter
    ⟨fun s b => by fin_cases b <;> simp, 0, 0, by simp⟩)

theorem E4_deplete_violates : ¬ σE4.contract.ProtectsEnv false := by
  intro h
  have := h 0 1
  norm_num at this

theorem E4_keep : σE4.contract.ProtectsEnv true :=
  fun _ _ => by simp

noncomputable abbrev σInf : Spec where
  L := ℕ
  share l _ b := if b = 0 then 3 - 1 / ((l : ℝ) + 1) else 0
  share_nonneg l _ _ := by
    split_ifs
    · have : 1 / ((l : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
      linarith
    · norm_num
  share_le l _ _ := by
    split_ifs
    · have : 0 ≤ 1 / ((l : ℝ) + 1) := by positivity
      linarith
    · norm_num

theorem infinite_no_justified : ¬ ∃ l, σInf.contract.Justified l := by
  rintro ⟨l, hl⟩
  have w0 : ∀ (k : ℕ) (s : Fin 2), σInf.contract.welfare k s 0 = 3 - 1 / ((k : ℝ) + 1) := fun _ _ => by simp
  have key : 3 - 1 / ((l : ℝ) + 1) < 3 - 1 / (((l + 1 : ℕ) : ℝ) + 1) := by
    have : 1 / ((l : ℝ) + 1 + 1) < 1 / ((l : ℝ) + 1) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    push_cast
    linarith
  refine hl.2 (l + 1) (Set.mem_univ _) (Contract.superior_of_paretoBetter ⟨fun s b => ?_, 0, 0, ?_⟩)
  · by_cases hb : b = 0
    · subst hb
      rw [w0, w0]
      exact key.le
    · simp [hb]
  · rw [w0, w0]
    exact key

def Conflicts {W : World} (C : Contract W) (P : C.Law → Prop) : Prop :=
  C.feasible.Finite ∧ (∃ l ∈ C.feasible, P l) ∧ ∀ l, C.Justified l → ¬ P l

theorem Conflicts.independent {W : World} {C : Contract W} {P : C.Law → Prop} (h : Conflicts C P) :
    ∃ l, C.Justified l ∧ ¬ P l := by
  obtain ⟨hfin, ⟨l₀, h₀, -⟩, hall⟩ := h
  obtain ⟨l, hl⟩ := Contract.exists_justified hfin ⟨l₀, h₀⟩
  exact ⟨l, hl, hall l hl⟩

theorem Conflicts.priority {W : World} {C : Contract W} {P : C.Law → Prop} (h : Conflicts C P) :
    ∃ l, C.JustifiedWithin {l | P l} l := by
  obtain ⟨hfin, ⟨l₀, h₀, hP⟩, -⟩ := h
  exact Contract.exists_justifiedWithin_of_finite _ hfin ⟨l₀, hP, h₀⟩

theorem RightLaw.finite_univ : (Set.univ : Set RightLaw).Finite :=
  (Set.toFinite ({.none, .first, .second} : Set RightLaw)).subset fun l _ => by cases l <;> simp

theorem conflicts :
    Conflicts σP1.contract σP1.contract.EqualRights ∧
    Conflicts σP3.contract (fun l => ∀ o, ∃ o', o' ≠ o ∧ σP3.contract.checks l o' o) ∧
    Conflicts σP3.contract (fun l => ∀ a, σP3.contract.coercive a →
      ∃ o o', o ≠ o' ∧ o ∈ σP3.contract.needs l a ∧ o' ∈ σP3.contract.needs l a) ∧
    Conflicts σP4.contract σP4.contract.Subsidiary ∧
    Conflicts σP5.contract σP5.contract.Protects ∧
    Conflicts σP7.contract σP7.contract.MaxFreedom ∧
    Conflicts σE4.contract σE4.contract.ProtectsEnv := by
  refine ⟨⟨RightLaw.finite_univ, ⟨.none, Set.mem_univ _, P1_conflict.2.2.1⟩, P1_conflict.2.2.2⟩,
    ⟨Set.toFinite _, ⟨true, Set.mem_univ _, P3_checked.1⟩, fun l hl h => ?_⟩,
    ⟨Set.toFinite _, ⟨true, Set.mem_univ _, P3_checked.2.1⟩, fun l hl h => ?_⟩,
    ⟨Set.toFinite _, ⟨true, Set.mem_univ _, P4_local⟩, fun l hl h => ?_⟩,
    ⟨Set.toFinite _, ⟨true, Set.mem_univ _, P5_spare_protects⟩, fun l hl h => ?_⟩,
    ⟨Set.toFinite _, ⟨true, Set.mem_univ _, P7_free⟩, fun l hl h => ?_⟩,
    ⟨Set.toFinite _, ⟨true, Set.mem_univ _, E4_keep⟩, fun l hl h => ?_⟩⟩
  · cases l
    · exact P3_unchecked_violates_a h
    · exact P3_checked_not_justified hl
  · cases l
    · exact P3_unchecked_violates_b h
    · exact P3_checked_not_justified hl
  · cases l
    · exact P4_central_violates h
    · exact P4_local_not_justified hl
  · cases l
    · exact P5_hurt_violates h
    · exact hl.2 false (Set.mem_univ _) P5_hurt_superior
  · cases l
    · exact P7_curtail_violates h
    · exact P7_free_not_justified hl
  · cases l
    · exact E4_deplete_violates h
    · exact E4_keep_not_justified hl

theorem independent :
    (∃ (C : Contract world) (l : C.Law), C.Justified l ∧ ¬ C.EqualRights l) ∧
    (∃ (C : Contract world) (l : C.Law), C.Justified l ∧ ¬ ∀ o, ∃ o', o' ≠ o ∧ C.checks l o' o) ∧
    (∃ (C : Contract world) (l : C.Law), C.Justified l ∧
      ¬ ∀ a, C.coercive a → ∃ o o', o ≠ o' ∧ o ∈ C.needs l a ∧ o' ∈ C.needs l a) ∧
    (∃ (C : Contract world) (l : C.Law), C.Justified l ∧ ¬ C.Subsidiary l) ∧
    (∃ (C : Contract world) (l : C.Law), C.Justified l ∧ ¬ C.Protects l) ∧
    (∃ (C : Contract world) (l : C.Law), C.Justified l ∧ ¬ C.MaxFreedom l) ∧
    (∃ (C : Contract world) (l : C.Law), C.Justified l ∧ ¬ C.ProtectsEnv l) := by
  obtain ⟨h1, h3a, h3b, h4, h5, h7, he⟩ := conflicts
  exact ⟨⟨_, h1.independent⟩, ⟨_, h3a.independent⟩, ⟨_, h3b.independent⟩, ⟨_, h4.independent⟩,
    ⟨_, h5.independent⟩, ⟨_, h7.independent⟩, ⟨_, he.independent⟩⟩

theorem P5_no_choice :
    σP5u.contract.feasible.Finite ∧ (∃ l, σP5u.contract.Justified l) ∧
    ¬ ∃ l, σP5u.contract.JustifiedWithin {l | σP5u.contract.Protects l} l := by
  have hfin : σP5u.contract.feasible.Finite := Set.toFinite _
  exact ⟨hfin, Contract.exists_justified hfin ⟨true, Set.mem_univ _⟩,
    fun ⟨l, _, hl, _⟩ => P5_unsatisfiable l hl⟩

theorem P5_maximin_prefers_hurt : σP5.sum (fun x => min x 0) true < σP5.sum (fun x => min x 0) false := by
  simp [Spec.sum, Fin.sum_univ_three]
  norm_num

theorem P1_second_justified : σP1.contract.Justified .second := by
  refine ⟨Set.mem_univ _, fun l' _ => ?_⟩
  cases l'
  · exact Contract.not_superior_of_le fun s b => by fin_cases b <;> simp
  · exact Spec.not_superior_of_sum fun φ _ => by
      simp [Spec.sum, Fin.sum_univ_three]; linarith
  · exact Contract.superior_irrefl _

theorem premises_consistent :
    σP3.contract.feasible.Finite ∧ σP3.contract.feasible.Nonempty ∧ (∃ l, σP3.contract.Justified l) ∧
    ∃ l, σP3.contract.JustifiedWithin {l | σP3.contract.Protects l} l := by
  have hfin : σP3.contract.feasible.Finite := Set.toFinite _
  exact ⟨hfin, ⟨true, Set.mem_univ _⟩, Contract.exists_justified hfin ⟨true, Set.mem_univ _⟩,
    exists_justifiedWithin_protects_of_painless hfin (Set.mem_univ true) fun _ _ => rfl⟩

end Lex.Existence
