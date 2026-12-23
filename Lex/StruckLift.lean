import Lex.Assemble
import Lex.Checks
import Lex.Inst.Restriction

open Finset Filter

namespace Lex.StruckLift

open Contract MinCascade

variable {W : World}

structure SameEffect (C : Contract W) (l l' : C.Law) : Prop where
  free : ∀ c y, C.free l c y ↔ C.free l' c y
  holds : ∀ c r, C.holds l c r ↔ C.holds l' c r
  welfare : ∀ s c, C.welfare l s c = C.welfare l' s c
  suffering : ∀ s c, C.suffering l s c = C.suffering l' s c
  power : ∀ s d h, C.power l s d h = C.power l' s d h

variable {C : Contract W} {l l' l₁ l₂ e : C.Law} {b : W.Being} {x : W.Liberty} {compt : C.State → W.Being → Prop}

theorem SameEffect.refl (l : C.Law) : SameEffect C l l :=
  ⟨fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem SameEffect.symm (h : SameEffect C l l') : SameEffect C l' l :=
  ⟨fun c y => (h.free c y).symm, fun c r => (h.holds c r).symm, fun s c => (h.welfare s c).symm,
    fun s c => (h.suffering s c).symm, fun s d k => (h.power s d k).symm⟩

theorem SameEffect.trans (h : SameEffect C l l₁) (h' : SameEffect C l₁ l₂) : SameEffect C l l₂ :=
  ⟨fun c y => (h.free c y).trans (h'.free c y), fun c r => (h.holds c r).trans (h'.holds c r),
    fun s c => (h.welfare s c).trans (h'.welfare s c), fun s c => (h.suffering s c).trans (h'.suffering s c),
    fun s d k => (h.power s d k).trans (h'.power s d k)⟩

theorem SameEffect.welfare_eq (h : SameEffect C l l') : C.welfare l = C.welfare l' :=
  funext fun s => funext fun c => h.welfare s c

variable (C) in

def LiftS (l : C.Law) (b : W.Being) (x : W.Liberty) (l' : C.Law) : Prop :=
  ∃ e, ExactLift C l b x e ∧ SameEffect C e l'

variable (C) in

def FreedomTestS (compt : C.State → W.Being → Prop) (l : C.Law) : Prop :=
  ∀ b x, ¬ C.free l b x → ∀ l' ∈ C.feasible, LiftS C l b x l' →
    ∀ᶠ T in atTop, valueP C T id (judged C compt l l' b) < C.value T id l

theorem liftS_of_exact (h : ExactLift C l b x l') : LiftS C l b x l' := ⟨l', h, .refl _⟩

theorem freedomTestS_iff_struck :
    FreedomTestS C compt l ↔ ∀ b x, ¬ C.free l b x → ∀ e, ExactLift C l b x e →
      (∃ l' ∈ C.feasible, SameEffect C e l') →
      ∀ᶠ T in atTop, valueP C T id (judged C compt l e b) < C.value T id l := by
  constructor
  · rintro h b x hx e he ⟨l', hl', hs⟩
    have := h b x hx l' hl' ⟨e, he, hs⟩
    rwa [← judged_congr C (compt := compt) (l := l) (b := b) hs.welfare_eq] at this
  · rintro h b x hx l' hl' ⟨e, he, hs⟩
    rw [← judged_congr C (compt := compt) (l := l) (b := b) hs.welfare_eq]
    exact h b x hx e he ⟨l', hl', hs⟩

theorem freedomTest_of_S (h : FreedomTestS C compt l) : FreedomTest C compt l :=
  fun b x hx l' hl' he => h b x hx l' hl' (liftS_of_exact he)

variable (C) in

def Saturated : Prop := ∀ l' ∈ C.feasible, ∀ e, SameEffect C e l' → e ∈ C.feasible

theorem freedomTestS_iff_of_saturated (h : Saturated C) : FreedomTestS C compt l ↔ FreedomTest C compt l :=
  ⟨freedomTest_of_S, fun hF => freedomTestS_iff_struck.2 fun b x hx e he ⟨l', hl', hs⟩ => hF b x hx e (h l' hl' e hs) he⟩

theorem freedomTestS_iff_of_all (h : ∀ l, l ∈ C.feasible) : FreedomTestS C compt l ↔ FreedomTest C compt l :=
  freedomTestS_iff_of_saturated fun _ _ e _ => h e

theorem freedomTestS_of_free (h : ∀ b x, C.free l b x) : FreedomTestS C compt l := fun b x hx => absurd (h b x) hx

theorem freedomTestS_of_no_lift (h : ∀ b x, ¬ C.free l b x → ∀ l' ∈ C.feasible, ¬ LiftS C l b x l') :
    FreedomTestS C compt l := fun b x hx l' hl' he => absurd he (h b x hx l' hl')

theorem LiftS.free_iff (h : LiftS C l b x l') (c : W.Being) (y : W.Liberty) (hn : ¬ (c = b ∧ y = x)) :
    C.free l' c y ↔ C.free l c y := by
  obtain ⟨e, he, hs⟩ := h
  exact (hs.free c y).symm.trans (he.free_else c y hn)

theorem LiftS.frees (h : LiftS C l b x l') : C.free l' b x := by
  obtain ⟨e, he, hs⟩ := h
  exact (hs.free b x).1 he.frees

theorem not_liftS_of_same_free (h : ∀ c y, C.free l' c y ↔ C.free l c y) (hx : ¬ C.free l b x) : ¬ LiftS C l b x l' :=
  fun hl => hx ((h b x).1 hl.frees)

theorem not_liftS_of_two {c : W.Being} {y : W.Liberty} (hne : (b, x) ≠ (c, y)) (hb : ¬ C.free l b x)
    (hc : ¬ C.free l c y) (hb' : C.free l' b x) (hc' : C.free l' c y) (d : W.Being) (z : W.Liberty) :
    ¬ LiftS C l d z l' := by
  intro h
  by_cases e₁ : b = d ∧ x = z
  · refine hc ((h.free_iff c y fun e₂ => hne ?_).1 hc')
    rw [e₁.1, e₁.2, e₂.1, e₂.2]
  · exact hb ((h.free_iff b x e₁).1 hb')

theorem passes_of_two_laws {lF : C.Law} (hF : ∀ k ∈ C.feasible, k = l ∨ k = lF) {c : W.Being} {y : W.Liberty}
    (hne : (b, x) ≠ (c, y)) (hb : ¬ C.free l b x) (hc : ¬ C.free l c y) (hb' : C.free lF b x) (hc' : C.free lF c y) :
    FreedomTestS C compt l := by
  refine freedomTestS_of_no_lift fun d z hd l' hl' => ?_
  rcases hF l' hl' with rfl | rfl
  · exact not_liftS_of_same_free (fun _ _ => Iff.rfl) hd
  · exact not_liftS_of_two hne hb hc hb' hc' d z

variable (C) in

def ProvisionsDetermine : Prop := ∀ l₁ l₂, SameProvisions C l₁ l₂ → C.welfare l₁ = C.welfare l₂

theorem LiftS.welfare_eq (hP : ProvisionsDetermine C) (h₁ : LiftS C l b x l₁) (h₂ : LiftS C l b x l₂) :
    C.welfare l₁ = C.welfare l₂ := by
  obtain ⟨e₁, he₁, hs₁⟩ := h₁
  obtain ⟨e₂, he₂, hs₂⟩ := h₂
  rw [← hs₁.welfare_eq, ← hs₂.welfare_eq]
  exact hP _ _ (he₁.same C he₂)

theorem freedomTestS_iff_of_liftS (hP : ProvisionsDetermine C) (hx : ¬ C.free l b x)
    (hcur : ∀ q y, ¬ C.free l q y → q = b ∧ y = x) (hl : LiftS C l b x l') (hf : l' ∈ C.feasible) :
    FreedomTestS C compt l ↔ ∀ᶠ T in atTop, valueP C T id (judged C compt l l' b) < C.value T id l := by
  refine ⟨fun h => h b x hx l' hf hl, fun h q y hy k _ hk => ?_⟩
  obtain ⟨rfl, rfl⟩ := hcur q y hy
  rwa [judged_congr C (compt := compt) (l := l) (b := q) (hk.welfare_eq hP hl)]

section Relist

variable (C) (L' K : Type) (π : L' → C.Law) (ρ : L' → K → Prop) (F : Set L') (wo : L' → C.Measure ⊕ K → L')

abbrev relist (hwo : ∀ l m, l ∈ F → Sum.elim (C.inForce (π l)) (ρ l) m → wo l m ∈ F) : Contract W where
  Law := L'
  feasible := F
  State := C.State
  states := C.states
  mem_states := C.mem_states
  prob := C.prob
  prob_pos := C.prob_pos
  bad := C.bad
  bad_actor := C.bad_actor
  some_bad := C.some_bad
  some_good := C.some_good
  bad_possible := C.bad_possible
  chance := C.chance
  chance_pos := C.chance_pos
  standing := C.standing
  standing_split := C.standing_split
  copies_equal := C.copies_equal
  persons_equal := C.persons_equal
  animal_lower := C.animal_lower
  welfare l := C.welfare (π l)
  suffering l := C.suffering (π l)
  share l := C.share (π l)
  good := C.good
  env l := C.env (π l)
  use l := C.use (π l)
  regen := C.regen
  suffering_nonneg l := C.suffering_nonneg (π l)
  suffering_sentient l := C.suffering_sentient (π l)
  consents l := C.consents (π l)
  consents_party l := C.consents_party (π l)
  welfare_eq l := C.welfare_eq (π l)
  good_mono_share := C.good_mono_share
  good_mono_env := C.good_mono_env
  use_nonneg l := C.use_nonneg (π l)
  env_nonneg l := C.env_nonneg (π l)
  env_step l := C.env_step (π l)
  regen_mono := C.regen_mono
  share_nonneg l := C.share_nonneg (π l)
  budget l := C.budget (π l)
  Action := C.Action
  act l := C.act (π l)
  payoffIf l := C.payoffIf (π l)
  malice l := C.malice (π l)
  malice_nonneg l := C.malice_nonneg (π l)
  malice_good l := C.malice_good (π l)
  payoff_act l := C.payoff_act (π l)
  selfish := C.selfish
  self_interest l := C.self_interest (π l)
  mostly_selfish := C.mostly_selfish
  holds l := C.holds (π l)
  free l := C.free (π l)
  Measure := C.Measure ⊕ K
  inForce l := Sum.elim (C.inForce (π l)) (ρ l)
  without := wo
  without_feasible := hwo
  Office := C.Office
  Act := C.Act
  coercive := C.coercive
  checks l := C.checks (π l)
  needs l := C.needs (π l)
  power l := C.power (π l)
  power_nonneg l := C.power_nonneg (π l)
  power_total l := C.power_total (π l)
  Level := C.Level
  Task := C.Task
  smaller := C.smaller
  scope := C.scope
  affected := C.affected
  able := C.able
  assigned l := C.assigned (π l)
  smaller_scope := C.smaller_scope
  smaller_irrefl := C.smaller_irrefl
  able_scope := C.able_scope

def Full : Prop := ∀ (l' : L') (l : C.Law), ∃ e, π e = l ∧ ρ e = ρ l'

structure Lists : Prop where
  into : ∀ l' ∈ F, π l' ∈ C.feasible
  onto : ∀ l ∈ C.feasible, ∃ l' ∈ F, π l' = l

variable {C L' K π ρ F wo} {hwo : ∀ l m, l ∈ F → Sum.elim (C.inForce (π l)) (ρ l) m → wo l m ∈ F}

theorem sameEffect_relist {a a' : L'} :
    SameEffect (relist C L' K π ρ F wo hwo) a a' ↔ SameEffect C (π a) (π a') :=
  ⟨fun h => ⟨h.free, h.holds, h.welfare, h.suffering, h.power⟩,
    fun h => ⟨h.free, h.holds, h.welfare, h.suffering, h.power⟩⟩

theorem exactLift_of_relist {a a' : L'} (h : ExactLift (relist C L' K π ρ F wo hwo) a b x a') :
    ExactLift C (π a) b x (π a') :=
  ⟨h.frees, h.free_else, h.holds_eq, h.checks_eq, h.needs_eq, h.assigned_eq, fun m => h.inForce_eq (.inl m)⟩

theorem exactLift_relist {a a' : L'} (h : ExactLift C (π a) b x (π a')) (hr : ρ a' = ρ a) :
    ExactLift (relist C L' K π ρ F wo hwo) a b x a' :=
  ⟨h.frees, h.free_else, h.holds_eq, h.checks_eq, h.needs_eq, h.assigned_eq, fun m => by
    rcases m with m | k
    · exact h.inForce_eq m
    · show ρ a' k ↔ ρ a k; rw [hr]⟩

theorem liftS_relist (hfull : Full C L' K π ρ) {a a' : L'} :
    LiftS (relist C L' K π ρ F wo hwo) a b x a' ↔ LiftS C (π a) b x (π a') := by
  constructor
  · rintro ⟨e, he, hs⟩
    exact ⟨π e, exactLift_of_relist he, sameEffect_relist.1 hs⟩
  · rintro ⟨e, he, hs⟩
    obtain ⟨e', rfl, hr⟩ := hfull a e
    exact ⟨e', exactLift_relist he hr, sameEffect_relist.2 hs⟩

theorem freedomTestS_relist (hfull : Full C L' K π ρ) (hF : Lists C L' π F) {compt : C.State → W.Being → Prop}
    (a : L') : FreedomTestS (relist C L' K π ρ F wo hwo) compt a ↔ FreedomTestS C compt (π a) := by
  constructor
  · intro h b x hx k hk hl
    obtain ⟨a', ha', rfl⟩ := hF.onto k hk
    exact h b x hx a' ha' ((liftS_relist hfull).2 hl)
  · intro h b x hx a' ha' hl
    exact h b x hx (π a') (hF.into a' ha') ((liftS_relist hfull).1 hl)

def JA (C : Contract W) (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ) : Set C.Law :=
  {l | l ∈ C.feasible ∧ ∀ l' ∈ C.feasible, ¬ SuperiorP C (A (C.welfare l')) (A (C.welfare l))}

variable {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ}

theorem justifiedA_relist (hF : Lists C L' π F) (a : L') :
    a ∈ JA (relist C L' K π ρ F wo hwo) A ↔ a ∈ F ∧ π a ∈ JA C A := by
  constructor
  · rintro ⟨ha, h⟩
    refine ⟨ha, hF.into a ha, fun k hk hs => ?_⟩
    obtain ⟨a', ha', rfl⟩ := hF.onto k hk
    exact h a' ha' hs
  · rintro ⟨ha, -, h⟩
    exact ⟨ha, fun a' ha' hs => h (π a') (hF.into a' ha') hs⟩

def Order (C : Contract W) (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ)
    (alike : W.Being → W.Being → Prop) (compt : C.State → W.Being → Prop) (t : ℝ) : Set C.Law :=
  undom [SufferingTest C A (JA C A), FreedomTestS C compt, EqualRightsAmong C alike, Floor C t] (JA C A)

theorem order_relist (hfull : Full C L' K π ρ) (hF : Lists C L' π F) {alike : W.Being → W.Being → Prop}
    {compt : C.State → W.Being → Prop} {t : ℝ} (a : L') :
    a ∈ Order (relist C L' K π ρ F wo hwo) A alike compt t ↔ a ∈ F ∧ π a ∈ Order C A alike compt t := by
  have hJ := fun a => justifiedA_relist (K := K) (ρ := ρ) (wo := wo) (hwo := hwo) (A := A) hF a
  have hS : ∀ a, SufferingTest (relist C L' K π ρ F wo hwo) A (JA (relist C L' K π ρ F wo hwo) A) a ↔
      SufferingTest C A (JA C A) (π a) := fun a => by
    constructor
    · intro h k hk hs
      obtain ⟨a', ha', rfl⟩ := hF.onto k hk.1
      exact h a' ((hJ a').2 ⟨ha', hk⟩) hs
    · intro h a' ha' hs
      exact h (π a') ((hJ a').1 ha').2 hs
  have hT := fun a => freedomTestS_relist (wo := wo) (hwo := hwo) hfull hF (compt := compt) a
  have hD : ∀ a a', Dom [SufferingTest (relist C L' K π ρ F wo hwo) A (JA (relist C L' K π ρ F wo hwo) A),
      FreedomTestS (relist C L' K π ρ F wo hwo) compt, EqualRightsAmong (relist C L' K π ρ F wo hwo) alike,
      Floor (relist C L' K π ρ F wo hwo) t] a a' ↔
      Dom [SufferingTest C A (JA C A), FreedomTestS C compt, EqualRightsAmong C alike, Floor C t] (π a) (π a') :=
    fun a a' => by
      have h3 : ∀ a, EqualRightsAmong (relist C L' K π ρ F wo hwo) alike a ↔ EqualRightsAmong C alike (π a) :=
        fun _ => Iff.rfl
      have h4 : ∀ a, Floor (relist C L' K π ρ F wo hwo) t a ↔ Floor C t (π a) := fun _ => Iff.rfl
      simp only [Dom, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, exists_eq_or_imp,
        exists_eq_left, hS, hT, h3, h4]
  constructor
  · rintro ⟨ha, h⟩
    obtain ⟨haF, haJ⟩ := (hJ a).1 ha
    refine ⟨haF, haJ, fun k hk hd => ?_⟩
    obtain ⟨a', ha', rfl⟩ := hF.onto k hk.1
    exact h a' ((hJ a').2 ⟨ha', hk⟩) ((hD _ _).2 hd)
  · rintro ⟨haF, haJ, h⟩
    exact ⟨(hJ a).2 ⟨haF, haJ⟩, fun a' ha' hd => h (π a') ((hJ a').1 ha').2 ((hD _ _).1 hd)⟩

end Relist

open Lex.Checks.TwoOffices (world kindT)
open Lex.Inst.Restriction.UnequalModel (badU)

noncomputable abbrev mk {L : Type} (F : Set L) (w : L → Fin 5 → ℝ) (fr : L → Fin 5 → Prop) (inF : L → Prop)
    (wo : L → L) (hwo : ∀ l ∈ F, inF l → wo l ∈ F) : Contract world :=
  Assemble.assemble L F
    { State := Fin 3, states := Finset.univ, bad := badU
      some_bad := fun s => ⟨if s = 0 then 0 else 1, by fin_cases s <;> decide⟩
      some_good := fun s => ⟨if s = 0 then 1 else 0, trivial, by fin_cases s <;> decide⟩
      bad_possible := fun b _ => by fin_cases b <;> decide
      animal_lower := fun b _ hb _ => by fin_cases b <;> simp [kindT] at hb }
    (Assemble.Economy.table (fun l _ b => w l b) fun _ _ _ h => absurd trivial h)
    (N := { free := fun l b _ => fr l b, inForce := fun l _ => inF l, without := fun l _ => wo l
            without_feasible := fun l _ hl h => hwo l hl h })

theorem valueP_mk {L : Type} {F : Set L} {w : L → Fin 5 → ℝ} {fr : L → Fin 5 → Prop} {inF : L → Prop} {wo : L → L}
    {hwo : ∀ l ∈ F, inF l → wo l ∈ F} (T : ℕ) (v : Fin 3 → Fin 5 → ℝ) :
    valueP (mk F w fr inF wo hwo) T id v = ∑ s : Fin 3, ∑ b : Fin 5, v s b := by
  unfold Contract.valueP
  rw [Checks.TwoOffices.upto_eq T]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ => by
    show (1 : ℝ) * 1 * id _ = _
    rw [one_mul, one_mul, id]

namespace Twice

def w (l : Bool) (b : Fin 5) : ℝ := if (l = true ∧ b = 0) ∨ (l = false ∧ b = 1) then 1 else 0

noncomputable abbrev once : Contract world :=
  mk Set.univ w (fun l b => b = 0 → l = true) (fun _ => False) id fun _ _ h => h.elim

def FT : Set (Bool × Bool) := {l | l.2 = !l.1}

noncomputable abbrev twice : Contract world :=
  relist once (Bool × Bool) Unit Prod.fst (fun l _ => l.2 = true) FT (fun _ _ => (true, false)) fun _ _ _ _ => rfl

theorem lift : ExactLift once false (0 : Fin 5) () true :=
  ⟨fun _ => rfl, fun _ _ hn => iff_of_true (fun h => absurd ⟨h, rfl⟩ hn) fun h => absurd ⟨h, rfl⟩ hn, fun _ _ => Iff.rfl,
    fun _ _ => Iff.rfl, fun _ => rfl, fun _ => rfl, fun _ => Iff.rfl⟩

theorem curtails : ¬ once.free false (0 : Fin 5) () := fun h => absurd (h rfl) (by decide)

theorem full : Full once (Bool × Bool) Unit Prod.fst (fun l _ => l.2 = true) := fun l' l => ⟨(l, l'.2), rfl, rfl⟩

theorem lists : Lists once (Bool × Bool) Prod.fst FT :=
  ⟨fun _ _ => Set.mem_univ _, fun l _ => ⟨(l, !l), rfl, rfl⟩⟩

theorem once_fails (compt : Fin 3 → Fin 5 → Prop) : ¬ FreedomTest once compt false := by
  intro h
  have h1 := (h (0 : Fin 5) () curtails true (Set.mem_univ _) lift).exists
  obtain ⟨T, hT⟩ := h1
  have e : judged once compt false true (0 : Fin 5) = once.welfare true := by
    funext s c
    unfold judged
    split_ifs with hc
    · rw [hc.1]
      show max (w true 0) (w false 0) = w true 0
      simp [w]
    · rfl
  rw [e, show once.value T id false = valueP once T id (once.welfare false) from rfl, valueP_mk, valueP_mk] at hT
  have ht : ∀ l : Bool, ∑ s : Fin 3, ∑ b : Fin 5, once.welfare l s b = 3 := fun l => by
    show ∑ s : Fin 3, ∑ b : Fin 5, w l b = 3
    cases l <;> simp [w]
  rw [ht, ht] at hT
  exact lt_irrefl _ hT

theorem old_test_turns_on_the_entry (compt : Fin 3 → Fin 5 → Prop) :
    ¬ FreedomTest once compt false ∧ FreedomTest twice compt (false, true) ∧
      ¬ FreedomTestS once compt false ∧ ¬ FreedomTestS twice compt (false, true) := by
  have h1 := once_fails compt
  have h2 : ¬ FreedomTestS once compt false := fun h => h1 (freedomTest_of_S h)
  refine ⟨h1, ?_, h2, fun h => h2 ((freedomTestS_relist full lists (compt := compt) (false, true)).1 h)⟩
  rintro b x hx ⟨u, v⟩ hl he
  have hv : v = true := (he.inForce_eq (.inr ())).2 rfl
  have hu : u = false := by
    have : v = !u := hl
    rw [hv] at this
    cases u
    · rfl
    · exact absurd this (by decide)
  subst hu
  exact absurd he.frees hx

end Twice

namespace Bundle

variable (C) in

def Echo (m : C.Measure) : Prop :=
  ∀ k ∈ C.feasible, ∀ k' ∈ C.feasible, (∀ c y, C.free k c y ↔ C.free k' c y) → (C.inForce k m ↔ C.inForce k' m)

variable (C) in

def LiftEcho (l : C.Law) (b : W.Being) (x : W.Liberty) (l' : C.Law) : Prop :=
  C.free l' b x ∧ (∀ c y, ¬ (c = b ∧ y = x) → (C.free l' c y ↔ C.free l c y)) ∧ (∀ c r, C.holds l' c r ↔ C.holds l c r) ∧
    ∀ m, ¬ Echo C m → (C.inForce l' m ↔ C.inForce l m)

def w (l : Bool × Bool) (b : Fin 5) : ℝ := if l.1 = true ∧ b = 0 then 1 else if l.2 = true ∧ b = 2 then -2 else 0

def two : Set (Bool × Bool) := {l | l.2 = !l.1}

noncomputable abbrev bun (F : Set (Bool × Bool)) (hF : (true, false) ∈ F) : Contract world :=
  mk F w (fun l b => b = 0 → l.1 = true) (fun l => l.2 = true) (fun _ => (true, false)) fun _ _ _ => hF

theorem echo_turns_on_the_menu :
    LiftEcho (bun two rfl) (false, true) (0 : Fin 5) () (true, false) ∧
      ¬ LiftEcho (bun Set.univ trivial) (false, true) (0 : Fin 5) () (true, false) ∧
      ∀ F hF, ¬ LiftS (bun F hF) (false, true) (0 : Fin 5) () (true, false) := by
  refine ⟨⟨fun _ => rfl, fun c _ hn => iff_of_true (fun h => absurd ⟨h, rfl⟩ hn) fun h => absurd ⟨h, rfl⟩ hn,
    fun _ _ => Iff.rfl, fun m hm => absurd ?_ hm⟩, fun h => ?_, fun F hF => ?_⟩
  · rintro ⟨a, a'⟩ hk ⟨c, c'⟩ hk' hfr
    have e1 : a' = !a := hk
    have e2 : c' = !c := hk'
    have e3 : a = true ↔ c = true := by
      have := hfr (0 : Fin 5) ()
      exact ⟨fun ha => this.1 (fun _ => ha) rfl, fun hc => this.2 (fun _ => hc) rfl⟩
    show a' = true ↔ c' = true
    subst e1 e2
    cases a <;> cases c <;> simp_all
  · have hne : ¬ Echo (bun Set.univ trivial) () := fun he => by
      have := (he (true, true) trivial (true, false) trivial fun _ _ => Iff.rfl).1 rfl
      exact absurd (show false = true from this) (by decide)
    exact absurd (show false = true from (h.2.2.2 () hne).2 rfl) (by decide)
  · rintro ⟨⟨u, v⟩, he, hs⟩
    have hv : v = true := (he.inForce_eq ()).2 rfl
    have hw : w (u, v) 2 = w (true, false) 2 := hs.welfare (0 : Fin 3) (2 : Fin 5)
    subst hv
    have h1 : w (u, true) 2 = -2 := by
      unfold w
      rw [ite_eq_right (fun h => absurd h.2 (by decide)), ite_eq_left ⟨rfl, rfl⟩]
    have h2 : w (true, false) 2 = 0 := by
      unfold w
      rw [ite_eq_right (fun h => absurd h.2 (by decide)), ite_eq_right (fun h => absurd h.1 (by decide))]
    rw [h1, h2] at hw
    norm_num at hw

end Bundle

end Lex.StruckLift
