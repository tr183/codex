import Lex.OrdinalSuffering
import Lex.Identify

namespace Lex.SplitIdentify

open Contract MinCascade Set

section Contract

variable {W : World} {C : Contract W}

def Sustainable (C : Contract W) (t : ℝ) : Prop := ∀ l ∈ C.feasible, ∀ t', Floor C t' l → t' ≤ t

variable {a b : C.Law} {t : ℝ}

theorem ban_below_floor (hS : Sustainable C t) (hb : b ∈ C.feasible)
    (hgap : ∀ t', Floor C t' a → ∃ t'' > t', Floor C t'' b) : ¬ Floor C t a := by
  intro h
  obtain ⟨t'', ht'', hfl⟩ := hgap t h
  have := hS b hb t'' hfl
  linarith

theorem not_both_meet (hS : Sustainable C t) (hb : b ∈ C.feasible)
    (hgap : ∀ t', Floor C t' a → ∃ t'' > t', Floor C t'' b) : ¬ (Floor C t a ∧ Floor C t b) :=
  fun h => ban_below_floor hS hb hgap h.1

variable {compt : C.State → W.Being → Prop}

theorem goods_kept (hl : ∀ p x, ¬ C.free a p x → ExactLift C a p x b) (hP : ProvisionsComplete C)
    (hh : ∀ p x, ¬ C.free a p x → ∀ s, C.welfare a s p ≤ C.welfare b s p)
    (hu : ∀ᶠ T in Filter.atTop, C.value T id b < C.value T id a) (hfb : ∀ x y, C.free b x y)
    (hR : RightsTest C a ↔ RightsTest C b) (hs : negS C a = negS C b)
    (hS : Sustainable C t) (hb : b ∈ C.feasible) (hgap : ∀ t', Floor C t' a → ∃ t'' > t', Floor C t'' b) :
    (Floor C t b → OrderOfDecision C id {a, b} compt t = {b}) ∧
      (¬ Floor C t b → OrderOfDecision C id {a, b} compt t = {a, b}) := by
  have na := ban_below_floor hS hb hgap
  obtain ⟨h1, -, h3⟩ := PairModels.curb_eq_util (compt := compt) (t := t) (hl := hl) (hf := hb) (hP := hP) hh hu hfb hR hs
  exact ⟨fun h => h3 h na, fun h => h1 (iff_of_false na h)⟩

theorem strict_kept (hl : ∀ p x, ¬ C.free a p x → ExactLift C a p x b) (hP : ProvisionsComplete C)
    (hh : ∀ p x, ¬ C.free a p x → ∀ s, C.welfare a s p ≤ C.welfare b s p)
    (hu : ∀ᶠ T in Filter.atTop, C.value T id b < C.value T id a)
    (hR : RightsTest C a ↔ RightsTest C b)
    (hle : ∀ s x, C.suffering a s x ≤ C.suffering b s x) (hlt : ∃ s x, C.suffering a s x < C.suffering b s x)
    (hS : Sustainable C t) (hb : b ∈ C.feasible) (hgap : ∀ t', Floor C t' a → ∃ t'' > t', Floor C t'' b) :
    (Floor C t b → OrderOfDecision C id {a, b} compt t = {a, b}) ∧
      (¬ Floor C t b → OrderOfDecision C id {a, b} compt t = {a}) := by
  have na := ban_below_floor hS hb hgap
  obtain ⟨h1, h2⟩ := PairModels.curb_protect_util (compt := compt) (t := t) (hl := hl) (hf := hb) (hP := hP) hh hu hR hle hlt
  exact ⟨fun h => h2 h na, fun h => h1 (Or.inr h)⟩

theorem act_kept_goods {p : W.Being} {x : W.Liberty} (hx : ¬ C.free a p x) (hl : ExactLift C a p x b)
    (hf : b ∈ C.feasible) (hfb : ∀ x y, C.free b x y) (hR : RightsTest C a ↔ RightsTest C b)
    (hs : negS C a = negS C b) (hu : ∀ᶠ T in Filter.atTop, C.value T id a ≤ C.value T id b) :
    b ∈ OrderOfDecision C id {a, b} compt t := by
  obtain ⟨h1, h2⟩ := PairModels.curb_eq_free (compt := compt) (t := t) (hl := hl) (hf := hf) hx hfb hR hs hu
  by_cases hfa : Floor C t a
  · by_cases hfb' : Floor C t b
    · rw [h1 (Or.inl hfb')]; exact rfl
    · rw [h2 hfa hfb']; exact Or.inr rfl
  · rw [h1 (Or.inr hfa)]; exact rfl

theorem act_kept_strict {p : W.Being} {x : W.Liberty} (hx : ¬ C.free a p x) (hl : ExactLift C a p x b)
    (hf : b ∈ C.feasible) (hfb : ∀ x y, C.free b x y) (hle : ∀ s x, C.suffering a s x ≤ C.suffering b s x)
    (hlt : ∃ s x, C.suffering a s x < C.suffering b s x) (hnx : ¬ PrefersP C (C.welfare b) (C.welfare a))
    (hu : ∀ᶠ T in Filter.atTop, C.value T id a ≤ C.value T id b) :
    b ∈ OrderOfDecision C id {a, b} compt t := by
  rw [PairModels.curb_protect_conflict (compt := compt) (t := t) (hl := hl) (hf := hf) hx hfb hle hlt hnx hu]
  exact Or.inr rfl

end Contract

inductive Law2
  | ban
  | act
  deriving DecidableEq

abbrev Completion := Bool × Bool

inductive Fact
  | loss
  | floor
  deriving DecidableEq

instance : Fintype Fact := ⟨{Fact.loss, Fact.floor}, fun f => by cases f <;> simp⟩

def obs : Fact → Completion → Bool
  | .loss, ω => ω.1
  | .floor, ω => ω.2

def kept : Completion → Set Law2
  | (false, false) => {Law2.act}
  | (false, true) => {Law2.ban, Law2.act}
  | (true, false) => {Law2.ban, Law2.act}
  | (true, true) => {Law2.ban}

section Bridge

variable {W : World} {C : Contract W} {a b : C.Law} {t : ℝ}
  {compt : C.State → W.Being → Prop}

def name (a b : C.Law) : Law2 → C.Law
  | .ban => a
  | .act => b

theorem image_pair (a b : C.Law) : name a b '' {Law2.ban, Law2.act} = {a, b} := by
  rw [Set.image_pair]; rfl

theorem image_act (a b : C.Law) : name a b '' {Law2.act} = {b} := by rw [Set.image_singleton]; rfl

theorem image_ban (a b : C.Law) : name a b '' {Law2.ban} = {a} := by rw [Set.image_singleton]; rfl

theorem od_eq_kept (ω : Completion)
    (hl : ∀ p x, ¬ C.free a p x → ExactLift C a p x b) (hP : ProvisionsComplete C)
    (hh : ∀ p x, ¬ C.free a p x → ∀ s, C.welfare a s p ≤ C.welfare b s p)
    (hu : ∀ᶠ T in Filter.atTop, C.value T id b < C.value T id a) (hfb : ∀ x y, C.free b x y)
    (hR : RightsTest C a ↔ RightsTest C b)
    (hread : if ω.1 then (∀ s x, C.suffering a s x ≤ C.suffering b s x) ∧
        (∃ s x, C.suffering a s x < C.suffering b s x) else negS C a = negS C b)
    (hfloor : Floor C t b ↔ ω.2 = false)
    (hS : Sustainable C t) (hb : b ∈ C.feasible) (hgap : ∀ t', Floor C t' a → ∃ t'' > t', Floor C t'' b) :
    OrderOfDecision C id {a, b} compt t = name a b '' kept ω := by
  obtain ⟨l, f⟩ := ω
  cases l <;> cases f <;> simp only [ite_true, ite_false, Bool.false_eq_true] at hread hfloor
  · rw [(goods_kept hl hP hh hu hfb hR hread hS hb hgap).1 (by simpa using hfloor)]; exact (image_act a b).symm
  · rw [(goods_kept hl hP hh hu hfb hR hread hS hb hgap).2 (by simpa using hfloor)]
    exact (image_pair a b).symm
  · rw [(strict_kept hl hP hh hu hR hread.1 hread.2 hS hb hgap).1 (by simpa using hfloor)]; exact (image_pair a b).symm
  · rw [(strict_kept hl hP hh hu hR hread.1 hread.2 hS hb hgap).2 (by simpa using hfloor)]
    exact (image_ban a b).symm

end Bridge

open Identify

theorem kept_ff : kept (false, false) = {Law2.act} := rfl
theorem kept_ft : kept (false, true) = {Law2.ban, Law2.act} := rfl
theorem kept_tf : kept (true, false) = {Law2.ban, Law2.act} := rfl
theorem kept_tt : kept (true, true) = {Law2.ban} := rfl

theorem guaranteed_eq : guaranteed univ kept = ∅ := by
  ext v
  simp only [guaranteed, mem_univ, true_implies, mem_ofPred_eq, mem_empty_iff_false, iff_false]
  intro h
  cases v
  · exact absurd (h (false, false)) (by simp [kept])
  · exact absurd (h (true, true)) (by simp [kept])

theorem possible_eq : possible univ kept = univ := by
  ext v
  simp only [possible, mem_univ, true_and, mem_ofPred_eq, iff_true]
  exact ⟨(false, true), by cases v <;> simp [kept]⟩

theorem not_identified : ¬ Identified univ kept :=
  not_identified_of_pair (mem_univ (false, false)) (mem_univ (false, true)) (by
    intro h
    have : Law2.ban ∈ kept (false, false) := by rw [h]; simp [kept]
    simp [kept] at this)

theorem kept_ne_ff_ft : kept (false, false) ≠ kept (false, true) := by
  intro h; have : Law2.ban ∈ kept (false, false) := by rw [h]; simp [kept]
  simp [kept] at this

theorem kept_ne_ff_tf : kept (false, false) ≠ kept (true, false) := by
  intro h; have : Law2.ban ∈ kept (false, false) := by rw [h]; simp [kept]
  simp [kept] at this

theorem settles_kept_iff (T : Set Fact) : Settles univ obs kept T ↔ T = univ := by
  constructor
  · intro h
    have hf : Fact.floor ∈ T := by
      by_contra hn
      exact kept_ne_ff_ft (h (false, false) (mem_univ _) (false, true) (mem_univ _) fun f hfT => by
        cases f
        · rfl
        · exact absurd hfT hn)
    have hl : Fact.loss ∈ T := by
      by_contra hn
      exact kept_ne_ff_tf (h (false, false) (mem_univ _) (true, false) (mem_univ _) fun f hfT => by
        cases f
        · exact absurd hfT hn
        · rfl)
    ext f; cases f <;> simp [hf, hl]
  · rintro rfl ω₁ - ω₂ - hag
    have h1 := hag Fact.loss (mem_univ _)
    have h2 := hag Fact.floor (mem_univ _)
    simp only [obs] at h1 h2
    rw [Prod.ext h1 h2]

theorem path_needs_both (T : Set Fact)
    (h : ∀ ω : Completion, (∀ f ∈ T, obs f ω = obs f (false, false)) → kept ω = kept (false, false)) :
    Fact.loss ∈ T ∧ Fact.floor ∈ T := by
  constructor
  · by_contra hn
    exact kept_ne_ff_tf (h (true, false) fun f hf => by
      cases f
      · exact absurd hf hn
      · rfl).symm
  · by_contra hn
    exact kept_ne_ff_ft (h (false, true) fun f hf => by
      cases f
      · rfl
      · exact absurd hf hn).symm

def cost : Fact → ℕ
  | .loss => 4
  | .floor => 1

theorem minSettling_both : MinSettling (Ωk := univ) (obs := obs) (ans := kept) cost Finset.univ := by
  refine ⟨by rw [Finset.coe_univ]; exact (settles_kept_iff univ).2 rfl, fun T' hT' => ?_⟩
  have : (T' : Set Fact) = univ := (settles_kept_iff _).1 hT'
  have : T' = Finset.univ := by rw [← Finset.coe_inj, Finset.coe_univ, this]
  rw [this]

section Select

variable {Ω F V α : Type*}

def Selects (Ωk : Set Ω) (obs : F → Ω → V) (P : Ω → Set α) (T : Set F) : Prop :=
  ∃ r : Ω → α, (∀ ω ∈ Ωk, r ω ∈ P ω) ∧ ∀ ω₁ ∈ Ωk, ∀ ω₂ ∈ Ωk, (∀ f ∈ T, obs f ω₁ = obs f ω₂) → r ω₁ = r ω₂

theorem Selects.mono {Ωk : Set Ω} {obs : F → Ω → V} {P : Ω → Set α} {T T' : Set F} (hT : T ⊆ T')
    (h : Selects Ωk obs P T) : Selects Ωk obs P T' := by
  obtain ⟨r, hr, hc⟩ := h
  exact ⟨r, hr, fun ω₁ h₁ ω₂ h₂ hag => hc ω₁ h₁ ω₂ h₂ fun f hf => hag f (hT hf)⟩

theorem selects_empty_iff {Ωk : Set Ω} {obs : F → Ω → V} {P : Ω → Set α} (hne : Ωk.Nonempty) :
    Selects Ωk obs P ∅ ↔ (guaranteed Ωk P).Nonempty := by
  constructor
  · rintro ⟨r, hr, hc⟩
    obtain ⟨ω₀, h₀⟩ := hne
    exact ⟨r ω₀, fun ω hω => by rw [hc ω₀ h₀ ω hω (by simp)]; exact hr ω hω⟩
  · rintro ⟨v, hv⟩
    exact ⟨fun _ => v, hv, fun _ _ _ _ _ => rfl⟩

theorem selects_of_settles [Nonempty α] {Ωk : Set Ω} {obs : F → Ω → V} {P : Ω → Set α} {T : Set F}
    (hP : ∀ ω ∈ Ωk, (P ω).Nonempty) (h : Settles Ωk obs P T) : Selects Ωk obs P T := by
  classical
  refine ⟨fun ω => if hω : (P ω).Nonempty then hω.some else Classical.arbitrary _, ?_, ?_⟩
  · intro ω hω
    have hn := hP ω hω
    simp only [hn, ↓reduceDIte]
    exact hn.some_mem
  · intro ω₁ h₁ ω₂ h₂ hag
    simp only
    rw [h ω₁ h₁ ω₂ h₂ hag]

end Select

theorem not_selects_empty : ¬ Selects univ obs kept ∅ := by
  rw [selects_empty_iff ⟨(false, false), mem_univ _⟩, guaranteed_eq]
  exact Set.not_nonempty_empty

theorem selects_loss : Selects univ obs kept {Fact.loss} := by
  refine ⟨fun ω => if ω.1 then Law2.ban else Law2.act, ?_, ?_⟩
  · rintro ⟨l, f⟩ -
    cases l <;> cases f <;> simp [kept]
  · rintro ω₁ - ω₂ - hag
    have := hag Fact.loss rfl
    simp only [obs] at this
    simp only [this]

theorem selects_floor : Selects univ obs kept {Fact.floor} := by
  refine ⟨fun ω => if ω.2 then Law2.ban else Law2.act, ?_, ?_⟩
  · rintro ⟨l, f⟩ -
    cases l <;> cases f <;> simp [kept]
  · rintro ω₁ - ω₂ - hag
    have := hag Fact.floor rfl
    simp only [obs] at this
    simp only [this]

def claim (ω : Completion) : Prop := kept ω = if ω.2 then {Law2.ban} else {Law2.ban, Law2.act}

theorem claim_iff (ω : Completion) : claim ω ↔ ω.1 = true := by
  obtain ⟨l, f⟩ := ω
  unfold claim
  cases l <;> cases f <;> simp only [kept, ite_true, ite_false, Bool.false_eq_true, iff_false]
  · intro h; have : Law2.ban ∈ ({Law2.act} : Set Law2) := by rw [h]; simp
    simp at this
  · intro h; have : Law2.act ∈ ({Law2.ban} : Set Law2) := by rw [← h]; simp
    simp at this

theorem settles_claim_loss : Settles univ obs claim {Fact.loss} := by
  rintro ω₁ - ω₂ - hag
  have h := hag Fact.loss rfl
  simp only [obs] at h
  exact propext ((claim_iff ω₁).trans (by rw [h]; exact (claim_iff ω₂).symm))

def banPermitted (ω : Completion) : Bool := ω.1 || ω.2

theorem banPermitted_iff (ω : Completion) : Law2.ban ∈ kept ω ↔ banPermitted ω = true := by
  obtain ⟨l, f⟩ := ω
  cases l <;> cases f <;> simp [kept, banPermitted]

theorem settles_banPermitted_iff (T : Set Fact) : Settles univ obs banPermitted T ↔ T = univ := by
  constructor
  · intro h
    have hf : Fact.floor ∈ T := by
      by_contra hn
      have := h (false, false) (mem_univ _) (false, true) (mem_univ _) fun f hfT => by
        cases f
        · rfl
        · exact absurd hfT hn
      simp [banPermitted] at this
    have hl : Fact.loss ∈ T := by
      by_contra hn
      have := h (false, false) (mem_univ _) (true, false) (mem_univ _) fun f hfT => by
        cases f
        · exact absurd hfT hn
        · rfl
      simp [banPermitted] at this
    ext f; cases f <;> simp [hf, hl]
  · rintro rfl ω₁ - ω₂ - hag
    have h1 := hag Fact.loss (mem_univ _)
    have h2 := hag Fact.floor (mem_univ _)
    simp only [obs] at h1 h2
    rw [Prod.ext h1 h2]

theorem instance_numbers :
    (1 : ℝ) < 2 ∧ (1 : ℝ) * 2 < 3 * 1 ∧ ((1 : ℝ) * 10 + 3 * 9) / 4 < (1 * 8 + 3 * 10) / 4 ∧
      min (10 - 2 : ℝ) 10 = 8 ∧ min (10 : ℝ) (10 - 1) = 9 ∧ ¬ ((9 : ℝ) ≤ 8) ∧
      (1 * min (8 : ℝ) 9 + 3 * min (10 : ℝ) 9) / 4 < (1 * min (10 : ℝ) 9 + 3 * min (9 : ℝ) 9) / 4 := by
  norm_num

end Lex.SplitIdentify
