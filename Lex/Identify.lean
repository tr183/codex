import Lex.Discover
import Lex.Admission

open Set

namespace Lex

namespace Identify

section Sets

variable {Ω β : Type*}

def guaranteed (Ωk : Set Ω) (S : Ω → Set β) : Set β := {v | ∀ ω ∈ Ωk, v ∈ S ω}

def possible (Ωk : Set Ω) (S : Ω → Set β) : Set β := {v | ∃ ω ∈ Ωk, v ∈ S ω}

def gap (Ωk : Set Ω) (S : Ω → Set β) : Set β := possible Ωk S \ guaranteed Ωk S

def Identified (Ωk : Set Ω) (S : Ω → Set β) : Prop := ∀ ω₁ ∈ Ωk, ∀ ω₂ ∈ Ωk, S ω₁ = S ω₂

variable {Ωk Ω' : Set Ω} {S : Ω → Set β}

theorem guaranteed_subset_possible (h : Ωk.Nonempty) : guaranteed Ωk S ⊆ possible Ωk S := by
  obtain ⟨ω, hω⟩ := h
  exact fun v hv => ⟨ω, hω, hv ω hω⟩

theorem guaranteed_subset (hω : ω ∈ Ωk) : guaranteed Ωk S ⊆ S ω := fun _ hv => hv ω hω

theorem subset_possible (hω : ω ∈ Ωk) : S ω ⊆ possible Ωk S := fun _ hv => ⟨ω, hω, hv⟩

theorem mem_gap_iff {v : β} :
    v ∈ gap Ωk S ↔ ∃ ω₁ ∈ Ωk, ∃ ω₂ ∈ Ωk, v ∈ S ω₁ ∧ v ∉ S ω₂ := by
  unfold gap guaranteed possible
  simp only [mem_sdiff, mem_ofPred_eq, not_forall, exists_prop]
  constructor
  · rintro ⟨⟨ω₁, h₁, hv₁⟩, ω₂, h₂, hv₂⟩
    exact ⟨ω₁, h₁, ω₂, h₂, hv₁, hv₂⟩
  · rintro ⟨ω₁, h₁, ω₂, h₂, hv₁, hv₂⟩
    exact ⟨⟨ω₁, h₁, hv₁⟩, ω₂, h₂, hv₂⟩

theorem mem_gap_of_pair {v : β} {ω₁ ω₂ : Ω} (h₁ : ω₁ ∈ Ωk) (h₂ : ω₂ ∈ Ωk) (hv₁ : v ∈ S ω₁) (hv₂ : v ∉ S ω₂) :
    v ∈ gap Ωk S :=
  mem_gap_iff.2 ⟨ω₁, h₁, ω₂, h₂, hv₁, hv₂⟩

theorem not_identified_of_pair {ω₁ ω₂ : Ω} (h₁ : ω₁ ∈ Ωk) (h₂ : ω₂ ∈ Ωk) (h : S ω₁ ≠ S ω₂) :
    ¬ Identified Ωk S :=
  fun hI => h (hI ω₁ h₁ ω₂ h₂)

theorem identified_iff_gap_empty : Identified Ωk S ↔ gap Ωk S = ∅ := by
  constructor
  · intro hI
    ext v
    simp only [mem_empty_iff_false, iff_false]
    intro hv
    obtain ⟨ω₁, h₁, ω₂, h₂, hv₁, hv₂⟩ := mem_gap_iff.1 hv
    exact hv₂ (hI ω₁ h₁ ω₂ h₂ ▸ hv₁)
  · intro hG ω₁ h₁ ω₂ h₂
    ext v
    constructor
    · intro hv
      by_contra hv'
      have := mem_gap_of_pair h₁ h₂ hv hv'
      rw [hG] at this
      exact this
    · intro hv
      by_contra hv'
      have := mem_gap_of_pair h₂ h₁ hv hv'
      rw [hG] at this
      exact this

theorem identified_iff_guaranteed_eq_possible (hne : Ωk.Nonempty) :
    Identified Ωk S ↔ guaranteed Ωk S = possible Ωk S := by
  rw [identified_iff_gap_empty]
  unfold gap
  constructor
  · intro hG
    apply Subset.antisymm (guaranteed_subset_possible hne)
    intro v hv
    by_contra hv'
    have : v ∈ possible Ωk S \ guaranteed Ωk S := ⟨hv, hv'⟩
    rw [hG] at this
    exact this
  · intro h
    rw [h, sdiff_self]

theorem Identified.eq_guaranteed (hI : Identified Ωk S) (hω : ω ∈ Ωk) : S ω = guaranteed Ωk S := by
  apply Subset.antisymm _ (guaranteed_subset hω)
  intro v hv ω' hω'
  exact hI ω hω ω' hω' ▸ hv

theorem guaranteed_anti (h : Ωk ⊆ Ω') : guaranteed Ω' S ⊆ guaranteed Ωk S :=
  fun _ hv ω hω => hv ω (h hω)

theorem possible_mono (h : Ωk ⊆ Ω') : possible Ωk S ⊆ possible Ω' S :=
  fun _ ⟨ω, hω, hv⟩ => ⟨ω, h hω, hv⟩

theorem Identified.mono (h : Ωk ⊆ Ω') (hI : Identified Ω' S) : Identified Ωk S :=
  fun ω₁ h₁ ω₂ h₂ => hI ω₁ (h h₁) ω₂ (h h₂)

theorem guaranteed_univ_eq_commonPerm {α : Type*} (P : Ω → Set α) (π : α → β) :
    guaranteed univ (fun ω => π '' P ω) = Discover.commonPerm P π := by
  ext v; simp [guaranteed, Discover.commonPerm]

theorem possible_univ_eq_possiblePerm {α : Type*} (P : Ω → Set α) (π : α → β) :
    possible univ (fun ω => π '' P ω) = Discover.possiblePerm P π := by
  ext v; simp [possible, Discover.possiblePerm]

end Sets

section Claims

variable {Ω β : Type*} {Ωk : Set Ω} {S : Ω → Set β}

theorem required_all_iff {Q : Set β} : (∀ ω ∈ Ωk, S ω ⊆ Q) ↔ possible Ωk S ⊆ Q := by
  constructor
  · rintro h v ⟨ω, hω, hv⟩; exact h ω hω hv
  · intro h ω hω; exact (subset_possible hω).trans h

theorem prohibited_all_iff {Q : Set β} : (∀ ω ∈ Ωk, Disjoint (S ω) Q) ↔ Disjoint (possible Ωk S) Q := by
  constructor
  · intro h
    rw [Set.disjoint_left]
    rintro v ⟨ω, hω, hv⟩ hq
    exact Set.disjoint_left.1 (h ω hω) hv hq
  · intro h ω hω
    exact h.mono_left (subset_possible hω)

theorem permittedValue_all_iff {v : β} : (∀ ω ∈ Ωk, v ∈ S ω) ↔ v ∈ guaranteed Ωk S := Iff.rfl

theorem exactRange_all_iff {R : Set β} :
    (∀ ω ∈ Ωk, S ω = R) ↔ possible Ωk S ⊆ R ∧ R ⊆ guaranteed Ωk S := by
  constructor
  · intro h
    refine ⟨?_, fun v hv ω hω => (h ω hω).symm ▸ hv⟩
    rintro v ⟨ω, hω, hv⟩
    exact h ω hω ▸ hv
  · rintro ⟨hU, hL⟩ ω hω
    exact Subset.antisymm ((subset_possible hω).trans hU) (hL.trans (guaranteed_subset hω))

theorem all_of_empty (h : Ωk = ∅) (C : Set β → Prop) : ∀ ω ∈ Ωk, C (S ω) := by
  intro ω hω; rw [h] at hω; exact absurd hω (by simp)

def PermittedEach (Ωk : Set Ω) (S : Ω → Set β) (Q : Set β) : Prop := ∀ ω ∈ Ωk, (S ω ∩ Q).Nonempty

def PermittedCommon (Ωk : Set Ω) (S : Ω → Set β) (Q : Set β) : Prop := (guaranteed Ωk S ∩ Q).Nonempty

theorem permittedEach_of_common {Q : Set β} (h : PermittedCommon Ωk S Q) : PermittedEach Ωk S Q := by
  obtain ⟨v, hv, hq⟩ := h
  exact fun ω hω => ⟨v, hv ω hω, hq⟩

theorem permittedCommon_iff_each_of_identified {Q : Set β} (hI : Identified Ωk S) (hne : Ωk.Nonempty) :
    PermittedCommon Ωk S Q ↔ PermittedEach Ωk S Q := by
  refine ⟨permittedEach_of_common, fun h => ?_⟩
  obtain ⟨ω, hω⟩ := hne
  obtain ⟨v, hv, hq⟩ := h ω hω
  exact ⟨v, hI.eq_guaranteed hω ▸ hv, hq⟩

theorem each_not_common :
    PermittedEach (univ : Set Bool) (fun ω => {ω}) univ ∧
      ¬ PermittedCommon (univ : Set Bool) (fun ω => {ω}) univ := by
  refine ⟨fun ω _ => ⟨ω, rfl, trivial⟩, ?_⟩
  rintro ⟨v, hv, -⟩
  have h1 : v ∈ ({true} : Set Bool) := hv true trivial
  have h2 : v ∈ ({false} : Set Bool) := hv false trivial
  rw [mem_singleton_iff] at h1 h2
  exact absurd (h1.symm.trans h2) (by decide)

end Claims

section Facts

variable {Ω F V A : Type*} (Ωk : Set Ω) (obs : F → Ω → V) (ans : Ω → A)

def differ (ω₁ ω₂ : Ω) : Set F := {f | obs f ω₁ ≠ obs f ω₂}

def Settles (T : Set F) : Prop :=
  ∀ ω₁ ∈ Ωk, ∀ ω₂ ∈ Ωk, (∀ f ∈ T, obs f ω₁ = obs f ω₂) → ans ω₁ = ans ω₂

def Hits (T : Set F) : Prop :=
  ∀ ω₁ ∈ Ωk, ∀ ω₂ ∈ Ωk, ans ω₁ ≠ ans ω₂ → (T ∩ differ obs ω₁ ω₂).Nonempty

variable {Ωk obs ans}

theorem settles_iff_no_twin {T : Set F} :
    Settles Ωk obs ans T ↔
      ¬ ∃ ω₁ ∈ Ωk, ∃ ω₂ ∈ Ωk, (∀ f ∈ T, obs f ω₁ = obs f ω₂) ∧ ans ω₁ ≠ ans ω₂ := by
  unfold Settles
  constructor
  · rintro h ⟨ω₁, h₁, ω₂, h₂, hag, hne⟩
    exact hne (h ω₁ h₁ ω₂ h₂ hag)
  · intro h ω₁ h₁ ω₂ h₂ hag
    by_contra hne
    exact h ⟨ω₁, h₁, ω₂, h₂, hag, hne⟩

theorem settles_iff_hits {T : Set F} : Settles Ωk obs ans T ↔ Hits Ωk obs ans T := by
  unfold Settles Hits differ
  constructor
  · intro h ω₁ h₁ ω₂ h₂ hne
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    apply hne (h ω₁ h₁ ω₂ h₂ fun f hf => ?_)
    by_contra hf'
    have : f ∈ T ∩ {f | obs f ω₁ ≠ obs f ω₂} := ⟨hf, hf'⟩
    rw [hemp] at this
    exact this
  · intro h ω₁ h₁ ω₂ h₂ hag
    by_contra hne
    obtain ⟨f, hf, hf'⟩ := h ω₁ h₁ ω₂ h₂ hne
    exact hf' (hag f hf)

theorem not_settles_of_missed {T : Set F} {ω₁ ω₂ : Ω} (h₁ : ω₁ ∈ Ωk) (h₂ : ω₂ ∈ Ωk) (hne : ans ω₁ ≠ ans ω₂)
    (hmiss : T ∩ differ obs ω₁ ω₂ = ∅) : ¬ Settles Ωk obs ans T := by
  rw [settles_iff_hits]
  intro h
  have := h ω₁ h₁ ω₂ h₂ hne
  rw [hmiss] at this
  exact Set.not_nonempty_empty this

theorem no_settling_of_indistinct {ω₁ ω₂ : Ω} (h₁ : ω₁ ∈ Ωk) (h₂ : ω₂ ∈ Ωk) (hne : ans ω₁ ≠ ans ω₂)
    (hind : differ obs ω₁ ω₂ = ∅) (T : Set F) : ¬ Settles Ωk obs ans T :=
  not_settles_of_missed h₁ h₂ hne (by rw [hind, Set.inter_empty])

theorem Settles.mono {T T' : Set F} (hT : T ⊆ T') (h : Settles Ωk obs ans T) : Settles Ωk obs ans T' :=
  fun ω₁ h₁ ω₂ h₂ hag => h ω₁ h₁ ω₂ h₂ fun f hf => hag f (hT hf)

theorem settles_empty_iff : Settles Ωk obs ans ∅ ↔ ∀ ω₁ ∈ Ωk, ∀ ω₂ ∈ Ωk, ans ω₁ = ans ω₂ := by
  unfold Settles; simp

theorem identified_iff_settles_empty {β : Type*} {S : Ω → Set β} :
    Identified Ωk S ↔ Settles Ωk obs S ∅ := settles_empty_iff.symm

def MinSettling (c : F → ℕ) (T : Finset F) : Prop :=
  Settles Ωk obs ans ↑T ∧ ∀ T' : Finset F, Settles Ωk obs ans ↑T' → ∑ f ∈ T, c f ≤ ∑ f ∈ T', c f

def MinHitting (c : F → ℕ) (T : Finset F) : Prop :=
  Hits Ωk obs ans ↑T ∧ ∀ T' : Finset F, Hits Ωk obs ans ↑T' → ∑ f ∈ T, c f ≤ ∑ f ∈ T', c f

theorem minSettling_iff_minHitting (c : F → ℕ) (T : Finset F) :
    MinSettling (Ωk := Ωk) (obs := obs) (ans := ans) c T ↔ MinHitting (Ωk := Ωk) (obs := obs) (ans := ans) c T := by
  unfold MinSettling MinHitting
  simp only [settles_iff_hits]

theorem exists_minSettling [Fintype F] (c : F → ℕ) (h : Settles Ωk obs ans univ) :
    ∃ T, MinSettling (Ωk := Ωk) (obs := obs) (ans := ans) c T := by
  classical
  let good : Finset (Finset F) := Finset.univ.filter (fun T : Finset F => Settles Ωk obs ans (T : Set F))
  have hne : good.Nonempty := ⟨Finset.univ, Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [Finset.coe_univ]; exact h⟩⟩
  obtain ⟨T, hT, hmin⟩ := good.exists_min_image (fun T => ∑ f ∈ T, c f) hne
  refine ⟨T, (Finset.mem_filter.1 hT).2, fun T' hT' => hmin T' ?_⟩
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hT'⟩

def consistent (o : F → Ω → V) (Adm : Set Ω) (K : F → Option V) : Set Ω :=
  {ω | ω ∈ Adm ∧ ∀ f v, K f = some v → o f ω = v}

open Classical in

noncomputable def extend (o : F → Ω → V) (K : F → Option V) (T : Set F) (ω : Ω) : F → Option V :=
  fun f => if f ∈ T then some (o f ω) else K f

theorem consistent_extend {Adm : Set Ω} {K : F → Option V} {T : Set F} {ω : Ω}
    (hω : ω ∈ consistent obs Adm K) :
    consistent obs Adm (extend obs K T ω) = {ω' | ω' ∈ consistent obs Adm K ∧ ∀ f ∈ T, obs f ω' = obs f ω} := by
  classical
  ext ω'
  simp only [consistent, extend, mem_ofPred_eq]
  constructor
  · rintro ⟨hA, hK⟩
    refine ⟨⟨hA, fun f v hf => ?_⟩, fun f hf => hK f _ (by simp [hf])⟩
    by_cases hfT : f ∈ T
    · have h1 := hK f (obs f ω) (by simp [hfT])
      rw [h1]; exact hω.2 f v hf
    · exact hK f v (by simp [hfT, hf])
  · rintro ⟨⟨hA, hK⟩, hT⟩
    refine ⟨hA, fun f v hf => ?_⟩
    by_cases hfT : f ∈ T
    · simp only [hfT, ite_true, Option.some.injEq] at hf
      rw [← hf]; exact hT f hfT
    · simp only [hfT, ite_false] at hf
      exact hK f v hf

theorem settles_iff_record {Adm : Set Ω} {K : F → Option V} {T : Set F} :
    Settles (consistent obs Adm K) obs ans T ↔
      ∀ ω ∈ consistent obs Adm K, ∀ ω₁ ∈ consistent obs Adm (extend obs K T ω),
        ∀ ω₂ ∈ consistent obs Adm (extend obs K T ω), ans ω₁ = ans ω₂ := by
  constructor
  · intro h ω hω ω₁ h₁ ω₂ h₂
    rw [consistent_extend hω] at h₁ h₂
    exact h ω₁ h₁.1 ω₂ h₂.1 fun f hf => (h₁.2 f hf).trans (h₂.2 f hf).symm
  · intro h ω₁ h₁ ω₂ h₂ hag
    apply h ω₁ h₁ ω₁ _ ω₂ _
    · rw [consistent_extend h₁]; exact ⟨h₁, fun _ _ => rfl⟩
    · rw [consistent_extend h₁]; exact ⟨h₂, fun f hf => (hag f hf).symm⟩

end Facts

section Robust

variable {M Φ α : Type*}

def RBeats (AM : Set M) (Φs : Set Φ) (u : M → Φ → α → ℝ) (a b : α) : Prop :=
  (∀ m ∈ AM, ∀ φ ∈ Φs, u m φ b ≤ u m φ a) ∧ ∃ m ∈ AM, ∃ φ ∈ Φs, u m φ b < u m φ a

def ModelBeats (Φs : Set Φ) (u : M → Φ → α → ℝ) (m : M) (a b : α) : Prop :=
  (∀ φ ∈ Φs, u m φ b ≤ u m φ a) ∧ ∃ φ ∈ Φs, u m φ b < u m φ a

variable {AM : Set M} {Φs : Set Φ} {u : M → Φ → α → ℝ}

theorem rbeats_iff_admission {Θ : Type*} {A : Set Θ} {v : α → Θ → (ℝ → ℝ) → ℝ} {a b : α} :
    RBeats A {φ | Chooser φ} (fun θ φ l => v l θ φ) a b ↔ Admission.Beats A (v a) (v b) := by
  unfold RBeats Admission.Beats Admission.WeakOn Admission.StrictSome
  simp only [mem_ofPred_eq]

theorem rbeats_irrefl (a : α) : ¬ RBeats AM Φs u a a := by
  rintro ⟨-, m, -, φ, -, h⟩; exact lt_irrefl _ h

theorem rbeats_trans {a b c : α} (hab : RBeats AM Φs u a b) (hbc : RBeats AM Φs u b c) :
    RBeats AM Φs u a c := by
  obtain ⟨hw₁, m, hm, φ, hφ, hs⟩ := hab
  obtain ⟨hw₂, -⟩ := hbc
  exact ⟨fun m hm φ hφ => (hw₂ m hm φ hφ).trans (hw₁ m hm φ hφ),
    m, hm, φ, hφ, lt_of_le_of_lt (hw₂ m hm φ hφ) hs⟩

theorem exists_modelBeats_of_rbeats {a b : α} (h : RBeats AM Φs u a b) : ∃ m ∈ AM, ModelBeats Φs u m a b := by
  obtain ⟨hw, m, hm, φ, hφ, hs⟩ := h
  exact ⟨m, hm, fun φ hφ => hw m hm φ hφ, φ, hφ, hs⟩

open Classical in

theorem perModel_inter_subset_robust {Menu : Finset α} {x : α} (hx : x ∈ Menu)
    (h : ∀ m ∈ AM, x ∈ Discover.survivors (ModelBeats Φs u m) Menu) :
    x ∈ Discover.survivors (RBeats AM Φs u) Menu := by
  rw [Discover.mem_survivors]
  refine ⟨hx, fun y hy hyx => ?_⟩
  obtain ⟨m, hm, hmb⟩ := exists_modelBeats_of_rbeats hyx
  exact (Discover.mem_survivors.1 (h m hm)).2 y hy hmb

noncomputable def splitValue : Bool → Unit → Bool → ℝ := fun m _ l => if l = m then 1 else 0

theorem not_rbeats_split {a b : Bool} (hab : a ≠ b) :
    ¬ RBeats (univ : Set Bool) (univ : Set Unit) splitValue a b := by
  rintro ⟨hw, -⟩
  have := hw b trivial () trivial
  simp only [splitValue, hab, ite_true, ite_false] at this
  norm_num at this

theorem modelBeats_split (m : Bool) : ModelBeats (univ : Set Unit) splitValue m m (!m) := by
  refine ⟨fun _ _ => ?_, (), trivial, ?_⟩ <;> cases m <;> simp [splitValue]

open Classical in

theorem robust_keeps_split :
    Discover.survivors (RBeats (univ : Set Bool) (univ : Set Unit) splitValue) (Finset.univ : Finset Bool) =
        Finset.univ ∧
      ∀ l : Bool, ∃ m : Bool,
        l ∉ Discover.survivors (ModelBeats (univ : Set Unit) splitValue m) (Finset.univ : Finset Bool) := by
  refine ⟨?_, fun l => ⟨!l, ?_⟩⟩
  · ext x
    simp only [Finset.mem_univ, iff_true]
    rw [Discover.mem_survivors]
    refine ⟨Finset.mem_univ _, fun y _ hyx => ?_⟩
    by_cases hxy : y = x
    · subst hxy; exact rbeats_irrefl (AM := (univ : Set Bool)) (Φs := (univ : Set Unit)) (u := splitValue) y hyx
    · exact not_rbeats_split hxy hyx
  · rw [Discover.mem_survivors]
    rintro ⟨-, h⟩
    have := modelBeats_split (!l)
    rw [Bool.not_not] at this
    exact h (!l) (Finset.mem_univ _) this

end Robust

section Tasks

variable {Ω F V β γ : Type*} {Ωk : Set Ω} {obs : F → Ω → V} {A : Ω → Set β} {T : Set F}

def ReadsOnly (Ωk : Set Ω) (obs : F → Ω → V) (T : Set F) (g : Ω → β) : Prop :=
  ∀ ω₁ ∈ Ωk, ∀ ω₂ ∈ Ωk, (∀ f ∈ T, obs f ω₁ = obs f ω₂) → g ω₁ = g ω₂

def Implements (Ωk : Set Ω) (obs : F → Ω → V) (A : Ω → Set β) (T : Set F) : Prop :=
  ∃ g : Ω → β, (∀ ω ∈ Ωk, g ω ∈ A ω) ∧ ReadsOnly Ωk obs T g

def Separates (obs : F → Ω → V) (T : Set F) (C : Set Ω) : Prop :=
  ∃ ω₁ ∈ C, ∃ ω₂ ∈ C, ∃ f ∈ T, obs f ω₁ ≠ obs f ω₂

def Obstruction (Ωk : Set Ω) (A : Ω → Set β) (C : Set Ω) : Prop :=
  C ⊆ Ωk ∧ C.Nonempty ∧ (⋂ ω ∈ C, A ω) = ∅

def taskWhole (S : Ω → Set γ) : Ω → Set (Set γ) := fun ω => {S ω}

def taskChoose (P : Ω → Set γ) : Ω → Set γ := P

def taskMandatory (S : Ω → Set γ) (Q : Set γ) : Ω → Set Bool := fun ω => {b | (b = true ↔ S ω ⊆ Q)}

def taskProhibited (S : Ω → Set γ) (Q : Set γ) : Ω → Set Bool := fun ω => {b | (b = true ↔ Disjoint (S ω) Q)}

def taskAvailable (S : Ω → Set γ) (Q : Set γ) : Ω → Set Bool := fun ω => {b | (b = true ↔ (S ω ∩ Q).Nonempty)}

theorem not_implements_of_obstruction {C : Set Ω} (hC : Obstruction Ωk A C) (hns : ¬ Separates obs T C) :
    ¬ Implements Ωk obs A T := by
  rintro ⟨g, hg, hr⟩
  obtain ⟨hCk, ⟨ω₀, h₀⟩, hE⟩ := hC
  have hag : ∀ ω ∈ C, ∀ f ∈ T, obs f ω = obs f ω₀ := by
    intro ω hω f hf
    by_contra hne
    exact hns ⟨ω, hω, ω₀, h₀, f, hf, hne⟩
  have hmem : g ω₀ ∈ ⋂ ω ∈ C, A ω := by
    refine mem_iInter₂.2 fun ω hω => ?_
    rw [← hr ω (hCk hω) ω₀ (hCk h₀) (hag ω hω)]
    exact hg ω (hCk hω)
  rw [hE] at hmem
  exact hmem

theorem implements_iff [Nonempty β] :
    Implements Ωk obs A T ↔ ∀ C, Obstruction Ωk A C → Separates obs T C := by
  classical
  constructor
  · intro h C hC
    by_contra hns
    exact not_implements_of_obstruction hC hns h
  · intro h
    let cls : Ω → Set Ω := fun ω => {ω' | ω' ∈ Ωk ∧ ∀ f ∈ T, obs f ω' = obs f ω}
    let pick : Set Ω → β := fun C =>
      if hC : (⋂ ω ∈ C, A ω).Nonempty then hC.some else Classical.arbitrary β
    have hcls : ∀ ω ∈ Ωk, (⋂ ω' ∈ cls ω, A ω').Nonempty := by
      intro ω hω
      by_contra hE
      rw [Set.not_nonempty_iff_eq_empty] at hE
      obtain ⟨ω₁, h₁, ω₂, h₂, f, hf, hne⟩ := h (cls ω) ⟨fun _ h' => h'.1, ⟨ω, hω, fun _ _ => rfl⟩, hE⟩
      exact hne ((h₁.2 f hf).trans (h₂.2 f hf).symm)
    refine ⟨fun ω => pick (cls ω), fun ω hω => ?_, fun ω₁ h₁ ω₂ h₂ hag => ?_⟩
    · have hne := hcls ω hω
      simp only [pick, hne, ↓reduceDIte]
      exact mem_iInter₂.1 hne.some_mem ω ⟨hω, fun _ _ => rfl⟩
    · have : cls ω₁ = cls ω₂ := by
        ext ω'
        simp only [cls, mem_ofPred_eq]
        constructor
        · rintro ⟨h', hh⟩; exact ⟨h', fun f hf => (hh f hf).trans (hag f hf)⟩
        · rintro ⟨h', hh⟩; exact ⟨h', fun f hf => (hh f hf).trans (hag f hf).symm⟩
      simp only [this]

theorem implements_iff_minimal [Finite Ω] [Nonempty β] :
    Implements Ωk obs A T ↔
      ∀ C, Obstruction Ωk A C → (∀ C' ⊆ C, Obstruction Ωk A C' → C' = C) → Separates obs T C := by
  rw [implements_iff]
  refine ⟨fun h C hC _ => h C hC, fun h => ?_⟩
  have key : ∀ n, ∀ C : Set Ω, C.ncard = n → Obstruction Ωk A C → Separates obs T C := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro C hn hC
      by_cases hmin : ∀ C' ⊆ C, Obstruction Ωk A C' → C' = C
      · exact h C hC hmin
      · push Not at hmin
        obtain ⟨C', hsub, hC', hne⟩ := hmin
        have hlt : C'.ncard < n := hn ▸ Set.ncard_lt_ncard (LE.le.ssubset_of_ne hsub hne)
        obtain ⟨ω₁, h₁, ω₂, h₂, f, hf, hd⟩ := ih _ hlt C' rfl hC'
        exact ⟨ω₁, hsub h₁, ω₂, hsub h₂, f, hf, hd⟩
  exact fun C hC => key _ C rfl hC

theorem Implements.mono {T T' : Set F} (hT : T ⊆ T') (h : Implements Ωk obs A T) : Implements Ωk obs A T' := by
  obtain ⟨g, hg, hr⟩ := h
  exact ⟨g, hg, fun ω₁ h₁ ω₂ h₂ hag => hr ω₁ h₁ ω₂ h₂ fun f hf => hag f (hT hf)⟩

theorem implements_singleton_iff_settles {ans : Ω → β} :
    Implements Ωk obs (fun ω => {ans ω}) T ↔ Settles Ωk obs ans T := by
  constructor
  · rintro ⟨g, hg, hr⟩ ω₁ h₁ ω₂ h₂ hag
    rw [← mem_singleton_iff.1 (hg ω₁ h₁), ← mem_singleton_iff.1 (hg ω₂ h₂)]
    exact hr ω₁ h₁ ω₂ h₂ hag
  · intro h
    exact ⟨ans, fun ω _ => rfl, h⟩

theorem implements_empty_iff (hne : Ωk.Nonempty) :
    Implements Ωk obs A ∅ ↔ (⋂ ω ∈ Ωk, A ω).Nonempty := by
  constructor
  · rintro ⟨g, hg, hr⟩
    obtain ⟨ω₀, h₀⟩ := hne
    refine ⟨g ω₀, mem_iInter₂.2 fun ω hω => ?_⟩
    rw [hr ω₀ h₀ ω hω (fun f hf => absurd hf (by simp))]
    exact hg ω hω
  · rintro ⟨a, ha⟩
    exact ⟨fun _ => a, fun ω hω => mem_iInter₂.1 ha ω hω, fun _ _ _ _ _ => rfl⟩

def threeLaws : Fin 3 → Finset (Fin 3) := ![{0, 1}, {1, 2}, {2, 0}]

theorem pairs_not_enough :
    (∀ i j, ((threeLaws i : Set (Fin 3)) ∩ threeLaws j).Nonempty) ∧
      ¬ Implements (univ : Set (Fin 3)) (fun (_ : Unit) (_ : Fin 3) => ()) (fun i => (threeLaws i : Set (Fin 3)))
        univ := by
  refine ⟨fun i j => ?_, ?_⟩
  · rw [← Finset.coe_inter, Finset.coe_nonempty]
    revert i j; decide
  · apply not_implements_of_obstruction (C := univ)
    · refine ⟨subset_rfl, univ_nonempty, ?_⟩
      ext a
      simp only [mem_iInter, mem_univ, true_implies, mem_empty_iff_false, iff_false, not_forall, Finset.mem_coe]
      revert a; decide
    · rintro ⟨_, _, _, _, _, _, h⟩; exact h rfl

theorem small_obstruction [Fintype β] {C : Set Ω} (h : (⋂ ω ∈ C, A ω) = ∅) :
    ∃ D : Finset Ω, ↑D ⊆ C ∧ D.card ≤ Fintype.card β ∧ (⋂ ω ∈ (D : Set Ω), A ω) = ∅ := by
  classical
  have hw : ∀ a : β, ∃ ω ∈ C, a ∉ A ω := by
    intro a
    by_contra hc
    simp only [not_exists, not_and, not_not] at hc
    have : a ∈ ⋂ ω ∈ C, A ω := mem_iInter₂.2 hc
    rw [h] at this; exact this
  choose w hwC hwa using hw
  refine ⟨Finset.univ.image w, ?_, (Finset.card_image_le).trans (by simp), ?_⟩
  · intro ω hω
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hω
    exact hwC a
  · ext a
    simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall]
    exact ⟨w a, by simp, hwa a⟩

theorem implements_iff_small [Fintype β] [Nonempty β] :
    Implements Ωk obs A T ↔ ∀ D : Finset Ω, Obstruction Ωk A ↑D → D.card ≤ Fintype.card β → Separates obs T ↑D := by
  rw [implements_iff]
  constructor
  · intro h D hD _; exact h _ hD
  · intro h C ⟨hCk, hne, hE⟩
    obtain ⟨D, hDC, hcard, hDE⟩ := small_obstruction hE
    have hDne : (D : Set Ω).Nonempty := by
      by_contra h0
      rw [Set.not_nonempty_iff_eq_empty] at h0
      rw [h0] at hDE
      simp only [mem_empty_iff_false, iInter_of_empty, iInter_univ] at hDE
      exact (Set.univ_nonempty (α := β)).ne_empty hDE
    obtain ⟨ω₁, h₁, ω₂, h₂, f, hf, hne'⟩ := h D ⟨hDC.trans hCk, hDne, hDE⟩ hcard
    exact ⟨ω₁, hDC h₁, ω₂, hDC h₂, f, hf, hne'⟩

theorem small_obstruction_sharp (m : ℕ) :
    (⋂ i : Fin m, ({i}ᶜ : Set (Fin m))) = ∅ ∧
      ∀ D : Finset (Fin m), D.card < m → (⋂ i ∈ (D : Set (Fin m)), ({i}ᶜ : Set (Fin m))).Nonempty := by
  classical
  refine ⟨?_, fun D hD => ?_⟩
  · ext a; simp
  · by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have hall : ∀ j : Fin m, j ∈ D := by
      intro j
      have : j ∉ ⋂ i ∈ (D : Set (Fin m)), ({i}ᶜ : Set (Fin m)) := by rw [h]; simp
      simp only [mem_iInter, mem_compl_iff, mem_singleton_iff, not_forall, Finset.mem_coe, exists_prop,
        not_not] at this
      obtain ⟨i, hi, rfl⟩ := this
      exact hi
    have : D = Finset.univ := Finset.eq_univ_iff_forall.2 hall
    rw [this, Finset.card_univ, Fintype.card_fin] at hD
    exact lt_irrefl _ hD

theorem not_implements_of_finset {Af : Ω → Finset β} {D : Finset Ω} (hD : ↑D ⊆ Ωk) (hne : D.Nonempty)
    (hcov : ∀ a, ∃ ω ∈ D, a ∉ Af ω) (hag : ∀ ω₁ ∈ D, ∀ ω₂ ∈ D, ∀ f ∈ T, obs f ω₁ = obs f ω₂) :
    ¬ Implements Ωk obs (fun ω => (Af ω : Set β)) T := by
  apply not_implements_of_obstruction (C := ↑D)
  · refine ⟨hD, hne, ?_⟩
    ext a
    simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall, Finset.mem_coe]
    obtain ⟨ω, hω, ha⟩ := hcov a
    exact ⟨ω, hω, ha⟩
  · rintro ⟨ω₁, h₁, ω₂, h₂, f, hf, hne'⟩
    exact hne' (hag ω₁ h₁ ω₂ h₂ f hf)

end Tasks

section Adaptive

inductive Strategy (F β : Type*) where
  | stop : β → Strategy F β
  | ask : F → (ℕ → Strategy F β) → Strategy F β

variable {Ω F β : Type*} [DecidableEq Ω] [DecidableEq β] (obs : F → Ω → ℕ) (c : F → ℕ) (A : Ω → Finset β)

def cell (B : Finset Ω) (f : F) (v : ℕ) : Finset Ω := B.filter (fun ω => obs f ω = v)

def Correct : Strategy F β → Finset Ω → Prop
  | .stop a, B => ∀ ω ∈ B, a ∈ A ω
  | .ask f next, B => ∀ ω ∈ B, Correct (next (obs f ω)) (cell obs B f (obs f ω))

instance decCorrect : ∀ (s : Strategy F β) (B : Finset Ω), Decidable (Correct obs A s B)
  | .stop a, B => by unfold Correct; infer_instance
  | .ask f next, B => by
      unfold Correct
      exact @Finset.decidableDforallFinset _ B (fun ω _ => Correct obs A (next (obs f ω)) (cell obs B f (obs f ω)))
        (fun ω _ => decCorrect (next (obs f ω)) _)

def wcost : Strategy F β → Finset Ω → ℕ
  | .stop _, _ => 0
  | .ask f next, B => if B = ∅ then 0 else c f + B.sup (fun ω => wcost (next (obs f ω)) (cell obs B f (obs f ω)))

def run : Strategy F β → Ω → β
  | .stop a, _ => a
  | .ask f next, ω => run (next (obs f ω)) ω

omit [DecidableEq β] in
theorem cell_mem {B : Finset Ω} {f : F} {ω : Ω} (hω : ω ∈ B) : ω ∈ cell obs B f (obs f ω) :=
  Finset.mem_filter.2 ⟨hω, rfl⟩

theorem run_mem : ∀ (s : Strategy F β) (B : Finset Ω), Correct obs A s B → ∀ ω ∈ B, run obs s ω ∈ A ω
  | .stop _, _, h, ω, hω => h ω hω
  | .ask f next, _, h, ω, hω => run_mem (next (obs f ω)) _ (h ω hω) ω (cell_mem obs hω)

variable [Fintype F] [Fintype β]

def Shared (B : Finset Ω) : Prop := ∃ a : β, ∀ ω ∈ B, a ∈ A ω

def Splits (B : Finset Ω) (f : F) : Prop := ∃ ω ∈ B, ∃ ω' ∈ B, obs f ω ≠ obs f ω'

instance (B : Finset Ω) : Decidable (Shared A B) := by unfold Shared; infer_instance

instance (B : Finset Ω) : DecidablePred (Splits obs B) := fun f => by unfold Splits; infer_instance

def leastCost : ℕ → Finset Ω → WithTop ℕ
  | 0, B => if Shared A B then 0 else ⊤
  | n + 1, B => if Shared A B then 0 else
      (Finset.univ.filter (Splits obs B)).inf
        (fun f => (c f : WithTop ℕ) + B.sup (fun ω => leastCost n (cell obs B f (obs f ω))))

omit [DecidableEq β] [Fintype β] in
theorem card_cell_lt {B : Finset Ω} {f : F} (hs : Splits obs B f) (ω : Ω) :
    (cell obs B f (obs f ω)).card < B.card := by
  obtain ⟨ω₁, h₁, ω₂, h₂, hne⟩ := hs
  apply Finset.card_lt_card
  refine ⟨Finset.filter_subset _ _, fun hsub => ?_⟩
  by_cases h : obs f ω₁ = obs f ω
  · have := (Finset.mem_filter.1 (hsub h₂)).2
    exact hne (h.trans this.symm)
  · exact h (Finset.mem_filter.1 (hsub h₁)).2

omit [DecidableEq β] [Fintype β] in
theorem cell_eq_of_not_splits {B : Finset Ω} {f : F} (hs : ¬ Splits obs B f) {ω : Ω} (hω : ω ∈ B) :
    cell obs B f (obs f ω) = B := by
  apply Finset.filter_true_of_mem
  intro ω' hω'
  by_contra hne
  exact hs ⟨ω', hω', ω, hω, hne⟩

theorem leastCost_le [Nonempty β] : ∀ (s : Strategy F β) (n : ℕ) (B : Finset Ω), B.card ≤ n →
    Correct obs A s B → leastCost obs c A n B ≤ (wcost obs c s B : WithTop ℕ)
  | .stop a, n, B, _, h => by
      have hS : Shared A B := ⟨a, h⟩
      cases n <;> simp [leastCost, hS]
  | .ask f next, n, B, hn, h => by
      by_cases hS : Shared A B
      · cases n <;> simp [leastCost, hS]
      · have hB : B ≠ ∅ := by
          rintro rfl
          exact hS ⟨Classical.arbitrary β, fun ω hω => absurd hω (Finset.notMem_empty ω)⟩
        by_cases hsp : Splits obs B f
        ·
          obtain ⟨ω₁, h₁, ω₂, h₂, hne⟩ := hsp
          have hsp' : Splits obs B f := ⟨ω₁, h₁, ω₂, h₂, hne⟩
          have hcard2 : 1 ≤ B.card := Finset.card_pos.2 ⟨ω₁, h₁⟩
          obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
          simp only [leastCost, hS, ite_false, wcost, hB]
          refine (Finset.inf_le (Finset.mem_filter.2 ⟨Finset.mem_univ f, hsp'⟩)).trans ?_
          push_cast
          gcongr
          refine Finset.sup_le fun ω hω => ?_
          refine (leastCost_le (next (obs f ω)) m _ ?_ (h ω hω)).trans ?_
          · have := card_cell_lt obs hsp' ω; omega
          · exact_mod_cast Finset.le_sup (f := fun ω => wcost obs c (next (obs f ω)) (cell obs B f (obs f ω))) hω
        ·
          obtain ⟨ω₀, h₀⟩ := Finset.nonempty_iff_ne_empty.2 hB
          have hcell := cell_eq_of_not_splits obs hsp h₀
          have hc := h ω₀ h₀
          rw [hcell] at hc
          refine (leastCost_le (next (obs f ω₀)) n B hn hc).trans ?_
          simp only [wcost, hB, ite_false]
          have : wcost obs c (next (obs f ω₀)) B ≤
              B.sup (fun ω => wcost obs c (next (obs f ω)) (cell obs B f (obs f ω))) := by
            have := Finset.le_sup (f := fun ω => wcost obs c (next (obs f ω)) (cell obs B f (obs f ω))) h₀
            simpa only [hcell] using this
          exact_mod_cast le_add_left this

end Adaptive

end Identify

namespace Contract

open Identify

structure Completion (W : World) (β : Type*) where
  C : Contract W
  A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ
  J : Set C.Law
  compt : C.State → W.Being → Prop
  lift : C.Law → W.Being → W.Liberty → C.Law
  t : ℝ
  π : C.Law → β

namespace Completion

variable {W : World} {β Ω : Type*}

def features (c : Completion W β) : Set β := c.π '' c.C.OrderOfDecision c.A c.J c.compt c.lift c.t

variable {Ωk : Set Ω} {c : Ω → Completion W β}

theorem odRequired_all_iff {Q : Set β} :
    (∀ ω ∈ Ωk, (c ω).C.ODRequired (c ω).A (c ω).J (c ω).compt (c ω).lift (c ω).t (fun l => (c ω).π l ∈ Q)) ↔
      possible Ωk (fun ω => (c ω).features) ⊆ Q := by
  rw [← required_all_iff]
  refine forall₂_congr fun ω _ => ?_
  unfold ODRequired Discover.Required features
  exact image_subset_iff.symm

theorem odProhibited_all_iff {Q : Set β} :
    (∀ ω ∈ Ωk, (c ω).C.ODProhibited (c ω).A (c ω).J (c ω).compt (c ω).lift (c ω).t (fun l => (c ω).π l ∈ Q)) ↔
      Disjoint (possible Ωk (fun ω => (c ω).features)) Q := by
  rw [← prohibited_all_iff]
  refine forall₂_congr fun ω _ => ?_
  unfold ODProhibited Discover.Prohibited features
  rw [Set.disjoint_left]
  constructor
  · rintro h v ⟨l, hl, rfl⟩ hq; exact h l hl hq
  · intro h l hl hq; exact h ⟨l, hl, rfl⟩ hq

theorem odPermitted_all_iff {v : β} :
    (∀ ω ∈ Ωk, (c ω).C.ODPermitted (c ω).A (c ω).J (c ω).compt (c ω).lift (c ω).t (fun l => (c ω).π l = v)) ↔
      v ∈ guaranteed Ωk (fun ω => (c ω).features) := by
  rw [← permittedValue_all_iff]
  refine forall₂_congr fun ω _ => ?_
  unfold ODPermitted Discover.Permitted features
  exact Iff.rfl

theorem odExactRange_all_iff {R : Set β} :
    (∀ ω ∈ Ωk, (c ω).C.ODExactRange (c ω).A (c ω).J (c ω).compt (c ω).lift (c ω).t (c ω).π R) ↔
      possible Ωk (fun ω => (c ω).features) ⊆ R ∧ R ⊆ guaranteed Ωk (fun ω => (c ω).features) := by
  rw [← exactRange_all_iff]
  rfl

theorem not_identified_of_od_pair {ω₁ ω₂ : Ω} (h₁ : ω₁ ∈ Ωk) (h₂ : ω₂ ∈ Ωk) {l : (c ω₁).C.Law}
    (hl : l ∈ (c ω₁).C.OrderOfDecision (c ω₁).A (c ω₁).J (c ω₁).compt (c ω₁).lift (c ω₁).t)
    (hno : ∀ l' ∈ (c ω₂).C.OrderOfDecision (c ω₂).A (c ω₂).J (c ω₂).compt (c ω₂).lift (c ω₂).t,
      (c ω₂).π l' ≠ (c ω₁).π l) :
    ¬ Identified Ωk (fun ω => (c ω).features) ∧ (c ω₁).π l ∈ gap Ωk (fun ω => (c ω).features) := by
  have hv₂ : (c ω₁).π l ∉ (c ω₂).features := by
    rintro ⟨l', hl', he⟩; exact hno l' hl' he
  have hv₁ : (c ω₁).π l ∈ (c ω₁).features := ⟨l, hl, rfl⟩
  refine ⟨not_identified_of_pair h₁ h₂ fun h => hv₂ (h ▸ hv₁), mem_gap_of_pair h₁ h₂ hv₁ hv₂⟩

end Completion

end Contract

end Lex
