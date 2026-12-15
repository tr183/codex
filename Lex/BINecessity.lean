import Lex.BodilyIntegrity

open Finset Filter

namespace Lex.BINecessity

open BodilyIntegrity

variable {W : World} {C : Contract W} (τ : TakingMap C)

theorem throughout_preserved (Q : C.Law → Prop)
    (h : ∀ l ∈ C.feasible, Respects τ l → ¬ Q l → ∃ l'' ∈ C.feasible, Respects τ l'' ∧ C.Superior l'' l)
    {l : C.Law} (hl : (limitBI τ).Justified l) : Q l := by
  by_contra hq
  obtain ⟨l'', hf, hR, hs⟩ := h l hl.1.1 hl.1.2 hq
  exact hl.2 l'' ⟨hf, hR⟩ hs

theorem justified_limitBI_iff_of_no_revival
    (h : ∀ l ∈ C.feasible, Respects τ l → ¬ C.Justified l →
      ∃ l'' ∈ C.feasible, Respects τ l'' ∧ C.Superior l'' l) (l : C.Law) :
    (limitBI τ).Justified l ↔ C.Justified l ∧ Respects τ l := by
  constructor
  · intro hl
    refine ⟨?_, hl.1.2⟩
    by_contra hn
    obtain ⟨l'', hf, hR, hs⟩ := h l hl.1.1 hl.1.2 hn
    exact hl.2 l'' ⟨hf, hR⟩ hs
  · rintro ⟨hj, hR⟩
    exact pair_permit_survives τ hj hR

structure Licence (C : Contract W) (Kind : Type*) [DecidableEq Kind] where
  lic : Finset Kind → C.Law
  kind : C.State → Option Kind
  act : C.State → W.Being → ℝ
  base : C.State → W.Being → ℝ
  welfare_lic : ∀ K s b, C.welfare (lic K) s b =
    match kind s with
    | some k => if k ∈ K then act s b else base s b
    | none => base s b

namespace Licence

variable {Kind : Type*} [DecidableEq Kind] (L : Licence C Kind)

noncomputable def kindGain (k : Kind) (T : ℕ) (φ : ℝ → ℝ) : ℝ :=
  ∑ s ∈ C.states.filter (fun s => L.kind s = some k),
    ∑ b ∈ W.upto T, C.prob s * C.chance b * (φ (L.act s b) - φ (L.base s b))

theorem value_licence_sub (K : Finset Kind) (T : ℕ) (φ : ℝ → ℝ) :
    C.value T φ (L.lic K) - C.value T φ (L.lic ∅) = ∑ k ∈ K, L.kindGain k T φ := by
  unfold Contract.value kindGain
  rw [← Finset.sum_sub_distrib]
  have hs : ∀ s ∈ C.states, (∑ b ∈ W.upto T, C.prob s * C.chance b * φ (C.welfare (L.lic K) s b)) -
      ∑ b ∈ W.upto T, C.prob s * C.chance b * φ (C.welfare (L.lic ∅) s b) =
      ∑ k ∈ K, if L.kind s = some k then
        ∑ b ∈ W.upto T, C.prob s * C.chance b * (φ (L.act s b) - φ (L.base s b)) else 0 := by
    intro s _
    rw [← Finset.sum_sub_distrib]
    simp only [L.welfare_lic]
    cases h : L.kind s with
    | none => simp
    | some k0 =>
      simp only [Option.some.injEq, Finset.notMem_empty, ↓reduceIte]
      rw [Finset.sum_ite_eq]
      by_cases hk : k0 ∈ K
      · simp only [hk, ite_true]
        exact Finset.sum_congr rfl fun b _ => by ring
      · simp [hk]
  rw [Finset.sum_congr rfl hs, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_filter]

theorem narrowed_superior (K : Finset Kind)
    (hw : ∀ k ∈ K, ∀ T φ, Chooser φ → 0 ≤ L.kindGain k T φ)
    (hs : ∃ k ∈ K, ∃ φ, Chooser φ ∧ ∀ᶠ T in atTop, 0 < L.kindGain k T φ) :
    C.Superior (L.lic K) (L.lic ∅) := by
  refine ⟨Contract.Prefers.of_forall fun T φ hφ => ?_, ?_⟩
  · have := L.value_licence_sub K T φ
    have h0 : 0 ≤ ∑ k ∈ K, L.kindGain k T φ := Finset.sum_nonneg fun k hk => hw k hk T φ hφ
    linarith
  · obtain ⟨k0, hk0, φ, hφ, hev⟩ := hs
    refine ⟨φ, hφ, hev.mono fun T hT => ?_⟩
    have := L.value_licence_sub K T φ
    have h1 : L.kindGain k0 T φ ≤ ∑ k ∈ K, L.kindGain k T φ :=
      Finset.single_le_sum (fun k hk => hw k hk T φ hφ) hk0
    linarith

theorem kindGain_nonneg_of_pareto (hp : ∀ s b, L.base s b ≤ L.act s b) (k : Kind) (T : ℕ) {φ : ℝ → ℝ}
    (hφ : Chooser φ) : 0 ≤ L.kindGain k T φ :=
  Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun b _ =>
    mul_nonneg (Contract.weight_pos s b).le (sub_nonneg.mpr (hφ.1 (hp s b)))

theorem superior_single_iff (k : Kind) :
    C.Superior (L.lic {k}) (L.lic ∅) ↔
      (∀ᶠ T in atTop, ∀ φ, Chooser φ → 0 ≤ L.kindGain k T φ) ∧
        ∃ φ, Chooser φ ∧ ∀ᶠ T in atTop, 0 < L.kindGain k T φ := by
  have e : ∀ T φ, C.value T φ (L.lic {k}) - C.value T φ (L.lic ∅) = L.kindGain k T φ := fun T φ => by
    rw [L.value_licence_sub, Finset.sum_singleton]
  constructor
  · rintro ⟨hp, φ, hφ, hev⟩
    refine ⟨hp.mono fun T hT φ hφ => ?_, φ, hφ, hev.mono fun T hT => ?_⟩
    · have := hT φ hφ; have := e T φ; linarith
    · have := e T φ; linarith
  · rintro ⟨hp, φ, hφ, hev⟩
    refine ⟨hp.mono fun T hT φ hφ => ?_, φ, hφ, hev.mono fun T hT => ?_⟩
    · have := hT φ hφ; have := e T φ; linarith
    · have := e T φ; linarith

end Licence

theorem necessity_narrowed_superior {Kind : Type*} [DecidableEq Kind] (L : Licence C Kind) (tk : Kind → TakingKind)
    (htakes : ∀ K b, τ.takes (L.lic K) b ⊆ tk '' (K : Set Kind)) (K : Finset Kind)
    (hf : L.lic (K.filter fun k => violates (tk k) = false) ∈ C.feasible)
    (hw : ∀ k ∈ K.filter (fun k => violates (tk k) = false), ∀ T φ, Chooser φ → 0 ≤ L.kindGain k T φ)
    (hs : ∃ k ∈ K.filter (fun k => violates (tk k) = false), ∃ φ, Chooser φ ∧
      ∀ᶠ T in atTop, 0 < L.kindGain k T φ) :
    Respects τ (L.lic (K.filter fun k => violates (tk k) = false)) ∧ Respects τ (L.lic ∅) ∧
      (limitBI τ).Superior (L.lic (K.filter fun k => violates (tk k) = false)) (L.lic ∅) ∧
      ¬ (limitBI τ).Justified (L.lic ∅) := by
  have hR : Respects τ (L.lic (K.filter fun k => violates (tk k) = false)) := by
    intro b x hx
    obtain ⟨k, hk, rfl⟩ := htakes _ b hx
    exact (Finset.mem_filter.mp (Finset.mem_coe.mp hk)).2
  have hR0 : Respects τ (L.lic ∅) := by
    intro b x hx
    obtain ⟨k, hk, -⟩ := htakes _ b hx
    simp at hk
  have hsup : C.Superior (L.lic (K.filter fun k => violates (tk k) = false)) (L.lic ∅) :=
    L.narrowed_superior _ hw hs
  exact ⟨hR, hR0, hsup, fun hj => hj.2 _ ⟨hf, hR⟩ hsup⟩

end Lex.BINecessity
