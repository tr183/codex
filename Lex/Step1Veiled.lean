import Lex.Step1Residues
import Lex.Step1DefaultsA
import Lex.Step1DefaultsB
import Lex.StepOrder
import Lex.FoundationAxioms
import Lex.General.Shared

namespace Lex
namespace Step1Veiled

open Contract Filter Finset ChoicesSettled

section Defs

variable {W : World} (C : Contract W)

def negS (l : C.Law) : C.State → W.Being → ℝ := fun s b => - C.suffering l s b

def VPrefers (l l' : C.Law) : Prop := PrefersP C (negS C l) (negS C l')

def VSuperior (l l' : C.Law) : Prop := SuperiorP C (negS C l) (negS C l')

def VeiledProtects (l : C.Law) : Prop := ∀ l' ∈ C.feasible, ¬ VSuperior C l' l

def stepVeiled (S : Set C.Law) : Set C.Law := filterOr C S (VeiledProtects C)

def stepsAfter (I : Institutions C) (t : ℝ) (S1 : Set C.Law) : Set C.Law :=
  filterOr C (filterOr C (filterOr C (filterOr C S1 (WeighedFreedomStrict C I.competent I.lift))
    (CheckedC C I.holder I.toControl)) (fun l => EqualRightsAmong C (Alike C l) l)) (Floor C t)

def CascadeV (I : Institutions C) (t : ℝ) : Set C.Law := stepsAfter C I t (stepVeiled C {l | C.Justified l})

theorem cascade_eq_stepsAfter (I : Institutions C) (t : ℝ) :
    C.Cascade I t = stepsAfter C I t (stepSuffering C {l | C.Justified l}) := rfl

theorem veiledProtects_core {l : C.Law} (hnc : ∀ s b, ¬ C.consents l s b) :
    VeiledProtects C l ↔ Contract.VeiledProtects C l :=
  (Contract.veiledProtects_iff_of_noConsent hnc).symm

theorem cascadeV_eq_cascade (hnc : ∀ l s b, ¬ C.consents l s b) (I : Institutions C) (t : ℝ) :
    CascadeV C I t = C.Cascade I t := by
  have h : VeiledProtects C = Contract.VeiledProtects C :=
    funext fun l => propext (veiledProtects_core C (hnc l))
  show stepsAfter C I t (filterOr C _ (VeiledProtects C)) = stepsAfter C I t (filterOr C _ (Contract.VeiledProtects C))
  rw [h]

def step6 (V : Finset W.Being) (S : Set C.Law) : Set C.Law := filterOr C S (Unbeaten C V S)

end Defs

section Derivation

theorem sufferingAverse_iff (c : ℝ → ℝ) :
    (Monotone c ∧ ConvexOn ℝ Set.univ c) ↔ Chooser (fun z => - c (- z)) := by
  constructor
  · rintro ⟨hm, hc⟩
    refine ⟨fun x y hxy => neg_le_neg (hm (neg_le_neg hxy)), convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    have h := hc.2 (Set.mem_univ (-x)) (Set.mem_univ (-y)) ha hb hab
    simp only [smul_eq_mul] at h ⊢
    have e : a * -x + b * -y = -(a * x + b * y) := by ring
    rw [e] at h
    linarith
  · rintro ⟨hm, hc⟩
    refine ⟨fun x y hxy => ?_, convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    · have h := hm (neg_le_neg hxy)
      simp only [neg_neg] at h
      linarith
    · have h := hc.2 (Set.mem_univ (-x)) (Set.mem_univ (-y)) ha hb hab
      simp only [smul_eq_mul, neg_neg] at h ⊢
      have e : a * -x + b * -y = -(a * x + b * y) := by ring
      rw [e, neg_neg] at h
      linarith

theorem sufferingAverse_iff_axioms (c : ℝ → ℝ) :
    (Monotone c ∧ ConvexOn ℝ Set.univ c) ↔
      FoundationAxioms.ShiftMonotone (fun z => - c (- z)) ∧ FoundationAxioms.SpreadAverse (fun z => - c (- z)) := by
  rw [sufferingAverse_iff, FoundationAxioms.chooser_iff_axioms]

variable {W : World} {C : Contract W}

theorem vPrefers_iff_cost {l l' : C.Law} :
    VPrefers C l l' ↔ ∀ᶠ T in atTop, ∀ c : ℝ → ℝ, Monotone c → ConvexOn ℝ Set.univ c →
      ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * c (C.suffering l s b) ≤
        ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * c (C.suffering l' s b) := by
  unfold VPrefers PrefersP
  refine Filter.eventually_congr (Eventually.of_forall fun T => ?_)
  constructor
  · intro h c hm hc
    have h1 := h _ ((sufferingAverse_iff c).1 ⟨hm, hc⟩)
    simp only [valueP, negS, neg_neg, mul_neg, Finset.sum_neg_distrib] at h1
    linarith
  · intro h φ hφ
    have hc : Monotone (fun z => - φ (- z)) ∧ ConvexOn ℝ Set.univ (fun z => - φ (- z)) :=
      (sufferingAverse_iff (fun z => - φ (- z))).2 (by simpa only [neg_neg] using hφ)
    have h1 := h _ hc.1 hc.2
    simp only [mul_neg, Finset.sum_neg_distrib] at h1
    simp only [valueP, negS]
    linarith

theorem chooser_shift {φ : ℝ → ℝ} (hφ : Chooser φ) (g : ℝ) : Chooser (fun z => φ (g + z)) :=
  Suffering.chooser_shift hφ g

end Derivation

section Affected

variable {W : World} {C : Contract W}

noncomputable def aval (C : Contract W) (A : Finset W.Being) (φ : ℝ → ℝ) (w : C.State → W.Being → ℝ) : ℝ :=
  ∑ s ∈ C.states, ∑ b ∈ A, C.prob s * C.chance b * φ (w s b)

theorem eventually_subset_upto (A : Finset W.Being) : ∀ᶠ T in atTop, A ⊆ W.upto T :=
  General.Shared.eventually_subset_upto A

theorem valueP_sub {A : Finset W.Being} {w w' : C.State → W.Being → ℝ} (hA : ∀ s b, b ∉ A → w s b = w' s b)
    {T : ℕ} (hT : A ⊆ W.upto T) (φ : ℝ → ℝ) :
    valueP C T φ w - valueP C T φ w' = aval C A φ w - aval C A φ w' := by
  unfold valueP aval
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact (Finset.sum_subset hT fun b _ hb => by rw [hA s b hb, sub_self]).symm

theorem prefersP_iff_aval {A : Finset W.Being} {w w' : C.State → W.Being → ℝ} (hA : ∀ s b, b ∉ A → w s b = w' s b) :
    PrefersP C w w' ↔ ∀ φ, Chooser φ → aval C A φ w' ≤ aval C A φ w := by
  constructor
  · intro h φ hφ
    obtain ⟨T, hT, hA'⟩ := (h.and (eventually_subset_upto A)).exists
    have h1 := valueP_sub hA hA' φ
    have h2 := hT φ hφ
    linarith
  · intro h
    refine (eventually_subset_upto A).mono fun T hT φ hφ => ?_
    have h1 := valueP_sub hA hT φ
    have h2 := h φ hφ
    linarith

theorem strictP_iff_aval {A : Finset W.Being} {w w' : C.State → W.Being → ℝ} (hA : ∀ s b, b ∉ A → w s b = w' s b) :
    (∃ φ, Chooser φ ∧ ∀ᶠ T in atTop, valueP C T φ w' < valueP C T φ w) ↔
      ∃ φ, Chooser φ ∧ aval C A φ w' < aval C A φ w := by
  constructor
  · rintro ⟨φ, hφ, h⟩
    obtain ⟨T, hT, hA'⟩ := (h.and (eventually_subset_upto A)).exists
    have h1 := valueP_sub hA hA' φ
    exact ⟨φ, hφ, by linarith⟩
  · rintro ⟨φ, hφ, h⟩
    refine ⟨φ, hφ, (eventually_subset_upto A).mono fun T hT => ?_⟩
    have h1 := valueP_sub hA hT φ
    linarith

theorem vSuperior_iff_aval {l l' : C.Law} {A : Finset W.Being}
    (hA : ∀ s b, b ∉ A → C.suffering l s b = C.suffering l' s b) :
    VSuperior C l l' ↔ (∀ φ, Chooser φ → aval C A φ (negS C l') ≤ aval C A φ (negS C l)) ∧
      ∃ φ, Chooser φ ∧ aval C A φ (negS C l') < aval C A φ (negS C l) := by
  have hA' : ∀ s b, b ∉ A → negS C l s b = negS C l' s b := fun s b hb => by simp only [negS, hA s b hb]
  exact and_congr (prefersP_iff_aval hA') (strictP_iff_aval hA')

theorem vPrefers_iff_aval {l l' : C.Law} {A : Finset W.Being}
    (hA : ∀ s b, b ∉ A → C.suffering l s b = C.suffering l' s b) :
    VPrefers C l l' ↔ ∀ φ, Chooser φ → aval C A φ (negS C l') ≤ aval C A φ (negS C l) :=
  prefersP_iff_aval fun s b hb => by simp only [negS, hA s b hb]

open Classical in

theorem bystander_cancels {l l' : C.Law} {A : Finset W.Being} {b₀ : W.Being}
    (h₀ : ∀ s, C.suffering l s b₀ = C.suffering l' s b₀) (φ : ℝ → ℝ) :
    aval C (insert b₀ A) φ (negS C l') - aval C (insert b₀ A) φ (negS C l) =
      aval C (A.erase b₀) φ (negS C l') - aval C (A.erase b₀) φ (negS C l) := by
  unfold aval
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  have hsub : A.erase b₀ ⊆ insert b₀ A := (Finset.erase_subset _ _).trans (Finset.subset_insert _ _)
  refine (Finset.sum_subset hsub fun b hb hb' => ?_).symm
  have : b = b₀ := by
    by_contra hne
    exact hb' (Finset.mem_erase.2 ⟨hne, (Finset.mem_insert.1 hb).resolve_left hne⟩)
  subst this
  simp only [negS, h₀ s, sub_self]

theorem vSuperior_of_le {l l' : C.Law} {A : Finset W.Being}
    (hA : ∀ s b, b ∉ A → C.suffering l s b = C.suffering l' s b) (hle : ∀ s b, C.suffering l' s b ≤ C.suffering l s b)
    {s₀ : C.State} {x : W.Being} (hx : C.suffering l' s₀ x < C.suffering l s₀ x) : VSuperior C l' l := by
  have hxA : x ∈ A := by
    by_contra h
    rw [hA s₀ x h] at hx
    exact lt_irrefl _ hx
  have hA' : ∀ s b, b ∉ A → C.suffering l' s b = C.suffering l s b := fun s b hb => (hA s b hb).symm
  rw [vSuperior_iff_aval hA']
  have hw : ∀ s b, 0 ≤ C.prob s * C.chance b := fun s b => (mul_pos (C.prob_pos s) (C.chance_pos b)).le
  refine ⟨fun φ hφ => ?_, id, chooser_id, ?_⟩
  · unfold aval
    refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun b _ => ?_
    exact mul_le_mul_of_nonneg_left (hφ.1 (by simp only [negS]; linarith [hle s b])) (hw s b)
  · unfold aval
    refine Finset.sum_lt_sum (fun s _ => Finset.sum_le_sum fun b _ => ?_) ⟨s₀, C.mem_states s₀, ?_⟩
    · exact mul_le_mul_of_nonneg_left (by simp only [negS, id]; linarith [hle s b]) (hw s b)
    · refine Finset.sum_lt_sum (fun b _ => ?_) ⟨x, hxA, ?_⟩
      · exact mul_le_mul_of_nonneg_left (by simp only [negS, id]; linarith [hle s₀ b]) (hw s₀ b)
      · exact mul_lt_mul_of_pos_left (by simp only [negS, id]; linarith)
          (mul_pos (C.prob_pos s₀) (C.chance_pos x))

theorem bystander_fails {l l' : C.Law} (hl' : l' ∈ C.feasible) {A : Finset W.Being}
    (hA : ∀ s b, b ∉ A → C.suffering l s b = C.suffering l' s b) (hle : ∀ s b, C.suffering l' s b ≤ C.suffering l s b)
    {s₀ : C.State} {x : W.Being} (hx : C.suffering l' s₀ x < C.suffering l s₀ x) : ¬ VeiledProtects C l :=
  fun h => h l' hl' (vSuperior_of_le hA hle hx)

end Affected

section Cautious

variable {W : World} {C : Contract W}

noncomputable def P (C : Contract W) : ℝ := ∑ s ∈ C.states, C.prob s

theorem P_pos [Nonempty C.State] : 0 < P C :=
  Finset.sum_pos (fun s _ => C.prob_pos s) ⟨Classical.arbitrary _, C.mem_states _⟩

theorem expSuffering_stateless {l : C.Law} (hs : ∀ s s' b, C.suffering l s b = C.suffering l s' b) (s₀ : C.State)
    (b : W.Being) : expSuffering C l b = P C * C.suffering l s₀ b := by
  unfold expSuffering P
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun s _ => by rw [hs s s₀ b]

theorem not_vPrefers_of_perBeing_fail {l l' : C.Law} {A : Finset W.Being}
    (hA : ∀ s b, b ∉ A → C.suffering l s b = C.suffering l' s b)
    (hsl : ∀ s s' b, C.suffering l s b = C.suffering l s' b) (hsl' : ∀ s s' b, C.suffering l' s b = C.suffering l' s' b)
    (hf : ∃ a, Step1Residues.Harmed C l' l a ∧
      ∀ v, Step1Residues.Spares C l' l v → expSuffering C l v < expSuffering C l' a) :
    ¬ VPrefers C l' l := by
  obtain ⟨a, ⟨s₀, hs₀, -, -⟩, hav⟩ := hf
  have : Nonempty C.State := ⟨s₀⟩
  have hP := P_pos (C := C)

  set σ : W.Being → ℝ := fun b => C.suffering l s₀ b with hσ
  set σ' : W.Being → ℝ := fun b => C.suffering l' s₀ b with hσ'
  have haA : a ∈ A := by
    by_contra h
    rw [hA s₀ a h] at hs₀
    exact lt_irrefl _ hs₀
  have key : ∀ v, σ' v < σ v → σ v < σ' a := by
    intro v hv
    have h1 : Step1Residues.Spares C l' l v := by
      unfold Step1Residues.Spares
      rw [expSuffering_stateless hsl' s₀, expSuffering_stateless hsl s₀]
      exact mul_lt_mul_of_pos_left hv hP
    have h2 := hav v h1
    rw [expSuffering_stateless hsl s₀, expSuffering_stateless hsl' s₀] at h2
    exact lt_of_mul_lt_mul_left h2 hP.le
  set F := A.filter (fun b => σ b < σ' a) with hF
  have hFne : F.Nonempty := ⟨a, Finset.mem_filter.2 ⟨haA, hs₀⟩⟩
  set t := F.sup' hFne σ with ht
  have htlt : t < σ' a := (Finset.sup'_lt_iff hFne).2 fun b hb => (Finset.mem_filter.1 hb).2
  have hle_t : ∀ b ∈ F, σ b ≤ t := fun b hb => Finset.le_sup' σ hb

  have hterm : ∀ b ∈ A, min (- σ' b) (-t) ≤ min (- σ b) (-t) := by
    intro b hb
    by_cases hlt : σ b < σ' a
    · have : σ b ≤ t := hle_t b (Finset.mem_filter.2 ⟨hb, hlt⟩)
      rw [min_eq_right (by linarith : -t ≤ -σ b)]
      exact min_le_right _ _
    · have hb' : σ b ≤ σ' b := by
        by_contra h
        exact hlt (key b (not_le.1 h))
      exact min_le_min_right _ (by linarith)
  have hterma : min (- σ' a) (-t) < min (- σ a) (-t) := by
    have : σ a ≤ t := hle_t a (Finset.mem_filter.2 ⟨haA, hs₀⟩)
    rw [min_eq_right (by linarith : -t ≤ -σ a), min_eq_left (by linarith : -σ' a ≤ -t)]
    linarith
  intro h
  rw [vPrefers_iff_aval (A := A) (fun s b hb => (hA s b hb).symm)] at h
  have h1 := h (fun z => min z (-t)) (chooser_min _)
  have hw : ∀ s b, 0 ≤ C.prob s * C.chance b := fun s b => (mul_pos (C.prob_pos s) (C.chance_pos b)).le
  have h2 : aval C A (fun z => min z (-t)) (negS C l') < aval C A (fun z => min z (-t)) (negS C l) := by
    unfold aval
    refine Finset.sum_lt_sum (fun s _ => Finset.sum_le_sum fun b hb => ?_) ⟨s₀, C.mem_states s₀, ?_⟩
    · refine mul_le_mul_of_nonneg_left ?_ (hw s b)
      simp only [negS]
      rw [hsl s s₀ b, hsl' s s₀ b]
      exact hterm b hb
    · refine Finset.sum_lt_sum (fun b hb => mul_le_mul_of_nonneg_left (hterm b hb) (hw s₀ b)) ⟨a, haA, ?_⟩
      exact mul_lt_mul_of_pos_left hterma (mul_pos (C.prob_pos s₀) (C.chance_pos a))
  linarith

theorem protectsExAnte_of_vPrefers {l l' : C.Law} (hf : ∀ k ∈ C.feasible, k = l' ∨ k = l) (hl : l ∈ C.feasible)
    {A : Finset W.Being} (hA : ∀ s b, b ∉ A → C.suffering l s b = C.suffering l' s b)
    (hsl : ∀ s s' b, C.suffering l s b = C.suffering l s' b) (hsl' : ∀ s s' b, C.suffering l' s b = C.suffering l' s' b)
    (h : VPrefers C l' l) : ProtectsExAnte C l' := by
  by_contra hn
  exact not_vPrefers_of_perBeing_fail hA hsl hsl' ((Step1Residues.fails_pair_iff hf hl).1 hn) h

end Cautious

section Tools

theorem two_point_le {φ : ℝ → ℝ} (hφ : Chooser φ) {x y α β c : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) (hx : 0 < x)
    (hβ : 0 ≤ β) (h : β * y ≤ α * x) :
    α * φ (c - x) + β * φ c ≤ α * φ c + β * φ (c - y) :=
  Lex.Suffering.two_point_mix hφ hy hyx hx hβ h

variable {W : World} {C : Contract W}

theorem vSuperior_asymm {l l' : C.Law} (h : VSuperior C l l') : ¬ VSuperior C l' l :=
  Contract.vSuperior_asymm (C := C) (l := l) (l' := l') h

theorem vSuperior_irrefl (l : C.Law) : ¬ VSuperior C l l :=
  Contract.vSuperior_irrefl (C := C) l

theorem not_vSuperior_of_eq {l l' : C.Law} (h : ∀ s b, C.suffering l s b = C.suffering l' s b) :
    ¬ VSuperior C l l' := by
  rintro ⟨-, φ, -, h2⟩
  obtain ⟨T, hT⟩ := h2.exists
  have : negS C l = negS C l' := by funext s b; simp only [negS, h s b]
  rw [this] at hT
  exact lt_irrefl _ hT

theorem filterOr_congr {S : Set C.Law} {P Q : C.Law → Prop} (h : ∀ l, P l ↔ Q l) : filterOr C S P = filterOr C S Q := by
  have : P = Q := funext fun l => propext (h l)
  rw [this]

theorem stepsAfter_singleton (I : Institutions C) (t : ℝ) (l : C.Law) : stepsAfter C I t {l} = {l} := by
  unfold stepsAfter
  simp only [StepOrder.filterOr_singleton]

theorem step6_pair {V : Finset W.Being} {l l' : C.Law} (huniv : ∀ k, k = l ∨ k = l') (hm : 0 < margin C V l l') :
    step6 C V Set.univ = {l} := by
  have hll : margin C V l l = 0 := by have := margin_swap (C := C) V l l; linarith
  have hunb : Unbeaten C V Set.univ l := by
    intro k _
    rcases huniv k with rfl | rfl
    · rw [hll]; exact lt_irrefl 0
    · rw [margin_swap]; linarith
  ext k
  constructor
  · rintro ⟨-, hk | hk⟩
    · rcases huniv k with rfl | rfl
      · rfl
      · exact absurd (hk l trivial) (not_not.2 hm)
    · exact absurd hunb (hk l trivial)
  · intro hk
    rw [Set.mem_singleton_iff] at hk
    subst hk
    exact ⟨trivial, Or.inl hunb⟩

theorem step6_tie {V : Finset W.Being} {l l' : C.Law} (huniv : ∀ k, k = l ∨ k = l') (hm : margin C V l l' = 0) :
    step6 C V Set.univ = Set.univ := by
  have hll : margin C V l l = 0 := by have := margin_swap (C := C) V l l; linarith
  have hl'l' : margin C V l' l' = 0 := by have := margin_swap (C := C) V l' l'; linarith
  have hml' : margin C V l' l = 0 := by rw [margin_swap, hm, neg_zero]
  refine StepOrder.filterOr_idle fun k _ k' _ => ?_
  rcases huniv k with rfl | rfl <;> rcases huniv k' with rfl | rfl
  · rw [hll]; exact lt_irrefl 0
  · rw [hml']; exact lt_irrefl 0
  · rw [hm]; exact lt_irrefl 0
  · rw [hl'l']; exact lt_irrefl 0

end Tools

section Small

open Suffering

variable {B : Type} [Fintype B]

noncomputable def sval (S : Spec B) (φ : ℝ → ℝ) (l : S.Law) : ℝ :=
  ∑ s : Fin 2, ∑ x : B, (if S.kind x = .animal then S.animalChance else 1) * φ (- S.suffering l s x)

theorem svalue_eq (S : Spec B) (T : ℕ) (φ : ℝ → ℝ) (l : S.Law) :
    valueP (contract S) T φ (negS (contract S) l) = 4 * φ 0 + sval S φ l :=
  Suffering.svalue_eq S T φ l

theorem vSuperior_iff_sval (S : Spec B) {l l' : S.Law} :
    VSuperior (contract S) l l' ↔
      (∀ φ, Chooser φ → sval S φ l' ≤ sval S φ l) ∧ ∃ φ, Chooser φ ∧ sval S φ l' < sval S φ l :=
  Suffering.vSuperior_iff_sval S

theorem superior_iff_val (S : Spec B) {l l' : S.Law} :
    (contract S).Superior l l' ↔
      (∀ φ, Chooser φ → val S φ l' ≤ val S φ l) ∧ ∃ φ, Chooser φ ∧ val S φ l' < val S φ l :=
  Suffering.superior_iff_val S

theorem vSuperior_iff_superior (S : Spec B) (g : ℝ) (hg : ∀ l s x, S.goods l s x = g) {l l' : S.Law} :
    VSuperior (contract S) l l' ↔ (contract S).Superior l l' :=
  Suffering.vSuperior_iff_superior S g hg

theorem veiledProtects_of_justified (S : Spec B) (g : ℝ) (hg : ∀ l s x, S.goods l s x = g) {l : S.Law}
    (h : (contract S).Justified l) : VeiledProtects (contract S) l :=
  fun l' hl' hs => h.2 l' hl' ((vSuperior_iff_superior S g hg).1 hs)

theorem stepVeiled_idle (S : Spec B) (g : ℝ) (hg : ∀ l s x, S.goods l s x = g) :
    stepVeiled (contract S) {l | (contract S).Justified l} = {l | (contract S).Justified l} :=
  StepOrder.filterOr_idle fun _ hl => veiledProtects_of_justified S g hg hl

theorem stepsAfter_spec (S : Spec B) (t : ℝ) (X : Set S.Law) (hfl : ∀ l ∈ X, Floor (contract S) t l) :
    stepsAfter (contract S) (StepOrder.instOf S) t X = X := by
  have h2 : filterOr (contract S) X (WeighedFreedomStrict (contract S) (StepOrder.instOf S).competent
      (StepOrder.instOf S).lift) = X := StepOrder.filterOr_idle fun l _ => StepOrder.step2_all S _ l
  have h3 : filterOr (contract S) X (CheckedC (contract S) (StepOrder.instOf S).holder
      (StepOrder.instOf S).toControl) = X := by
    refine filterOr_eq_of_not ?_
    rintro ⟨l, -, hc⟩
    obtain ⟨o', ho, -⟩ := hc.1 ()
    exact ho (Control.same_refl _ _)
  have h4 : filterOr (contract S) X (fun l => EqualRightsAmong (contract S) (Alike (contract S) l) l) = X :=
    StepOrder.filterOr_idle fun l _ => fun _ _ _ _ _ _ => Iff.rfl
  unfold stepsAfter
  rw [h2, h3, h4]
  exact StepOrder.filterOr_idle hfl

theorem cascadeV_univ (S : Spec B) (g : ℝ) (hg : ∀ l s x, S.goods l s x = g) (t : ℝ)
    (hJ : ∀ l, (contract S).Justified l) (hfl : ∀ l, Floor (contract S) t l) :
    CascadeV (contract S) (StepOrder.instOf S) t = Set.univ := by
  have hJ' : {l | (contract S).Justified l} = Set.univ := Set.eq_univ_of_forall hJ
  unfold CascadeV
  rw [stepVeiled_idle S g hg, hJ']
  exact stepsAfter_spec S t _ fun l _ => hfl l

theorem cascadeV_single (S : Spec B) (t : ℝ) {l₀ : S.Law} (hJ : {l | (contract S).Justified l} = {l₀}) :
    CascadeV (contract S) (StepOrder.instOf S) t = {l₀} := by
  unfold CascadeV stepVeiled
  rw [hJ, StepOrder.filterOr_singleton, stepsAfter_singleton]

theorem expWelfare_inl' (S : Spec B) (l : S.Law) (i : Fin 2) : (contract S).expWelfare l (Sum.inl i) = 0 := by
  simp [Contract.expWelfare]

open Classical in

theorem margin_spec (S : Spec B) (l l' : S.Law) :
    margin (contract S) (Finset.univ : Finset (Fin 2 ⊕ B)) l l' =
      ∑ x : B, (if (contract S).expWelfare l' (Sum.inr x) < (contract S).expWelfare l (Sum.inr x) then
          (if S.kind x = .animal then S.animalChance else 1) else 0) -
        ∑ x : B, (if (contract S).expWelfare l (Sum.inr x) < (contract S).expWelfare l' (Sum.inr x) then
          (if S.kind x = .animal then S.animalChance else 1) else 0) := by
  unfold margin
  rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [expWelfare_inl', lt_irrefl, ite_false, Finset.sum_const_zero, zero_add, chance_inr, chanceX_inr]

end Small

structure TGData where
  m : ℕ
  n : ℕ
  x : ℝ
  y : ℝ
  g : ℝ
  m_pos : 0 < m
  n_pos : 0 < n
  y_pos : 0 < y
  y_le_x : y ≤ x
  g_nonneg : 0 ≤ g

namespace TGData

open Suffering

variable (M : TGData)

noncomputable abbrev spec : Spec (Fin M.m ⊕ Fin M.n) where
  kind _ := .human
  Law := Bool
  goods _ _ _ := M.g
  suffering l _ b := Sum.elim (fun _ => if l = true then M.x else 0) (fun _ => if l = true then 0 else M.y) b
  animalChance := 1 / 2
  cap := (M.m + M.n) * M.g
  goods_nonneg _ _ _ := M.g_nonneg
  suffering_nonneg l _ b := by
    have := M.y_pos; have := M.y_le_x
    cases b <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> split_ifs <;> linarith
  animalChance_pos := by norm_num
  animalChance_lt := by norm_num
  budget _ _ := le_of_eq (by simp)

theorem sval_true (φ : ℝ → ℝ) : sval M.spec φ true = 2 * (M.m * φ (-M.x) + M.n * φ 0) := by
  simp [sval, Fintype.sum_sum_type, Fin.sum_univ_two]
  ring

theorem sval_false (φ : ℝ → ℝ) : sval M.spec φ false = 2 * (M.m * φ 0 + M.n * φ (-M.y)) := by
  simp [sval, Fintype.sum_sum_type, Fin.sum_univ_two]
  ring

theorem m_pos' : (0 : ℝ) < M.m := by exact_mod_cast M.m_pos
theorem n_pos' : (0 : ℝ) < M.n := by exact_mod_cast M.n_pos

theorem vSuperior_false (h : M.n * M.y ≤ M.m * M.x) (hyx : M.y < M.x) : VSuperior (contract M.spec) false true := by
  rw [vSuperior_iff_sval]
  refine ⟨fun φ hφ => ?_, fun z => min z (-M.y), chooser_min _, ?_⟩
  · rw [sval_true, sval_false]
    have := two_point_le hφ (c := 0) M.y_pos.le M.y_le_x (by linarith [M.y_pos]) M.n_pos'.le h
    simp only [zero_sub] at this
    linarith
  · rw [sval_true, sval_false]
    have h1 : min (-M.x) (-M.y) = -M.x := min_eq_left (by linarith)
    have h2 : min (0 : ℝ) (-M.y) = -M.y := min_eq_right (by linarith [M.y_pos])
    have h3 : min (-M.y) (-M.y) = -M.y := min_self _
    rw [h1, h2, h3]
    nlinarith [M.m_pos', M.n_pos']

theorem not_vSuperior_true (hyx : M.y < M.x) : ¬ VSuperior (contract M.spec) true false := by
  rw [vSuperior_iff_sval]
  rintro ⟨h, -⟩
  have h0 := h (fun z => min z (-M.y)) (chooser_min _)
  rw [sval_true, sval_false] at h0
  have h1 : min (-M.x) (-M.y) = -M.x := min_eq_left (by linarith)
  have h2 : min (0 : ℝ) (-M.y) = -M.y := min_eq_right (by linarith [M.y_pos])
  have h3 : min (-M.y) (-M.y) = -M.y := min_self _
  rw [h1, h2, h3] at h0
  nlinarith [M.m_pos', M.n_pos']

theorem not_vSuperior_false (h : M.m * M.x < M.n * M.y) : ¬ VSuperior (contract M.spec) false true := by
  rw [vSuperior_iff_sval]
  rintro ⟨h0, -⟩
  have h1 := h0 id chooser_id
  rw [sval_true, sval_false] at h1
  simp only [id] at h1
  linarith

theorem goods_const : ∀ l s x, M.spec.goods l s x = M.g := fun _ _ _ => rfl

theorem split (h : M.m * M.x < M.n * M.y) (hyx : M.y < M.x) :
    (∀ l, (contract M.spec).Justified l) ∧ (∀ l, VeiledProtects (contract M.spec) l) := by
  have hJ : ∀ l, (contract M.spec).Justified l := by
    intro l
    refine ⟨Set.mem_univ _, fun l' _ hs => ?_⟩
    rw [← vSuperior_iff_superior M.spec M.g M.goods_const] at hs
    cases l <;> cases l'
    · exact vSuperior_irrefl _ hs
    · exact M.not_vSuperior_true hyx hs
    · exact M.not_vSuperior_false h hs
    · exact vSuperior_irrefl _ hs
  exact ⟨hJ, fun l => veiledProtects_of_justified M.spec M.g M.goods_const (hJ l)⟩

theorem J_false (h : M.n * M.y ≤ M.m * M.x) (hyx : M.y < M.x) :
    {l | (contract M.spec).Justified l} = ({false} : Set Bool) := by
  ext l
  constructor
  · intro hl
    cases l
    · rfl
    · exact absurd ((vSuperior_iff_superior M.spec M.g M.goods_const).1 (M.vSuperior_false h hyx))
        (hl.2 false (Set.mem_univ _))
  · intro hl
    rw [Set.mem_singleton_iff] at hl
    subst hl
    refine ⟨Set.mem_univ _, fun l' _ hs => ?_⟩
    rw [← vSuperior_iff_superior M.spec M.g M.goods_const] at hs
    cases l'
    · exact vSuperior_irrefl _ hs
    · exact M.not_vSuperior_true hyx hs

theorem floor_all {t : ℝ} (ht0 : t ≤ 0) (htx : t ≤ M.g - M.x) (l : Bool) : Floor (contract M.spec) t l := by
  refine (StepOrder.floor_iff M.spec l t).2 ⟨ht0, fun s b => ?_⟩
  have := M.y_pos; have := M.y_le_x
  cases b <;> cases l <;> simp <;> linarith

theorem expW_A (l : Bool) (i : Fin M.m) :
    (contract M.spec).expWelfare l (Sum.inr (Sum.inl i)) = 2 * M.g - (if l = true then 2 * M.x else 0) := by
  cases l <;> simp [Fin.sum_univ_two] <;> ring

theorem expW_B (l : Bool) (j : Fin M.n) :
    (contract M.spec).expWelfare l (Sum.inr (Sum.inr j)) = 2 * M.g - (if l = true then 0 else 2 * M.y) := by
  cases l <;> simp [Fin.sum_univ_two] <;> ring

theorem margin_eq (hx : 0 < M.x) :
    margin (contract M.spec) (Finset.univ : Finset (Fin 2 ⊕ (Fin M.m ⊕ Fin M.n))) true false = M.n - M.m := by
  rw [margin_spec, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hy := M.y_pos
  have c1 : ∀ i : Fin M.m, ¬ ((contract M.spec).expWelfare false (Sum.inr (Sum.inl i)) <
      (contract M.spec).expWelfare true (Sum.inr (Sum.inl i))) := fun i => by
    rw [M.expW_A, M.expW_A]; simp; linarith
  have c2 : ∀ i : Fin M.m, (contract M.spec).expWelfare true (Sum.inr (Sum.inl i)) <
      (contract M.spec).expWelfare false (Sum.inr (Sum.inl i)) := fun i => by
    rw [M.expW_A, M.expW_A]; simp; linarith
  have c3 : ∀ j : Fin M.n, (contract M.spec).expWelfare false (Sum.inr (Sum.inr j)) <
      (contract M.spec).expWelfare true (Sum.inr (Sum.inr j)) := fun j => by
    rw [M.expW_B, M.expW_B]; simp; linarith
  have c4 : ∀ j : Fin M.n, ¬ ((contract M.spec).expWelfare true (Sum.inr (Sum.inr j)) <
      (contract M.spec).expWelfare false (Sum.inr (Sum.inr j))) := fun j => by
    rw [M.expW_B, M.expW_B]; simp; linarith
  simp only [c1, c2, c3, c4, if_true, if_false]
  simp <;> ring

theorem order_veiled {t : ℝ} (ht0 : t ≤ 0) (htx : t ≤ M.g - M.x) (hyx : M.y < M.x) :
    (M.m * M.x < M.n * M.y →
      step6 (contract M.spec) (Finset.univ : Finset (Fin 2 ⊕ (Fin M.m ⊕ Fin M.n)))
        (CascadeV (contract M.spec) (StepOrder.instOf M.spec) t) = {true}) ∧
    (M.n * M.y ≤ M.m * M.x →
      step6 (contract M.spec) (Finset.univ : Finset (Fin 2 ⊕ (Fin M.m ⊕ Fin M.n)))
        (CascadeV (contract M.spec) (StepOrder.instOf M.spec) t) = {false}) := by
  constructor
  · intro h
    obtain ⟨hJ, -⟩ := M.split h hyx
    rw [cascadeV_univ M.spec M.g M.goods_const t hJ (M.floor_all ht0 htx)]
    refine step6_pair (C := contract M.spec) (l := true) (l' := false) (fun k => by cases k <;> simp) ?_
    rw [M.margin_eq (by linarith [M.y_pos])]
    have : (M.m : ℝ) < M.n := by
      by_contra hc
      have hc' : (M.n : ℝ) ≤ M.m := not_lt.1 hc
      nlinarith [M.y_pos, M.n_pos']
    linarith
  · intro h
    rw [cascadeV_single M.spec t (M.J_false h hyx)]
    unfold step6
    exact StepOrder.filterOr_singleton _ _

theorem twoSided : Step1Residues.TwoSided (contract M.spec) true false :=
  ⟨fun k _ => by cases k <;> simp, Set.mem_univ _, Set.mem_univ _, fun b => by
    have := M.y_pos; have := M.y_le_x
    rcases b with i | b
    · left; intro s; simp
    · rcases b with i | j
      · left; intro s; simp; linarith
      · right; intro s; simp; linarith⟩

theorem expS (l : Bool) (b : Fin 2 ⊕ (Fin M.m ⊕ Fin M.n)) : expSuffering (contract M.spec) l b =
    Sum.elim (fun _ => 0) (Sum.elim (fun _ => if l = true then 2 * M.x else 0)
      (fun _ => if l = true then 0 else 2 * M.y)) b := by
  rcases b with i | b
  · simp
  · rcases b with i | j <;> cases l <;> simp [Fin.sum_univ_two] <;> ring

theorem spares_ft {b : Fin 2 ⊕ (Fin M.m ⊕ Fin M.n)} (hb : Step1Residues.Spares (contract M.spec) false true b) :
    expSuffering (contract M.spec) true b = 2 * M.x := by
  unfold Step1Residues.Spares at hb
  rw [M.expS, M.expS] at hb
  rw [M.expS]
  rcases b with i | b
  · simp at hb
  · rcases b with i | j
    · simp
    · simp at hb; linarith [M.y_pos]

theorem spares_tf {b : Fin 2 ⊕ (Fin M.m ⊕ Fin M.n)} (hb : Step1Residues.Spares (contract M.spec) true false b) :
    expSuffering (contract M.spec) false b = 2 * M.y := by
  unfold Step1Residues.Spares at hb
  rw [M.expS, M.expS] at hb
  rw [M.expS]
  rcases b with i | b
  · simp at hb
  · rcases b with i | j
    · simp at hb; linarith [M.y_le_x, M.y_pos]
    · simp

theorem harmed_A (hx : 0 < M.x) : Step1Residues.Harmed (contract M.spec) true false (Sum.inr (Sum.inl ⟨0, M.m_pos⟩)) :=
  ⟨0, by simp; linarith, fun h => h, by rw [M.expW_A, M.expW_A]; simp; linarith⟩

theorem harmed_B : Step1Residues.Harmed (contract M.spec) false true (Sum.inr (Sum.inr ⟨0, M.n_pos⟩)) :=
  ⟨0, by simp; linarith [M.y_pos], fun h => h, by rw [M.expW_B, M.expW_B]; simp; linarith [M.y_pos]⟩

theorem cascade_core_split (h : M.m * M.x < M.n * M.y) (hyx : M.y < M.x) :
    SettledFamilies.stepP5 (contract M.spec) = {false} := by
  have hJ : {l | (contract M.spec).Justified l} = ({true, false} : Set Bool) := by
    ext l; simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun _ => by cases l <;> simp, fun _ => (M.split h hyx).1 l⟩
  have hx := M.y_pos.trans hyx
  exact (Step1Residues.two_groups_cascade M.twoSided hJ (α := 2 * M.x) (β := 2 * M.y) (fun b hb => M.spares_ft hb)
    (fun b hb => M.spares_tf hb) ⟨_, M.harmed_A hx⟩ ⟨_, M.harmed_B⟩).1 (by linarith)

theorem vSuperior_true_eq (hxy : M.x = M.y) (hmn : M.m < M.n) : VSuperior (contract M.spec) true false := by
  rw [vSuperior_iff_sval]
  have hmn' : (M.m : ℝ) < M.n := by exact_mod_cast hmn
  refine ⟨fun φ hφ => ?_, id, chooser_id, ?_⟩
  · rw [M.sval_true, M.sval_false, hxy]
    have h1 := hφ.1 (show -M.y ≤ 0 by linarith [M.y_pos])
    nlinarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hmn'.le)]
  · rw [M.sval_true, M.sval_false, hxy]
    simp only [id]
    nlinarith [M.y_pos]

theorem kill_J (hxy : M.x = M.y) (hmn : M.m < M.n) :
    {l | (contract M.spec).Justified l} = ({true} : Set Bool) := by
  have hs := M.vSuperior_true_eq hxy hmn
  ext l
  constructor
  · intro hl
    cases l
    · exact absurd ((vSuperior_iff_superior M.spec M.g M.goods_const).1 hs) (hl.2 true (Set.mem_univ _))
    · rfl
  · intro hl
    rw [Set.mem_singleton_iff] at hl
    subst hl
    refine ⟨Set.mem_univ _, fun l' _ hs' => ?_⟩
    rw [← vSuperior_iff_superior M.spec M.g M.goods_const] at hs'
    cases l'
    · exact vSuperior_asymm hs hs'
    · exact vSuperior_irrefl _ hs'

theorem danger (hxy : M.x = M.y) (hmn : M.m < M.n) (I : Institutions (contract M.spec)) (t : ℝ) :
    (VeiledProtects (contract M.spec) true ∧ ¬ VeiledProtects (contract M.spec) false) ∧
      (ProtectsExAnte (contract M.spec) true ∧ ProtectsExAnte (contract M.spec) false) ∧
      (contract M.spec).Cascade I t = {true} ∧ CascadeV (contract M.spec) (StepOrder.instOf M.spec) t = {true} := by
  have hs := M.vSuperior_true_eq hxy hmn
  refine ⟨⟨fun l' _ hs' => ?_, fun h => h true (Set.mem_univ _) hs⟩, ?_,
    Step1DefaultsB.cascade_of_single (M.kill_J hxy hmn), cascadeV_single M.spec t (M.kill_J hxy hmn)⟩
  · cases l'
    · exact vSuperior_asymm hs hs'
    · exact vSuperior_irrefl _ hs'
  · have hx : 0 < M.x := by rw [hxy]; exact M.y_pos
    refine Step1Residues.two_groups_tie M.twoSided (α := 2 * M.x) (fun b hb => M.spares_ft hb) (fun b hb => ?_)
      ⟨_, Step1Residues.TwoSided.spares M.twoSided (s := 0) (v := Sum.inr (Sum.inr ⟨0, M.n_pos⟩)) ?_⟩
      ⟨_, Step1Residues.TwoSided.spares M.twoSided.symm (s := 0) (v := Sum.inr (Sum.inl ⟨0, M.m_pos⟩)) ?_⟩
    · rw [M.spares_tf hb, hxy]
    · simp; exact M.y_pos
    · simp; exact hx

theorem danger_B41_V5 (t : ℝ)
    (bySurrender irreversible : Bool → (world M.spec.kind).Being → (world M.spec.kind).Liberty → Prop) :
    true ∉ OrderL (contract M.spec) (StepOrder.instOf M.spec) t
      (TRulesV5 (contract M.spec) (StepOrder.instOf M.spec).toLiberties bySurrender irreversible (fun _ => False)
        (fun l => l = true)) := by
  intro h
  exact (orderL_tRulesV5_mem h ⟨false, Set.mem_univ _,
    mem_paternalismRules_of_free _ (fun _ _ => trivial), fun h => h, by simp⟩).2.2 rfl

theorem danger_B41 (hxy : M.x = M.y) (hmn : M.m < M.n) (t : ℝ) :
    OrderL (contract M.spec) (StepOrder.instOf M.spec) t (TRules (contract M.spec) (fun _ => False)) = {true} := by
  rw [orderL_tRules]
  exact (M.danger hxy hmn _ t).2.2.1

end TGData

open Suffering

theorem R2_4_veiled (M : TGData) (hx : M.x = 12) (hy : M.y = 10) {t : ℝ} (ht0 : t ≤ 0) (htx : t ≤ M.g - 12) :
    ((12 : ℝ) * M.m < 10 * M.n →
      step6 (contract M.spec) Finset.univ (CascadeV (contract M.spec) (StepOrder.instOf M.spec) t) = {true}) ∧
    ((10 : ℝ) * M.n ≤ 12 * M.m →
      step6 (contract M.spec) Finset.univ (CascadeV (contract M.spec) (StepOrder.instOf M.spec) t) = {false}) := by
  have hyx : M.y < M.x := by rw [hx, hy]; norm_num
  obtain ⟨h1, h2⟩ := M.order_veiled ht0 (by rw [hx]; exact htx) hyx
  exact ⟨fun h => h1 (by rw [hx, hy]; linarith), fun h => h2 (by rw [hx, hy]; linarith)⟩

theorem R28_4_veiled (M : TGData) (hm : M.m = 1) (hx : M.x = 10) (hy : M.y = 6) {t : ℝ} (ht0 : t ≤ 0)
    (htx : t ≤ M.g - 10) :
    (2 ≤ M.n →
      step6 (contract M.spec) Finset.univ (CascadeV (contract M.spec) (StepOrder.instOf M.spec) t) = {true}) ∧
    (M.n = 1 →
      step6 (contract M.spec) Finset.univ (CascadeV (contract M.spec) (StepOrder.instOf M.spec) t) = {false}) := by
  have hyx : M.y < M.x := by rw [hx, hy]; norm_num
  obtain ⟨h1, h2⟩ := M.order_veiled ht0 (by rw [hx]; exact htx) hyx
  refine ⟨fun h => h1 ?_, fun h => h2 ?_⟩
  · have : (2 : ℝ) ≤ M.n := by exact_mod_cast h
    rw [hm, hx, hy]; push_cast; linarith
  · rw [hm, hx, hy, h]; norm_num

theorem R11_3_veiled (M : TGData) (hm : M.m = 1) (hx : M.x = 5) (hy : M.y = 2) {t : ℝ} (ht0 : t ≤ 0)
    (htx : t ≤ M.g - 5) :
    (3 ≤ M.n →
      step6 (contract M.spec) Finset.univ (CascadeV (contract M.spec) (StepOrder.instOf M.spec) t) = {true}) ∧
    (M.n ≤ 2 →
      step6 (contract M.spec) Finset.univ (CascadeV (contract M.spec) (StepOrder.instOf M.spec) t) = {false}) := by
  have hyx : M.y < M.x := by rw [hx, hy]; norm_num
  obtain ⟨h1, h2⟩ := M.order_veiled ht0 (by rw [hx]; exact htx) hyx
  refine ⟨fun h => h1 ?_, fun h => h2 ?_⟩
  · have : (3 : ℝ) ≤ M.n := by exact_mod_cast h
    rw [hm, hx, hy]; push_cast; linarith
  · have : (M.n : ℝ) ≤ 2 := by exact_mod_cast h
    rw [hm, hx, hy]; push_cast; linarith

noncomputable def R28_three : TGData := ⟨1, 3, 10, 6, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
noncomputable def R11_five : TGData := ⟨1, 5, 5, 2, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
noncomputable def R2_five_seven : TGData :=
  ⟨5, 7, 12, 10, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem R28_three_ban (t : ℝ) (ht : t ≤ 0) :
    step6 (contract R28_three.spec) Finset.univ
      (CascadeV (contract R28_three.spec) (StepOrder.instOf R28_three.spec) t) = {true} :=
  (R28_4_veiled R28_three rfl rfl rfl ht (by simp [R28_three]; linarith)).1 (by simp [R28_three])

theorem R11_five_no_offence (t : ℝ) (ht : t ≤ 0) :
    step6 (contract R11_five.spec) Finset.univ
      (CascadeV (contract R11_five.spec) (StepOrder.instOf R11_five.spec) t) = {true} :=
  (R11_3_veiled R11_five rfl rfl rfl ht (by simp [R11_five]; linarith)).1 (by simp [R11_five])

theorem R2_five_seven_convict (t : ℝ) (ht : t ≤ 0) :
    step6 (contract R2_five_seven.spec) Finset.univ
      (CascadeV (contract R2_five_seven.spec) (StepOrder.instOf R2_five_seven.spec) t) = {true} :=
  (R2_4_veiled R2_five_seven rfl rfl ht (by simp [R2_five_seven]; linarith)).1 (by norm_num [R2_five_seven])

section Rerun

theorem sm_vSuperior (M : Step1DefaultsB.SMData) : VSuperior (contract M.spec) true false := by
  refine vSuperior_of_le (A := Finset.univ) (fun s b hb => absurd (Finset.mem_univ b) hb) (fun s b => ?_)
    (s₀ := 0) (x := Sum.inr 1) ?_
  · rcases b with i | b
    · simp
    · fin_cases b <;> simp [M.d_pos.le]
  · simp [M.d_pos]

theorem sm_cascadeV_eq (M : Step1DefaultsB.SMData) :
    stepVeiled (contract M.spec) {l | (contract M.spec).Justified l} = SettledFamilies.stepP5 (contract M.spec) := by
  have hs := sm_vSuperior M
  have hP : ∀ l, VeiledProtects (contract M.spec) l ↔ ProtectsExAnte (contract M.spec) l := by
    intro l
    cases l
    · exact ⟨fun h => absurd hs (h true (Set.mem_univ _)), fun h => absurd h M.step1.2⟩
    · refine ⟨fun _ => M.step1.1, fun _ l' _ hs' => ?_⟩
      cases l'
      · exact vSuperior_asymm hs hs'
      · exact vSuperior_irrefl _ hs'
  unfold stepVeiled SettledFamilies.stepP5
  rw [filterOr_congr hP]

theorem sp_band (M : Step1DefaultsB.SPData) (hba : M.b < M.a) (h2 : M.a < 2 * M.b) {t : ℝ} (ht0 : t ≤ 0)
    (hta : t ≤ M.g - M.a) :
    SettledFamilies.stepP5 (contract M.spec) = {false} ∧
      step6 (contract M.spec) Finset.univ (CascadeV (contract M.spec) (StepOrder.instOf M.spec) t) = {true} := by
  refine ⟨(M.against_util hba h2).2, ?_⟩
  have hJ : ∀ l, (contract M.spec).Justified l := by
    intro l
    cases l
    · exact justified_of_val M.spec false fun l' hl' => by
        cases l'
        · exact absurd rfl hl'
        · exact ⟨_, chooser_min _, M.caut_false hba⟩
    · exact justified_of_val M.spec true fun l' hl' => by
        cases l'
        · exact ⟨id, chooser_id, M.util_true h2⟩
        · exact absurd rfl hl'
  have hfl : ∀ l, Floor (contract M.spec) t l := by
    intro l
    refine (StepOrder.floor_iff M.spec l t).2 ⟨ht0, fun s x => ?_⟩
    have := M.a_pos; have := M.b_pos
    fin_cases x <;> cases l <;> simp <;> linarith
  rw [cascadeV_univ M.spec M.g (fun _ _ _ => rfl) t hJ hfl]
  refine step6_pair (C := contract M.spec) (l := true) (l' := false) (fun k => by cases k <;> simp) ?_
  rw [margin_spec]
  have := M.a_pos; have := M.b_pos
  simp only [Fin.sum_univ_three, expWelfare_inr, Fin.sum_univ_two]
  norm_num
  split_ifs <;> linarith

theorem ex_band (M : Step1DefaultsB.EXData) (hru : M.r < M.u) (h2 : M.u < 2 * M.r) {t : ℝ} (ht0 : t ≤ 0)
    (htu : t ≤ M.g - M.u) :
    SettledFamilies.stepP5 (contract M.spec) = {true} ∧
      step6 (contract M.spec) Finset.univ (CascadeV (contract M.spec) (StepOrder.instOf M.spec) t) = {true} := by
  refine ⟨M.for_util hru h2, ?_⟩
  have hJ : ∀ l, (contract M.spec).Justified l := by
    intro l
    cases l
    · exact justified_of_val M.spec false fun l' hl' => by
        cases l'
        · exact absurd rfl hl'
        · exact ⟨_, chooser_min _, M.caut_false hru⟩
    · exact M.justified_true h2
  have hfl : ∀ l, Floor (contract M.spec) t l := by
    intro l
    refine (StepOrder.floor_iff M.spec l t).2 ⟨ht0, fun s x => ?_⟩
    have := M.u_pos; have := M.r_pos
    fin_cases x <;> fin_cases s <;> cases l <;> simp <;> linarith
  rw [cascadeV_univ M.spec M.g (fun _ _ _ => rfl) t hJ hfl]
  refine step6_pair (C := contract M.spec) (l := true) (l' := false) (fun k => by cases k <;> simp) ?_
  rw [margin_spec]
  have := M.u_pos; have := M.r_pos
  simp only [Fin.sum_univ_two, expWelfare_inr]
  norm_num
  split_ifs <;> linarith

theorem aw_band (M : Step1DefaultsB.AWData) (h1 : M.α * M.e < M.h) (h2 : M.h < M.e) {t : ℝ} (ht0 : t ≤ 0)
    (hte : t ≤ M.g - M.e) :
    SettledFamilies.stepP5 (contract M.spec) = {true} ∧
      step6 (contract M.spec) Finset.univ (CascadeV (contract M.spec) (StepOrder.instOf M.spec) t) = {false} := by
  refine ⟨(M.ban_in_band h1 h2).2, ?_⟩
  have hα := M.α_pos; have hα1 := M.α_lt; have hh := M.h_pos; have he := M.e_pos
  have hJ : ∀ l, (contract M.spec).Justified l := by
    intro l
    cases l
    · exact justified_of_val M.spec false fun l' hl' => by
        cases l'
        · exact absurd rfl hl'
        · refine ⟨id, chooser_id, ?_⟩
          rw [Step1DefaultsB.AWData.val_true, Step1DefaultsB.AWData.val_false]
          simp only [id]
          nlinarith
    · exact justified_of_val M.spec true fun l' hl' => by
        cases l'
        · refine ⟨fun z => min z (M.g - M.h), chooser_min _, ?_⟩
          rw [Step1DefaultsB.AWData.val_true, Step1DefaultsB.AWData.val_false]
          have e1 : min M.g (M.g - M.h) = M.g - M.h := min_eq_right (by linarith)
          have e2 : min (M.g - M.e) (M.g - M.h) = M.g - M.e := min_eq_left (by linarith)
          rw [e1, e2, min_self]
          nlinarith
        · exact absurd rfl hl'
  have hfl : ∀ l, Floor (contract M.spec) t l := by
    intro l
    refine (StepOrder.floor_iff M.spec l t).2 ⟨ht0, fun s x => ?_⟩
    fin_cases x <;> cases l <;> simp <;> linarith
  rw [cascadeV_univ M.spec M.g (fun _ _ _ => rfl) t hJ hfl]
  refine step6_pair (C := contract M.spec) (l := false) (l' := true) (fun k => by cases k <;> simp) ?_
  rw [margin_spec]
  simp only [Fin.sum_univ_two, expWelfare_inr]
  norm_num
  split_ifs <;> linarith

theorem thr_band {D H : ℝ} (hD : 0 ≤ D) (hH : 0 ≤ H) (h1 : H < 2 * D) (h2 : D < H) {t : ℝ} (htH : t ≤ -H) :
    SettledFamilies.stepP5 (contract (Step1DefaultsA.Thr.spec D H hD hH)) = {false} ∧
      step6 (contract (Step1DefaultsA.Thr.spec D H hD hH)) Finset.univ
        (CascadeV (contract (Step1DefaultsA.Thr.spec D H hD hH))
          (StepOrder.instOf (Step1DefaultsA.Thr.spec D H hD hH)) t) = Set.univ := by
  refine ⟨Step1DefaultsA.Thr.p5_not hD hH h1, ?_⟩
  have hfl : ∀ l, Floor (contract (Step1DefaultsA.Thr.spec D H hD hH)) t l := by
    intro l
    refine (StepOrder.floor_iff (Step1DefaultsA.Thr.spec D H hD hH) l t).2 ⟨by linarith, fun s x => ?_⟩
    fin_cases x <;> fin_cases s <;> cases l <;> simp <;> linarith
  rw [cascadeV_univ (Step1DefaultsA.Thr.spec D H hD hH) 0 (fun _ _ _ => rfl) t (Step1DefaultsA.Thr.both_justified hD hH h1 h2) hfl]
  refine step6_tie (C := contract (Step1DefaultsA.Thr.spec D H hD hH)) (l := true) (l' := false)
    (fun k => by cases k <;> simp) ?_
  rw [margin_spec]
  simp only [Fin.sum_univ_two, expWelfare_inr]
  norm_num
  split_ifs <;> linarith

theorem spread_band {D H : ℝ} (hD : 0 ≤ D) (hH : 0 ≤ H) (h1 : H < D) (h2 : D < 2 * H) {t : ℝ} (htD : t ≤ -D) :
    SettledFamilies.stepP5 (contract (Step1DefaultsA.Spread.spec D H hD hH)) = {false} ∧
      step6 (contract (Step1DefaultsA.Spread.spec D H hD hH)) Finset.univ
        (CascadeV (contract (Step1DefaultsA.Spread.spec D H hD hH))
          (StepOrder.instOf (Step1DefaultsA.Spread.spec D H hD hH)) t) = {true} := by
  refine ⟨(Step1DefaultsA.Spread.deep_split_p5 hD hH h1 h2).2, ?_⟩
  have hJ : ∀ l, (contract (Step1DefaultsA.Spread.spec D H hD hH)).Justified l := by
    intro l
    cases l
    · exact justified_of_val (Step1DefaultsA.Spread.spec D H hD hH) false fun l' hl' => by
        cases l'
        · exact absurd rfl hl'
        · refine ⟨fun z => min z (-H), chooser_min _, ?_⟩
          rw [Step1DefaultsA.Spread.val_true, Step1DefaultsA.Spread.val_false]
          have e1 : min (-D) (-H) = -D := min_eq_left (by linarith)
          have e2 : min (0 : ℝ) (-H) = -H := min_eq_right (by linarith)
          rw [e1, e2, min_self]
          linarith
    · exact justified_of_val (Step1DefaultsA.Spread.spec D H hD hH) true fun l' hl' => by
        cases l'
        · exact ⟨id, chooser_id, Step1DefaultsA.Spread.util_prefers_act hD hH h2⟩
        · exact absurd rfl hl'
  have hfl : ∀ l, Floor (contract (Step1DefaultsA.Spread.spec D H hD hH)) t l := by
    intro l
    refine (StepOrder.floor_iff (Step1DefaultsA.Spread.spec D H hD hH) l t).2 ⟨by linarith, fun s x => ?_⟩
    fin_cases x <;> fin_cases s <;> cases l <;> simp <;> linarith
  rw [cascadeV_univ (Step1DefaultsA.Spread.spec D H hD hH) 0 (fun _ _ _ => rfl) t hJ hfl]
  refine step6_pair (C := contract (Step1DefaultsA.Spread.spec D H hD hH)) (l := true) (l' := false)
    (fun k => by cases k <;> simp) ?_
  rw [margin_spec]
  simp only [Fin.sum_univ_three, expWelfare_inr, Fin.sum_univ_two]
  norm_num
  split_ifs <;> linarith

theorem w1_all (l : Bool) : VeiledProtects (contract StepOrder.W1.spec) l :=
  fun l' _ => not_vSuperior_of_eq fun s b => by cases b <;> rfl

theorem w2_same : VeiledProtects (contract StepOrder.W2.spec) true ∧ ¬ VeiledProtects (contract StepOrder.W2.spec) false := by
  have hs : VSuperior (contract StepOrder.W2.spec) true false := by
    rw [vSuperior_iff_sval]
    refine ⟨fun φ hφ => ?_, id, chooser_id, ?_⟩
    · have := hφ.1 (show (-5 : ℝ) ≤ -2 by norm_num)
      simp [sval, Fin.sum_univ_two]
      linarith
    · simp [sval, Fin.sum_univ_two]
      norm_num
  refine ⟨fun l' _ hs' => ?_, fun h => h true (Set.mem_univ _) hs⟩
  cases l'
  · exact vSuperior_asymm hs hs'
  · exact vSuperior_irrefl _ hs'

theorem w3_same : VeiledProtects (contract StepOrder.W3.spec) false ∧ ¬ VeiledProtects (contract StepOrder.W3.spec) true := by
  have hs : VSuperior (contract StepOrder.W3.spec) false true := by
    refine vSuperior_of_le (A := Finset.univ) (fun s b hb => absurd (Finset.mem_univ b) hb) (fun s b => ?_)
      (s₀ := 0) (x := Sum.inr 1) ?_
    · rcases b with i | b
      · simp
      · fin_cases b <;> simp
    · simp
  refine ⟨fun l' _ hs' => ?_, fun h => h false (Set.mem_univ _) hs⟩
  cases l'
  · exact vSuperior_irrefl _ hs'
  · exact vSuperior_asymm hs hs'

theorem w4_same : VeiledProtects StepOrder.W4.soc true ∧ ¬ VeiledProtects StepOrder.W4.soc false := by
  have hs : VSuperior (contract StepOrder.W4.spec) true false := by
    rw [vSuperior_iff_sval]
    refine ⟨fun φ hφ => ?_, id, chooser_id, ?_⟩
    · have := two_point_le hφ (c := 0) (x := 4) (y := 1) (α := 1) (β := 2) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      simp [sval, Fin.sum_univ_two]
      norm_num at this
      linarith
    · simp [sval, Fin.sum_univ_two]
      norm_num
  have hs' : VSuperior StepOrder.W4.soc true false := hs
  refine ⟨fun l' _ h => ?_, fun h => h true (Set.mem_univ _) hs'⟩
  cases l'
  · exact vSuperior_asymm hs' h
  · exact vSuperior_irrefl _ h

noncomputable abbrev riskSpec : Spec (Fin 3) where
  kind _ := .human
  Law := Bool
  goods _ _ _ := 0
  suffering l s x := if l = true then (if s = 0 ∧ x ≠ 2 then 10 else 0) else (if x = 2 then 6 else 0)
  animalChance := 1 / 2
  cap := 0
  goods_nonneg _ _ _ := le_rfl
  suffering_nonneg _ _ _ := by split_ifs <;> norm_num
  animalChance_pos := by norm_num
  animalChance_lt := by norm_num
  budget _ _ := by simp

theorem risk_reversal :
    (ProtectsExAnte (contract riskSpec) true ∧ ¬ ProtectsExAnte (contract riskSpec) false) ∧
      VSuperior (contract riskSpec) false true := by
  have hf : ∀ k ∈ (contract riskSpec).feasible, k = true ∨ k = false := fun k _ => by cases k <;> simp
  have hf' : ∀ k ∈ (contract riskSpec).feasible, k = false ∨ k = true := fun k _ => by cases k <;> simp
  have hE : ∀ b, expSuffering (contract riskSpec) true b ≤ 10 := by
    intro b
    rcases b with i | x
    · simp
    · fin_cases x <;> simp [Fin.sum_univ_two]
  refine ⟨⟨(Step1Residues.protects_pair_iff hf (Set.mem_univ _)).2 fun a _ => ⟨Sum.inr 2, ?_, ?_⟩,
    (Step1Residues.fails_pair_iff hf' (Set.mem_univ _)).2 ⟨Sum.inr 2, ⟨0, ?_, fun h => h, ?_⟩, fun v _ => ?_⟩⟩, ?_⟩
  · unfold Step1Residues.Spares; simp [Fin.sum_univ_two]
  · refine (hE a).trans ?_; simp [Fin.sum_univ_two]; norm_num
  · simp
  · simp [Fin.sum_univ_two]
  · refine lt_of_le_of_lt (hE v) ?_; simp [Fin.sum_univ_two]; norm_num
  · rw [vSuperior_iff_sval]
    refine ⟨fun φ hφ => ?_, id, chooser_id, ?_⟩
    · have := hφ.1 (show (-10 : ℝ) ≤ -6 by norm_num)
      simp [sval, Fin.sum_univ_two, Fin.sum_univ_three]
      linarith
    · simp [sval, Fin.sum_univ_two, Fin.sum_univ_three]
      norm_num

noncomputable abbrev unevenSpec : Spec (Fin 7) where
  kind _ := .human
  Law := Bool
  goods _ _ _ := 0
  suffering l _ x := if l = true then (if x = 0 then 100 else if x.val ≤ 3 then 1 else 0)
    else (if 4 ≤ x.val then 37 else 0)
  animalChance := 1 / 2
  cap := 0
  goods_nonneg _ _ _ := le_rfl
  suffering_nonneg _ _ _ := by split_ifs <;> norm_num
  animalChance_pos := by norm_num
  animalChance_lt := by norm_num
  budget _ _ := by simp

theorem uneven_majority {t : ℝ} (ht : t ≤ -100) :
    Suffering.val unevenSpec id true > Suffering.val unevenSpec id false ∧
      step6 (contract unevenSpec) Finset.univ (CascadeV (contract unevenSpec) (StepOrder.instOf unevenSpec) t) =
        {false} := by
  have hvt : ∀ φ : ℝ → ℝ, Suffering.val unevenSpec φ true = 2 * (φ (-100) + 3 * φ (-1) + 3 * φ 0) := by
    intro φ; simp [Suffering.val, Fin.sum_univ_two, Fin.sum_univ_succ]; ring
  have hvf : ∀ φ : ℝ → ℝ, Suffering.val unevenSpec φ false = 2 * (4 * φ 0 + 3 * φ (-37)) := by
    intro φ; simp [Suffering.val, Fin.sum_univ_two, Fin.sum_univ_succ]; ring
  refine ⟨by rw [hvt, hvf]; norm_num, ?_⟩
  have hJ : ∀ l, (contract unevenSpec).Justified l := by
    intro l
    cases l
    · exact justified_of_val unevenSpec false fun l' hl' => by
        cases l'
        · exact absurd rfl hl'
        · refine ⟨fun z => min z (-37), chooser_min _, ?_⟩
          rw [hvt, hvf]; norm_num
    · exact justified_of_val unevenSpec true fun l' hl' => by
        cases l'
        · exact ⟨id, chooser_id, by rw [hvt, hvf]; norm_num⟩
        · exact absurd rfl hl'
  have hfl : ∀ l, Floor (contract unevenSpec) t l := by
    intro l
    refine (StepOrder.floor_iff unevenSpec l t).2 ⟨by linarith, fun s x => ?_⟩
    fin_cases x <;> cases l <;> simp <;> linarith
  rw [cascadeV_univ unevenSpec 0 (fun _ _ _ => rfl) t hJ hfl]
  refine step6_pair (C := contract unevenSpec) (l := false) (l' := true) (fun k => by cases k <;> simp) ?_
  rw [margin_spec]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, expWelfare_inr, Fin.sum_univ_two]
  norm_num [Fin.ext_iff]

end Rerun

section Exists

variable {W : World} {C : Contract W}

theorem vSuperior_trans {l₁ l₂ l₃ : C.Law} (h₁ : VSuperior C l₁ l₂) (h₂ : VSuperior C l₂ l₃) : VSuperior C l₁ l₃ :=
  Contract.vSuperior_trans (C := C) (l₁ := l₁) (l₂ := l₂) (l₃ := l₃) h₁ h₂

theorem exists_veiledProtects (hfin : C.feasible.Finite) (hne : C.feasible.Nonempty) :
    ∃ l ∈ C.feasible, VeiledProtects C l := by
  have : Finite C.feasible := hfin.to_subtype
  let r : C.feasible → C.feasible → Prop := fun a b => VSuperior C a.1 b.1
  have hirr : Std.Irrefl r := ⟨fun a => vSuperior_irrefl a.1⟩
  have htr : IsTrans C.feasible r := ⟨fun a b c hab hbc => vSuperior_trans hab hbc⟩
  have wf : WellFounded r := Finite.wellFounded_of_trans_of_irrefl r
  obtain ⟨l₀, hl₀⟩ := hne
  obtain ⟨m, -, hm⟩ := wf.has_min Set.univ ⟨⟨l₀, hl₀⟩, trivial⟩
  exact ⟨m.1, m.2, fun l' hl' hs => hm ⟨l', hl'⟩ trivial hs⟩

theorem veiled_pair {l l' : C.Law} (hf : ∀ k ∈ C.feasible, k = l ∨ k = l') (hl' : l' ∈ C.feasible) :
    VeiledProtects C l ↔ ¬ VSuperior C l' l := by
  refine ⟨fun h => h l' hl', fun h k hk hs => ?_⟩
  rcases hf k hk with rfl | rfl
  · exact vSuperior_irrefl _ hs
  · exact h hs

theorem bystander_example_veiled :
    ProtectsAnyone (contract Bystander.spec) true ∧ ¬ VeiledProtects (contract Bystander.spec) true := by
  refine ⟨Bystander.bystander_example.1, bystander_fails (l' := false) (Set.mem_univ _) (A := Finset.univ)
    (fun s b hb => absurd (Finset.mem_univ b) hb) (fun s b => ?_) (s₀ := 0) (x := Sum.inr 0) ?_⟩
  · rcases b with i | b
    · simp
    · fin_cases b <;> simp
  · simp

end Exists

end Step1Veiled
end Lex
