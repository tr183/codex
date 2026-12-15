import Lex.Axioms
import Lex.General.Shared

open Finset Filter

namespace Lex
namespace AdmittedPriors

alias le_zero_of_forall_pos := General.Shared.le_zero_of_forall_pos

variable {W : World} (C : Contract W)

noncomputable def valueP (p : C.State → ℝ) (T : ℕ) (φ : ℝ → ℝ) (l : C.Law) : ℝ :=
  ∑ s ∈ C.states, ∑ b ∈ W.upto T, p s * C.chance b * φ (C.welfare l s b)

theorem valueP_prob : valueP C C.prob = C.value := rfl

noncomputable def sv (T : ℕ) (φ : ℝ → ℝ) (l : C.Law) (s : C.State) : ℝ :=
  ∑ b ∈ W.upto T, C.chance b * φ (C.welfare l s b)

theorem valueP_eq (p : C.State → ℝ) (T : ℕ) (φ : ℝ → ℝ) (l : C.Law) :
    valueP C p T φ l = ∑ s ∈ C.states, p s * sv C T φ l s := by
  unfold valueP sv
  refine sum_congr rfl fun s _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun b _ => by ring

def PrefersP (p : C.State → ℝ) (l l' : C.Law) : Prop :=
  ∀ᶠ T in atTop, ∀ φ, Chooser φ → valueP C p T φ l' ≤ valueP C p T φ l

def SuperiorP (p : C.State → ℝ) (l l' : C.Law) : Prop :=
  PrefersP C p l l' ∧ ∃ φ, Chooser φ ∧ ∀ᶠ T in atTop, valueP C p T φ l' < valueP C p T φ l

def JustifiedP (p : C.State → ℝ) (l : C.Law) : Prop :=
  l ∈ C.feasible ∧ ∀ l' ∈ C.feasible, ¬ SuperiorP C p l' l

theorem superiorP_prob {l l' : C.Law} : SuperiorP C C.prob l l' ↔ C.Superior l l' := Iff.rfl

theorem justifiedP_prob {l : C.Law} : JustifiedP C C.prob l ↔ C.Justified l := Iff.rfl

variable {Θ : Type*}

def Beats (A : Finset Θ) (p : Θ → C.State → ℝ) (l l' : C.Law) : Prop :=
  (∀ᶠ T in atTop, ∀ θ ∈ A, ∀ φ, Chooser φ → valueP C (p θ) T φ l' ≤ valueP C (p θ) T φ l) ∧
    ∃ θ ∈ A, ∃ φ, Chooser φ ∧ ∀ᶠ T in atTop, valueP C (p θ) T φ l' < valueP C (p θ) T φ l

def JustifiedAcross (A : Finset Θ) (p : Θ → C.State → ℝ) (l : C.Law) : Prop :=
  l ∈ C.feasible ∧ ∀ l' ∈ C.feasible, ¬ Beats C A p l' l

def Split (A : Finset Θ) (p : Θ → C.State → ℝ) (l l' : C.Law) : Prop :=
  ¬ Beats C A p l l' ∧ ¬ Beats C A p l' l

def mix (A : Finset Θ) (p : Θ → C.State → ℝ) (π : Θ → ℝ) : C.State → ℝ := fun s => ∑ θ ∈ A, π θ * p θ s

def FullSupport (A : Finset Θ) (π : Θ → ℝ) : Prop := ∀ θ ∈ A, 0 < π θ

theorem valueP_mix (A : Finset Θ) (p : Θ → C.State → ℝ) (π : Θ → ℝ) (T : ℕ) (φ : ℝ → ℝ) (l : C.Law) :
    valueP C (mix C A p π) T φ l = ∑ θ ∈ A, π θ * valueP C (p θ) T φ l := by
  simp only [valueP_eq, mix]
  calc ∑ s ∈ C.states, (∑ θ ∈ A, π θ * p θ s) * sv C T φ l s
      = ∑ s ∈ C.states, ∑ θ ∈ A, π θ * (p θ s * sv C T φ l s) :=
        sum_congr rfl fun s _ => by rw [sum_mul]; exact sum_congr rfl fun θ _ => by ring
    _ = ∑ θ ∈ A, ∑ s ∈ C.states, π θ * (p θ s * sv C T φ l s) := sum_comm
    _ = ∑ θ ∈ A, π θ * ∑ s ∈ C.states, p θ s * sv C T φ l s := sum_congr rfl fun θ _ => by rw [mul_sum]

theorem mix_nonneg_iff [DecidableEq Θ] (A : Finset Θ) (d : Θ → ℝ) :
    (∀ π, FullSupport A π → 0 ≤ ∑ θ ∈ A, π θ * d θ) ↔ ∀ θ ∈ A, 0 ≤ d θ := by
  constructor
  · intro h θ₀ hθ₀
    have key : ∀ ε : ℝ, 0 < ε → -d θ₀ ≤ ε * ∑ θ ∈ A.erase θ₀, d θ := by
      intro ε hε
      have hs := h (fun θ => if θ = θ₀ then 1 else ε) (fun θ _ => by beta_reduce; split_ifs <;> linarith)
      rw [← add_sum_erase A _ hθ₀] at hs
      have e : ∑ θ ∈ A.erase θ₀, (if θ = θ₀ then (1 : ℝ) else ε) * d θ = ε * ∑ θ ∈ A.erase θ₀, d θ := by
        rw [mul_sum]
        exact sum_congr rfl fun θ hθ => by rw [if_neg (ne_of_mem_erase hθ)]
      rw [e] at hs
      simp only [if_true, one_mul] at hs
      linarith
    have := le_zero_of_forall_pos key
    linarith
  · intro h π hπ
    exact sum_nonneg fun θ hθ => mul_nonneg (hπ θ hθ).le (h θ hθ)

theorem mix_sub (A : Finset Θ) (p : Θ → C.State → ℝ) (π : Θ → ℝ) (T : ℕ) (φ : ℝ → ℝ) (l l' : C.Law) :
    valueP C (mix C A p π) T φ l - valueP C (mix C A p π) T φ l' =
      ∑ θ ∈ A, π θ * (valueP C (p θ) T φ l - valueP C (p θ) T φ l') := by
  rw [valueP_mix, valueP_mix, ← sum_sub_distrib]
  exact sum_congr rfl fun θ _ => by ring

def SuperiorEveryPrior (A : Finset Θ) (p : Θ → C.State → ℝ) (l l' : C.Law) : Prop :=
  (∀ᶠ T in atTop, ∀ π, FullSupport A π → ∀ φ, Chooser φ →
      valueP C (mix C A p π) T φ l' ≤ valueP C (mix C A p π) T φ l) ∧
    ∀ π, FullSupport A π → ∃ φ, Chooser φ ∧
      ∀ᶠ T in atTop, valueP C (mix C A p π) T φ l' < valueP C (mix C A p π) T φ l

theorem weakEvery_iff [DecidableEq Θ] (A : Finset Θ) (p : Θ → C.State → ℝ) (l l' : C.Law) :
    (∀ᶠ T in atTop, ∀ π, FullSupport A π → ∀ φ, Chooser φ →
      valueP C (mix C A p π) T φ l' ≤ valueP C (mix C A p π) T φ l) ↔
    ∀ᶠ T in atTop, ∀ θ ∈ A, ∀ φ, Chooser φ → valueP C (p θ) T φ l' ≤ valueP C (p θ) T φ l := by
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun T => ?_)
  constructor
  · intro h θ hθ φ hφ
    have := (mix_nonneg_iff A (fun θ => valueP C (p θ) T φ l - valueP C (p θ) T φ l')).1
      (fun π hπ => by rw [← mix_sub]; linarith [h π hπ φ hφ]) θ hθ
    linarith
  · intro h π hπ φ hφ
    have := (mix_nonneg_iff A (fun θ => valueP C (p θ) T φ l - valueP C (p θ) T φ l')).2
      (fun θ hθ => by linarith [h θ hθ φ hφ]) π hπ
    rw [← mix_sub] at this
    linarith

theorem everyPrior_of_beats [DecidableEq Θ] {A : Finset Θ} {p : Θ → C.State → ℝ} {l l' : C.Law}
    (h : Beats C A p l l') : SuperiorEveryPrior C A p l l' := by
  refine ⟨(weakEvery_iff C A p l l').2 h.1, fun π hπ => ?_⟩
  obtain ⟨θ₀, hθ₀, φ, hφ, hs⟩ := h.2
  refine ⟨φ, hφ, (h.1.and hs).mono fun T ⟨hw, hst⟩ => ?_⟩
  have : 0 < ∑ θ ∈ A, π θ * (valueP C (p θ) T φ l - valueP C (p θ) T φ l') :=
    sum_pos' (fun θ hθ => mul_nonneg (hπ θ hθ).le (by linarith [hw θ hθ φ hφ]))
      ⟨θ₀, hθ₀, mul_pos (hπ θ₀ hθ₀) (by linarith)⟩
  rw [← mix_sub] at this
  linarith

theorem frequently_of_eventually_exists (A : Finset Θ) {P : Θ → ℕ → Prop} (h : ∀ᶠ T in atTop, ∃ θ ∈ A, P θ T) :
    ∃ θ ∈ A, ∃ᶠ T in atTop, P θ T := by
  by_contra hno
  push Not at hno
  have hall : ∀ᶠ T in atTop, ∀ θ ∈ A, ¬ P θ T :=
    (Filter.eventually_all_finset A).2 fun θ hθ => hno θ hθ
  obtain ⟨T, ⟨θ, hθ, hP⟩, hn⟩ := (h.and hall).exists
  exact hn θ hθ hP

theorem frequently_of_everyPrior [DecidableEq Θ] {A : Finset Θ} {p : Θ → C.State → ℝ} {l l' : C.Law}
    (h : SuperiorEveryPrior C A p l l') :
    (∀ᶠ T in atTop, ∀ θ ∈ A, ∀ φ, Chooser φ → valueP C (p θ) T φ l' ≤ valueP C (p θ) T φ l) ∧
      ∃ θ ∈ A, ∃ φ, Chooser φ ∧ ∃ᶠ T in atTop, valueP C (p θ) T φ l' < valueP C (p θ) T φ l := by
  refine ⟨(weakEvery_iff C A p l l').1 h.1, ?_⟩
  obtain ⟨φ, hφ, hs⟩ := h.2 (fun _ => 1) (fun _ _ => one_pos)
  have hex : ∀ᶠ T in atTop, ∃ θ ∈ A, valueP C (p θ) T φ l' < valueP C (p θ) T φ l := hs.mono fun T hT => by
    rw [valueP_mix, valueP_mix] at hT
    obtain ⟨θ, hθ, hlt⟩ := exists_lt_of_sum_lt hT
    exact ⟨θ, hθ, by linarith⟩
  obtain ⟨θ, hθ, hf⟩ := frequently_of_eventually_exists A hex
  exact ⟨θ, hθ, φ, hφ, hf⟩

def Settled (A : Finset Θ) (p : Θ → C.State → ℝ) (l l' : C.Law) : Prop :=
  ∀ θ ∈ A, ∀ φ, (∀ᶠ T in atTop, valueP C (p θ) T φ l' < valueP C (p θ) T φ l) ∨
    ∀ᶠ T in atTop, ¬ valueP C (p θ) T φ l' < valueP C (p θ) T φ l

theorem beats_iff_everyPrior [DecidableEq Θ] {A : Finset Θ} {p : Θ → C.State → ℝ} {l l' : C.Law}
    (hs : Settled C A p l l') : Beats C A p l l' ↔ SuperiorEveryPrior C A p l l' := by
  refine ⟨everyPrior_of_beats C, fun h => ?_⟩
  obtain ⟨hw, θ, hθ, φ, hφ, hf⟩ := frequently_of_everyPrior C h
  refine ⟨hw, θ, hθ, φ, hφ, ?_⟩
  rcases hs θ hθ φ with he | hn
  · exact he
  · obtain ⟨T, h1, h2⟩ := (hf.and_eventually hn).exists
    exact absurd h1 h2

theorem valueP_sub (q : C.State → ℝ) (T : ℕ) (φ : ℝ → ℝ) (l l' : C.Law) :
    valueP C q T φ l - valueP C q T φ l' =
      ∑ s ∈ C.states, ∑ b ∈ W.upto T, q s * C.chance b * (φ (C.welfare l s b) - φ (C.welfare l' s b)) := by
  unfold valueP
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun s _ => ?_
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun b _ => by ring

theorem settled_of_finite_diff (A : Finset Θ) (p : Θ → C.State → ℝ) {l l' : C.Law} (S : Finset W.Being)
    (hS : ∀ s b, b ∉ S → C.welfare l s b = C.welfare l' s b) : Settled C A p l l' := by
  intro θ _ φ
  have hev : ∀ᶠ T in atTop, ∀ b ∈ S, W.gen b ≤ T :=
    (Filter.eventually_all_finset S).2 fun b _ => eventually_ge_atTop (W.gen b)
  set c := ∑ s ∈ C.states, ∑ b ∈ S, p θ s * C.chance b * (φ (C.welfare l s b) - φ (C.welfare l' s b)) with hc
  have hconst : ∀ᶠ T in atTop, valueP C (p θ) T φ l - valueP C (p θ) T φ l' = c := hev.mono fun T hT => by
    rw [valueP_sub, hc]
    refine sum_congr rfl fun s _ => ?_
    refine (sum_subset (fun b hb => W.mem_upto.2 (hT b hb)) fun b _ hb => ?_).symm
    rw [hS s b hb, sub_self, mul_zero]
  by_cases h0 : 0 < c
  · exact Or.inl (hconst.mono fun T hT => by linarith)
  · exact Or.inr (hconst.mono fun T hT => by intro hlt; linarith)

theorem beats_singleton_iff (θ₀ : Θ) (p : Θ → C.State → ℝ) (l l' : C.Law) [DecidableEq Θ] :
    Beats C {θ₀} p l l' ↔ SuperiorP C (p θ₀) l l' := by
  simp [Beats, SuperiorP, PrefersP]

theorem justifiedAcross_singleton_iff [DecidableEq Θ] (θ₀ : Θ) (p : Θ → C.State → ℝ) (hp : p θ₀ = C.prob)
    (l : C.Law) : JustifiedAcross C {θ₀} p l ↔ C.Justified l := by
  unfold JustifiedAcross Contract.Justified
  simp only [beats_singleton_iff, hp]
  rfl

theorem justifiedAcross_of_forall {A : Finset Θ} {p : Θ → C.State → ℝ} {l : C.Law} (hl : l ∈ C.feasible)
    (h : ∀ θ ∈ A, JustifiedP C (p θ) l) : JustifiedAcross C A p l := by
  refine ⟨hl, fun l' hl' hb => ?_⟩
  obtain ⟨hw, θ, hθ, φ, hφ, hs⟩ := hb
  exact (h θ hθ).2 l' hl' ⟨hw.mono fun T hT ψ hψ => hT θ hθ ψ hψ, φ, hφ, hs⟩

theorem split_of_rejected_somewhere {A : Finset Θ} {p : Θ → C.State → ℝ} {l l' : C.Law}
    (hJ : JustifiedAcross C A p l) (hl' : l' ∈ C.feasible) {θ₁ : Θ} (hθ₁ : θ₁ ∈ A)
    (hrej : SuperiorP C (p θ₁) l' l) : Split C A p l l' := by
  refine ⟨fun hb => ?_, hJ.2 l' hl'⟩
  obtain ⟨φ, hφ, hs⟩ := hrej.2
  obtain ⟨T, h1, h2⟩ := (hb.1.and hs).exists
  exact absurd (h1 θ₁ hθ₁ φ hφ) (not_le.2 h2)

theorem shared_of_beats [DecidableEq Θ] {A : Finset Θ} {p : Θ → C.State → ℝ} {l l' : C.Law}
    (h : Beats C A p l l') {π : Θ → ℝ} (hπ : FullSupport A π) : SuperiorP C (mix C A p π) l l' := by
  have he := everyPrior_of_beats C h
  exact ⟨he.1.mono fun T hT φ hφ => hT π hπ φ hφ, he.2 π hπ⟩

theorem shared_prior_decides_split :
    (∀ φ : ℝ → ℝ, Chooser φ → (1 / 2) * φ 1 + (1 / 2) * φ 0 ≤ (1 / 2) * φ 0 + (1 / 2) * φ 3) ∧
      (1 / 2 : ℝ) * 1 + (1 / 2) * 0 < (1 / 2) * 0 + (1 / 2) * 3 ∧ (id 0 : ℝ) < id 1 := by
  refine ⟨fun φ hφ => ?_, by norm_num, by norm_num⟩
  have := hφ.1 (show (1 : ℝ) ≤ 3 by norm_num)
  linarith

theorem weakAllPriors_iff_statewise (T : ℕ) (l l' : C.Law) :
    (∀ p : C.State → ℝ, (∀ s, 0 ≤ p s) → ∀ φ, Chooser φ → valueP C p T φ l' ≤ valueP C p T φ l) ↔
    ∀ s, ∀ φ, Chooser φ → sv C T φ l' s ≤ sv C T φ l s := by
  classical
  constructor
  · intro h s φ hφ
    have := h (fun t => if t = s then 1 else 0) (fun t => by split_ifs <;> norm_num) φ hφ
    simp only [valueP_eq, ite_mul, one_mul, zero_mul, sum_ite_eq', C.mem_states s, if_true] at this
    exact this
  · intro h p hp φ hφ
    rw [valueP_eq, valueP_eq]
    exact sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h s φ hφ) (hp s)

theorem monotone_standard_is_bar [Fintype Θ] (σ : Θ → ℝ) (A : Set Θ) (hne : A.Nonempty)
    (hmono : ∀ θ ∈ A, ∀ θ', σ θ ≤ σ θ' → θ' ∈ A) : ∃ c : ℝ, ∀ θ, θ ∈ A ↔ c ≤ σ θ := by
  classical
  have hfne : (A.toFinset).Nonempty := by
    obtain ⟨θ, hθ⟩ := hne
    exact ⟨θ, Set.mem_toFinset.2 hθ⟩
  refine ⟨(A.toFinset).inf' hfne σ, fun θ => ⟨fun hθ => inf'_le _ (Set.mem_toFinset.2 hθ), fun hc => ?_⟩⟩
  obtain ⟨θm, hθm, heq⟩ := exists_mem_eq_inf' hfne σ
  exact hmono θm (Set.mem_toFinset.1 hθm) θ (heq ▸ hc)

theorem weak_bar_upset [Fintype Θ] (σ : Θ → ℝ) (p : Θ → C.State → ℝ) (l l' : C.Law) {c c' : ℝ} (hcc : c ≤ c')
    (h : ∀ᶠ T in atTop, ∀ θ ∈ (Finset.univ.filter fun θ => c ≤ σ θ), ∀ φ, Chooser φ →
      valueP C (p θ) T φ l' ≤ valueP C (p θ) T φ l) :
    ∀ᶠ T in atTop, ∀ θ ∈ (Finset.univ.filter fun θ => c' ≤ σ θ), ∀ φ, Chooser φ →
      valueP C (p θ) T φ l' ≤ valueP C (p θ) T φ l :=
  h.mono fun T hT θ hθ φ hφ =>
    hT θ (Finset.mem_filter.2 ⟨Finset.mem_univ θ, hcc.trans (Finset.mem_filter.1 hθ).2⟩) φ hφ

theorem gap_example :
    (∀ a b : ℝ, 0 < a → 0 < b → ∀ T : ℕ,
      0 < a * (if Even T then 1 else 0) + b * (if Even T then 0 else 1)) ∧
      ¬ (∀ᶠ T : ℕ in atTop, (0 : ℝ) < if Even T then 1 else 0) ∧
      ¬ (∀ᶠ T : ℕ in atTop, (0 : ℝ) < if Even T then 0 else 1) := by
  refine ⟨fun a b ha hb T => by split_ifs <;> linarith, fun h => ?_, fun h => ?_⟩
  · obtain ⟨N, hN⟩ := eventually_atTop.1 h
    have := hN (2 * N + 1) (by omega)
    rw [if_neg (by rw [Nat.not_even_iff_odd]; exact odd_two_mul_add_one N)] at this
    exact lt_irrefl _ this
  · obtain ⟨N, hN⟩ := eventually_atTop.1 h
    have := hN (2 * N) (by omega)
    rw [if_pos (even_two_mul N)] at this
    exact lt_irrefl _ this

end AdmittedPriors
end Lex
