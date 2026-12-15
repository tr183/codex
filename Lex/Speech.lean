import Lex.Freedom

open Finset

namespace Lex.Speech

open Contract (superior_of_bad_harm holderValue protection othersValue weighing_identity weighedFreedom_iff
  weighedFreedomStrict_iff)

section Blackwell

variable {Θ X Y Z V A : Type*}

def Stochastic [Fintype Y] (M : X → Y → ℝ) : Prop :=
  (∀ x y, 0 ≤ M x y) ∧ ∀ x, ∑ y, M x y = 1

noncomputable def garble [Fintype X] (P : Θ → X → ℝ) (M : X → Y → ℝ) : Θ → Y → ℝ :=
  fun θ y => ∑ x, P θ x * M x y

noncomputable def kcomp [Fintype Y] (M : X → Y → ℝ) (N : Y → Z → ℝ) : X → Z → ℝ :=
  fun x z => ∑ y, M x y * N y z

theorem garble_garble [Fintype X] [Fintype Y] (P : Θ → X → ℝ) (M : X → Y → ℝ) (N : Y → Z → ℝ) :
    garble (garble P M) N = garble P (kcomp M N) := by
  funext θ z
  unfold garble kcomp
  calc ∑ y, (∑ x, P θ x * M x y) * N y z = ∑ y, ∑ x, P θ x * (M x y * N y z) :=
        Finset.sum_congr rfl fun y _ => by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun x _ => by ring
    _ = ∑ x, ∑ y, P θ x * (M x y * N y z) := Finset.sum_comm
    _ = ∑ x, P θ x * ∑ y, M x y * N y z := Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum]

theorem Stochastic.kcomp [Fintype Y] [Fintype Z] {M : X → Y → ℝ} {N : Y → Z → ℝ} (hM : Stochastic M)
    (hN : Stochastic N) : Stochastic (kcomp M N) := by
  refine ⟨fun x z => Finset.sum_nonneg fun y _ => mul_nonneg (hM.1 x y) (hN.1 y z), fun x => ?_⟩
  unfold Lex.Speech.kcomp
  rw [Finset.sum_comm]
  calc ∑ y, ∑ z, M x y * N y z = ∑ y, M x y * ∑ z, N y z :=
        Finset.sum_congr rfl fun y _ => by rw [Finset.mul_sum]
    _ = ∑ y, M x y := Finset.sum_congr rfl fun y _ => by rw [hN.2 y, mul_one]
    _ = 1 := hM.2 x

noncomputable def det [DecidableEq Y] (g : X → Y) : X → Y → ℝ :=
  fun x y => if g x = y then 1 else 0

theorem stochastic_det [Fintype Y] [DecidableEq Y] (g : X → Y) : Stochastic (det g) := by
  refine ⟨fun x y => by unfold det; split_ifs <;> norm_num, fun x => ?_⟩
  unfold det
  rw [Finset.sum_ite_eq]
  simp

noncomputable def gain [Fintype Θ] (π : Θ → ℝ) (u : A → Θ → ℝ) (P : Θ → X → ℝ) (a : A) (x : X) : ℝ :=
  ∑ θ, π θ * P θ x * u a θ

noncomputable def payoff [Fintype Θ] [Fintype X] (π : Θ → ℝ) (u : A → Θ → ℝ) (P : Θ → X → ℝ) (σ : X → A) : ℝ :=
  ∑ θ, ∑ x, π θ * P θ x * u (σ x) θ

noncomputable def best [Fintype Θ] [Fintype A] [Nonempty A] (π : Θ → ℝ) (u : A → Θ → ℝ) (P : Θ → X → ℝ)
    (x : X) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun a => gain π u P a x

noncomputable def value [Fintype Θ] [Fintype X] [Fintype A] [Nonempty A] (π : Θ → ℝ) (u : A → Θ → ℝ)
    (P : Θ → X → ℝ) : ℝ :=
  ∑ x, best π u P x

theorem payoff_eq [Fintype Θ] [Fintype X] {π : Θ → ℝ} {u : A → Θ → ℝ} {P : Θ → X → ℝ} (σ : X → A) :
    payoff π u P σ = ∑ x, gain π u P (σ x) x := by
  unfold payoff gain
  exact Finset.sum_comm

theorem gain_le_best [Fintype Θ] [Fintype A] [Nonempty A] {π : Θ → ℝ} {u : A → Θ → ℝ} {P : Θ → X → ℝ}
    (a : A) (x : X) : gain π u P a x ≤ best π u P x :=
  Finset.le_sup' (fun a => gain π u P a x) (Finset.mem_univ a)

theorem payoff_le_value [Fintype Θ] [Fintype X] [Fintype A] [Nonempty A] {π : Θ → ℝ} {u : A → Θ → ℝ}
    {P : Θ → X → ℝ} (σ : X → A) : payoff π u P σ ≤ value π u P := by
  rw [payoff_eq]
  exact Finset.sum_le_sum fun x _ => gain_le_best _ _

theorem exists_optimal [Fintype Θ] [Fintype X] [Fintype A] [Nonempty A] {π : Θ → ℝ} {u : A → Θ → ℝ}
    {P : Θ → X → ℝ} : ∃ σ : X → A, payoff π u P σ = value π u P := by
  choose σ hσ using fun x => Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := A))
    (fun a => gain π u P a x)
  refine ⟨σ, ?_⟩
  rw [payoff_eq]
  exact Finset.sum_congr rfl fun x _ => (hσ x).2.symm

theorem gain_garble [Fintype Θ] [Fintype X] {π : Θ → ℝ} {u : A → Θ → ℝ} {P : Θ → X → ℝ} (M : X → Y → ℝ)
    (a : A) (y : Y) : gain π u (garble P M) a y = ∑ x, M x y * gain π u P a x := by
  unfold gain garble
  calc ∑ θ, π θ * (∑ x, P θ x * M x y) * u a θ = ∑ θ, ∑ x, M x y * (π θ * P θ x * u a θ) :=
        Finset.sum_congr rfl fun θ _ => by
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun x _ => by ring
    _ = ∑ x, ∑ θ, M x y * (π θ * P θ x * u a θ) := Finset.sum_comm
    _ = ∑ x, M x y * ∑ θ, π θ * P θ x * u a θ := Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum]

theorem best_garble_le [Fintype Θ] [Fintype X] [Fintype Y] [Fintype A] [Nonempty A] {π : Θ → ℝ}
    {u : A → Θ → ℝ} {P : Θ → X → ℝ} {M : X → Y → ℝ} (hM : Stochastic M) (y : Y) :
    best π u (garble P M) y ≤ ∑ x, M x y * best π u P x := by
  unfold best
  refine Finset.sup'_le _ _ fun a _ => ?_
  show gain π u (garble P M) a y ≤ _
  rw [gain_garble]
  exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (gain_le_best a x) (hM.1 x y)

theorem blackwell [Fintype Θ] [Fintype X] [Fintype Y] [Fintype A] [Nonempty A] {π : Θ → ℝ} {u : A → Θ → ℝ}
    {P : Θ → X → ℝ} {M : X → Y → ℝ} (hM : Stochastic M) : value π u (garble P M) ≤ value π u P := by
  show ∑ y, best π u (garble P M) y ≤ ∑ x, best π u P x
  calc ∑ y, best π u (garble P M) y ≤ ∑ y, ∑ x, M x y * best π u P x :=
        Finset.sum_le_sum fun y _ => best_garble_le hM y
    _ = ∑ x, ∑ y, M x y * best π u P x := Finset.sum_comm
    _ = ∑ x, best π u P x := Finset.sum_congr rfl fun x _ => by rw [← Finset.sum_mul, hM.2 x, one_mul]

theorem blackwell_chooser [Fintype Θ] [Fintype X] [Fintype Y] [Fintype A] [Nonempty A] {π : Θ → ℝ}
    {u : A → Θ → ℝ} {P : Θ → X → ℝ} (φ : ℝ → ℝ) {M : X → Y → ℝ} (hM : Stochastic M) :
    value π (fun a θ => φ (u a θ)) (garble P M) ≤ value π (fun a θ => φ (u a θ)) P :=
  blackwell hM

theorem censorship_weakly_harms [Fintype Θ] [Fintype X] [Fintype Y] [Fintype A] [Nonempty A]
    (P : Θ → X → ℝ) {M : X → Y → ℝ} (hM : Stochastic M) :
    ∀ (π : Θ → ℝ) (u : A → Θ → ℝ), value π u (garble P M) ≤ value π u P :=
  fun _ _ => blackwell hM

theorem blackwell_strict [Fintype Θ] [Fintype X] [Fintype Y] [Fintype A] [Nonempty A] {π : Θ → ℝ}
    {u : A → Θ → ℝ} {P : Θ → X → ℝ} {M : X → Y → ℝ} (hM : Stochastic M) {y : Y} {x₁ x₂ : X}
    (h₁ : 0 < M x₁ y) (h₂ : 0 < M x₂ y)
    (hno : ∀ a, gain π u P a x₁ < best π u P x₁ ∨ gain π u P a x₂ < best π u P x₂) :
    value π u (garble P M) < value π u P := by
  have hy : best π u (garble P M) y < ∑ x, M x y * best π u P x := by
    obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := A))
      (fun a => gain π u (garble P M) a y)
    rw [show best π u (garble P M) y = gain π u (garble P M) a y from ha, gain_garble]
    rcases hno a with h | h
    · exact Finset.sum_lt_sum (fun x _ => mul_le_mul_of_nonneg_left (gain_le_best a x) (hM.1 x y))
        ⟨x₁, Finset.mem_univ _, mul_lt_mul_of_pos_left h h₁⟩
    · exact Finset.sum_lt_sum (fun x _ => mul_le_mul_of_nonneg_left (gain_le_best a x) (hM.1 x y))
        ⟨x₂, Finset.mem_univ _, mul_lt_mul_of_pos_left h h₂⟩
  show ∑ y, best π u (garble P M) y < ∑ x, best π u P x
  calc ∑ y', best π u (garble P M) y' < ∑ y', ∑ x, M x y' * best π u P x :=
        Finset.sum_lt_sum (fun y' _ => best_garble_le hM y') ⟨y, Finset.mem_univ _, hy⟩
    _ = ∑ x, ∑ y', M x y' * best π u P x := Finset.sum_comm
    _ = ∑ x, best π u P x := Finset.sum_congr rfl fun x _ => by rw [← Finset.sum_mul, hM.2 x, one_mul]

def bet [DecidableEq Θ] (θ₀ : Θ) (c : ℝ) : Bool → Θ → ℝ
  | true, θ => (if θ = θ₀ then 1 else 0) - c
  | false, _ => 0

noncomputable def marg [Fintype Θ] (π : Θ → ℝ) (P : Θ → X → ℝ) (x : X) : ℝ :=
  ∑ θ, π θ * P θ x

theorem gain_bet_true [Fintype Θ] [DecidableEq Θ] (π : Θ → ℝ) (P : Θ → X → ℝ) (θ₀ : Θ) (c : ℝ) (x : X) :
    gain π (bet θ₀ c) P true x = π θ₀ * P θ₀ x - c * marg π P x := by
  show ∑ θ, π θ * P θ x * ((if θ = θ₀ then 1 else 0) - c) = π θ₀ * P θ₀ x - c * ∑ θ, π θ * P θ x
  have e : ∀ θ, π θ * P θ x * ((if θ = θ₀ then 1 else 0) - c) =
      (if θ = θ₀ then π θ * P θ x else 0) - c * (π θ * P θ x) := fun θ => by split_ifs <;> ring
  rw [Finset.sum_congr rfl fun θ _ => e θ, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mul_sum]
  simp

theorem gain_bet_false [Fintype Θ] [DecidableEq Θ] (π : Θ → ℝ) (P : Θ → X → ℝ) (θ₀ : Θ) (c : ℝ) (x : X) :
    gain π (bet θ₀ c) P false x = 0 := by
  simp [gain, bet]

theorem exists_bet_strict [Fintype Θ] [Fintype X] [Fintype Y] [DecidableEq Θ] (π : Θ → ℝ) (P : Θ → X → ℝ)
    {M : X → Y → ℝ} (hM : Stochastic M) {y : Y} {x₁ x₂ : X} (h₁ : 0 < M x₁ y) (h₂ : 0 < M x₂ y)
    (hq₁ : 0 < marg π P x₁) (hq₂ : 0 < marg π P x₂) (θ₀ : Θ)
    (hpost : π θ₀ * P θ₀ x₂ * marg π P x₁ < π θ₀ * P θ₀ x₁ * marg π P x₂) :
    ∃ c, value π (bet θ₀ c) (garble P M) < value π (bet θ₀ c) P := by
  set r₁ := π θ₀ * P θ₀ x₁
  set r₂ := π θ₀ * P θ₀ x₂
  set Q₁ := marg π P x₁
  set Q₂ := marg π P x₂
  have hp : r₂ / Q₂ < r₁ / Q₁ := by
    rw [div_lt_div_iff₀ hq₂ hq₁]
    linarith
  set c := (r₁ / Q₁ + r₂ / Q₂) / 2 with hc
  have e₁ : r₁ - c * Q₁ = Q₁ * (r₁ / Q₁ - c) := by field_simp
  have e₂ : r₂ - c * Q₂ = Q₂ * (r₂ / Q₂ - c) := by field_simp
  have hg₁ : 0 < r₁ - c * Q₁ := by rw [e₁]; exact mul_pos hq₁ (by rw [hc]; linarith)
  have hg₂ : r₂ - c * Q₂ < 0 := by rw [e₂]; exact mul_neg_of_pos_of_neg hq₂ (by rw [hc]; linarith)
  refine ⟨c, blackwell_strict hM h₁ h₂ fun a => ?_⟩
  cases a
  · left
    rw [gain_bet_false]
    calc (0 : ℝ) < r₁ - c * Q₁ := hg₁
      _ = gain π (bet θ₀ c) P true x₁ := (gain_bet_true π P θ₀ c x₁).symm
      _ ≤ best π (bet θ₀ c) P x₁ := gain_le_best true x₁
  · right
    calc gain π (bet θ₀ c) P true x₂ = r₂ - c * Q₂ := gain_bet_true π P θ₀ c x₂
      _ < 0 := hg₂
      _ = gain π (bet θ₀ c) P false x₂ := (gain_bet_false π P θ₀ c x₂).symm
      _ ≤ best π (bet θ₀ c) P x₂ := gain_le_best false x₂

noncomputable def truthful : Bool → Bool → ℝ := fun θ x => if x = θ then 1 else 0

noncomputable def silence : Bool → Unit → ℝ := fun _ _ => 1

theorem silence_strict :
    ∃ c, value (fun _ => (1 / 2 : ℝ)) (bet true c) (garble truthful silence) <
      value (fun _ => (1 / 2 : ℝ)) (bet true c) truthful := by
  have hS : Stochastic silence := ⟨fun _ _ => zero_le_one, fun _ => by simp [silence]⟩
  refine exists_bet_strict _ _ hS (y := ()) (x₁ := true) (x₂ := false) one_pos one_pos ?_ ?_ true ?_
  · simp [marg, truthful]
  · simp [marg, truthful]
  · simp [marg, truthful]

def censored (keep : X → V → Bool) : X × V → Option X :=
  fun xv => if keep xv.1 xv.2 then some xv.1 else none

theorem labelling_beats_suppression [Fintype Θ] [Fintype X] [Fintype V] [DecidableEq X] (π : Θ → ℝ)
    (u : Bool → Θ → ℝ) (Pj : Θ → X × V → ℝ) (keep : X → V → Bool) :
    value π u (garble Pj (det (censored keep))) ≤ value π u Pj :=
  blackwell (stochastic_det _)

noncomputable def withVerdict (P : Θ → X → ℝ) (R : X → V → ℝ) : Θ → X × V → ℝ :=
  fun θ xv => P θ xv.1 * R xv.1 xv.2

noncomputable def verdictK [DecidableEq X] (R : X → V → ℝ) : X → X × V → ℝ :=
  fun x xv => if x = xv.1 then R x xv.2 else 0

theorem withVerdict_eq [Fintype X] [DecidableEq X] (P : Θ → X → ℝ) (R : X → V → ℝ) :
    withVerdict P R = garble P (verdictK R) := by
  funext θ xv
  unfold withVerdict garble verdictK
  simp only [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq']
  simp

theorem Stochastic.verdictK [Fintype X] [Fintype V] [DecidableEq X] {R : X → V → ℝ} (hR : Stochastic R) :
    Stochastic (verdictK R) := by
  refine ⟨fun x xv => by unfold Lex.Speech.verdictK; split_ifs <;> simp [hR.1], fun x => ?_⟩
  unfold Lex.Speech.verdictK
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [Finset.sum_ite_eq]
  simp [hR.2 x]

theorem fallible_censor [Fintype Θ] [Fintype X] [Fintype V] [DecidableEq X] (π : Θ → ℝ) (u : Bool → Θ → ℝ)
    (P : Θ → X → ℝ) {R : X → V → ℝ} (hR : Stochastic R) (keep : X → V → Bool) :
    value π u (garble (withVerdict P R) (det (censored keep))) ≤ value π u P := by
  rw [withVerdict_eq, garble_garble]
  exact blackwell (hR.verdictK.kcomp (stochastic_det _))

end Blackwell

section Censor

variable {W : World} {C : Contract W}

structure InterestedCensor (C : Contract W) (l l' : C.Law) (k t : W.Being) : Prop where
  censor_actor : W.actor k
  never_worse : ∀ s, C.welfare l s t ≤ C.welfare l' s t
  bad_suppresses : ∀ s, C.bad s k → C.welfare l s t < C.welfare l' s t

def DirectHarmOnly (C : Contract W) (l l' : C.Law) (t : W.Being) (D : Set W.Being) : Prop :=
  ∀ φ, Chooser φ → ∀ c, c ≠ t → c ∉ D → C.expect φ l c ≤ C.expect φ l' c

theorem listener_expects_no_less {X Y A : Type*} {l l' : C.Law} {c : W.Being} {φ : ℝ → ℝ} (sig : C.State → X)
    (cen : X → Y) (u : A → C.State → ℝ) (σ : Y → A) (σ' : X → A)
    (hl : ∀ s, C.welfare l s c = u (σ (cen (sig s))) s) (hl' : ∀ s, C.welfare l' s c = u (σ' (sig s)) s)
    (hbest : ∀ τ : X → A, ∑ s ∈ C.states, C.prob s * φ (u (τ (sig s)) s) ≤
      ∑ s ∈ C.states, C.prob s * φ (u (σ' (sig s)) s)) :
    C.expect φ l c ≤ C.expect φ l' c := by
  unfold Contract.expect
  simp only [hl, hl']
  exact hbest (σ ∘ cen)

theorem censorship_superior {l l' : C.Law} {k t : W.Being} (hc : InterestedCensor C l l' k t)
    (hD : DirectHarmOnly C l l' t ∅) : C.Superior l' l :=
  superior_of_bad_harm hc.censor_actor hc.never_worse hc.bad_suppresses
    fun φ hφ c hct => hD φ hφ c hct (Set.notMem_empty c)

theorem speech_boundary {l l' : C.Law} {k t : W.Being} {D : Set W.Being} (h : C.Justified l)
    (hf : l' ∈ C.feasible) (hc : InterestedCensor C l l' k t) (hD : DirectHarmOnly C l l' t D) :
    ∃ c ∈ D, c ≠ t ∧ ∃ φ, Chooser φ ∧ C.expect φ l' c < C.expect φ l c := by
  by_contra hn
  refine h.2 l' hf (superior_of_bad_harm hc.censor_actor hc.never_worse hc.bad_suppresses
    fun φ hφ c hct => ?_)
  by_cases hcD : c ∈ D
  · exact not_lt.1 fun hlt => hn ⟨c, hcD, hct, φ, hφ, hlt⟩
  · exact hD φ hφ c hct hcD

theorem not_justified_censorship {l l' : C.Law} {k t : W.Being} (hf : l' ∈ C.feasible)
    (hc : InterestedCensor C l l' k t) (hD : DirectHarmOnly C l l' t ∅) : ¬ C.Justified l :=
  fun h => h.2 l' hf (censorship_superior hc hD)

open Classical in

noncomputable def errChance (C : Contract W) (k : W.Being) (err : C.State → Prop) : ℝ :=
  ∑ s ∈ C.states with err s ∧ ¬ C.bad s k, C.prob s

theorem errChance_nonneg (k : W.Being) (err : C.State → Prop) : 0 ≤ errChance C k err :=
  Finset.sum_nonneg fun s _ => (C.prob_pos s).le

structure HolderCost (C : Contract W) (l l' : C.Law) (b k : W.Being) (err : C.State → Prop) (v : ℝ) : Prop where
  holder_actor : W.actor k
  never_gains : ∀ s, C.welfare l s b ≤ C.welfare l' s b
  bad_cost : ∀ s, C.bad s k → C.welfare l s b + v ≤ C.welfare l' s b
  err_cost : ∀ s, err s → C.welfare l s b + v ≤ C.welfare l' s b

theorem HolderCost.interested {l l' : C.Law} {b k : W.Being} {err : C.State → Prop} {v : ℝ}
    (hc : HolderCost C l l' b k err v) (hv : 0 < v) : InterestedCensor C l l' k b :=
  ⟨hc.holder_actor, hc.never_gains, fun s hs => by linarith [hc.bad_cost s hs]⟩

theorem expWelfare_gap {l l' : C.Law} {b k : W.Being} {err : C.State → Prop} {v : ℝ}
    (hc : HolderCost C l l' b k err v) :
    v * (Contract.pBad C k + errChance C k err) ≤ C.expWelfare l' b - C.expWelfare l b := by
  classical
  have e1 : Contract.pBad C k = ∑ s ∈ C.states, if C.bad s k then C.prob s else 0 := by
    unfold Contract.pBad; rw [Finset.sum_filter]
  have e2 : errChance C k err = ∑ s ∈ C.states, if err s ∧ ¬ C.bad s k then C.prob s else 0 := by
    unfold errChance; rw [Finset.sum_filter]
  have e3 : C.expWelfare l' b - C.expWelfare l b =
      ∑ s ∈ C.states, C.prob s * (C.welfare l' s b - C.welfare l s b) := by
    unfold Contract.expWelfare
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [e1, e2, e3, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  have hp := C.prob_pos s
  by_cases hb : C.bad s k
  · have := hc.bad_cost s hb
    simp only [hb, ite_true, not_true_eq_false, and_false, ite_false, add_zero]
    nlinarith
  · by_cases he : err s
    · have := hc.err_cost s he
      simp only [hb, ite_false, he, not_false_eq_true, and_self, ite_true, zero_add]
      nlinarith
    · have := hc.never_gains s
      simp only [hb, ite_false, he, false_and, add_zero, mul_zero]
      nlinarith

theorem pBad_censor_eq (hE : C.EqualBadChance) {k a : W.Being} (hk : W.actor k) (ha : W.actor a) :
    Contract.pBad C k = Contract.pBad C a :=
  hE k a hk ha

end Censor

section Privacy

variable {W : World} {C : Contract W}

structure Exposure (C : Contract W) (l l' : C.Law) (a d : W.Being) : Prop where
  holder_actor : W.actor a
  subject_never_worse : ∀ s, C.welfare l s d ≤ C.welfare l' s d
  bad_holder_harms : ∀ s, C.bad s a → C.welfare l s d < C.welfare l' s d

theorem exposure_costs {l l' : C.Law} {a d : W.Being} (he : Exposure C l l' a d) :
    C.expWelfare l d < C.expWelfare l' d := by
  obtain ⟨s₀, hs₀⟩ := (C.bad_possible a he.holder_actor).1
  exact Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left (he.subject_never_worse s) (C.prob_pos s).le)
    ⟨s₀, C.mem_states s₀, mul_lt_mul_of_pos_left (he.bad_holder_harms s₀ hs₀) (C.prob_pos s₀)⟩

theorem privacy_superior {l l' : C.Law} {a d : W.Being} (he : Exposure C l l' a d)
    (hD : DirectHarmOnly C l l' d ∅) : C.Superior l' l :=
  superior_of_bad_harm he.holder_actor he.subject_never_worse he.bad_holder_harms
    fun φ hφ c hcd => hD φ hφ c hcd (Set.notMem_empty c)

theorem privacy_boundary {l l' : C.Law} {a d : W.Being} {D : Set W.Being} (h : C.Justified l)
    (hf : l' ∈ C.feasible) (he : Exposure C l l' a d) (hD : DirectHarmOnly C l l' d D) :
    ∃ c ∈ D, c ≠ d ∧ ∃ φ, Chooser φ ∧ C.expect φ l' c < C.expect φ l c :=
  speech_boundary h hf ⟨he.holder_actor, he.subject_never_worse, he.bad_holder_harms⟩ hD

theorem not_justified_exposure {l l' : C.Law} {a d : W.Being} (hf : l' ∈ C.feasible) (he : Exposure C l l' a d)
    (hD : DirectHarmOnly C l l' d ∅) : ¬ C.Justified l :=
  fun h => h.2 l' hf (privacy_superior he hD)

end Privacy

section Weighing

variable {W : World} {C : Contract W}

structure Expression (W : World) where
  speech : W.Liberty → Prop
  information : W.Liberty → Prop
  privacy : W.Liberty → Prop

def WeighedSpeech (C : Contract W) (E : Expression W) (compt : C.State → W.Being → Prop)
    (lift : C.Law → W.Being → W.Liberty → C.Law) (l : C.Law) : Prop :=
  ∀ b x, (E.speech x ∨ E.information x) → ¬ C.free l b x → lift l b x ∈ C.feasible →
    ∀ᶠ T in Filter.atTop, C.valueP T id (C.judged compt l (lift l b x) b) ≤ C.value T id l

theorem WeighedFreedom.speech {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law}
    {l : C.Law} (E : Expression W) (h : C.WeighedFreedom compt lift l) : WeighedSpeech C E compt lift l :=
  fun b x _ => h b x

theorem WeighedFreedomStrict.speech {compt : C.State → W.Being → Prop}
    {lift : C.Law → W.Being → W.Liberty → C.Law} {l : C.Law} (E : Expression W)
    (h : C.WeighedFreedomStrict compt lift l) : WeighedSpeech C E compt lift l :=
  WeighedFreedom.speech E h.weighed

theorem weighedSpeech_iff (E : Expression W) (compt : C.State → W.Being → Prop)
    (lift : C.Law → W.Being → W.Liberty → C.Law) (l : C.Law) :
    WeighedSpeech C E compt lift l ↔ ∀ b x, (E.speech x ∨ E.information x) → ¬ C.free l b x →
      lift l b x ∈ C.feasible → ∀ᶠ T in Filter.atTop, C.chance b * holderValue C compt l (lift l b x) b +
        othersValue C l (lift l b x) b T ≤ protection C l (lift l b x) b T := by
  refine forall_congr' fun b => forall_congr' fun x => forall_congr' fun _ => ?_
  constructor
  · intro h hcur hf
    filter_upwards [h hcur hf, Filter.eventually_ge_atTop (W.gen b)] with T hT hTb
    have := weighing_identity compt l (lift l b x) b hTb
    linarith
  · intro h hcur hf
    filter_upwards [h hcur hf, Filter.eventually_ge_atTop (W.gen b)] with T hT hTb
    have := weighing_identity compt l (lift l b x) b hTb
    linarith

theorem expWelfare_sub_le_holderValue (compt : C.State → W.Being → Prop) (l l' : C.Law) (b : W.Being) :
    C.expWelfare l' b - C.expWelfare l b ≤ holderValue C compt l l' b := by
  unfold Contract.expWelfare Contract.holderValue
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun s _ => by
    have := Freedom.le_judged (C := C) (compt := compt) (l := l) (l' := l') (b := b) s b
    nlinarith [C.prob_pos s]

theorem censor_bar {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law} {l : C.Law}
    {b : W.Being} {x : W.Liberty} {k : W.Being} {err : C.State → Prop} {v : ℝ}
    (hw : C.WeighedFreedom compt lift l) (hcur : ¬ C.free l b x) (hf : lift l b x ∈ C.feasible)
    (hc : HolderCost C l (lift l b x) b k err v) :
    ∀ᶠ T in Filter.atTop, C.chance b * (v * (Contract.pBad C k + errChance C k err)) +
      othersValue C l (lift l b x) b T ≤ protection C l (lift l b x) b T := by
  have h := (weighedFreedom_iff compt lift l).1 hw b x hcur hf
  have hv := (expWelfare_gap hc).trans (expWelfare_sub_le_holderValue compt l (lift l b x) b)
  exact h.mono fun T hT => by
    have := mul_le_mul_of_nonneg_left hv (C.chance_pos b).le
    linarith

theorem censor_bar_strict {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law}
    {l : C.Law} {b : W.Being} {x : W.Liberty} {k : W.Being} {err : C.State → Prop} {v : ℝ}
    (hw : C.WeighedFreedomStrict compt lift l) (hcur : ¬ C.free l b x) (hf : lift l b x ∈ C.feasible)
    (hc : HolderCost C l (lift l b x) b k err v) :
    ∀ᶠ T in Filter.atTop, C.chance b * (v * (Contract.pBad C k + errChance C k err)) +
      othersValue C l (lift l b x) b T < protection C l (lift l b x) b T := by
  have h := (weighedFreedomStrict_iff compt lift l).1 hw b x hcur hf
  have hv := (expWelfare_gap hc).trans (expWelfare_sub_le_holderValue compt l (lift l b x) b)
  exact h.mono fun T hT => by
    have := mul_le_mul_of_nonneg_left hv (C.chance_pos b).le
    linarith

theorem disclosure_bar {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law} {l : C.Law}
    {d : W.Being} {x : W.Liberty} {a : W.Being} {err : C.State → Prop} {H : ℝ}
    (hw : C.WeighedFreedom compt lift l) (hcur : ¬ C.free l d x) (hf : lift l d x ∈ C.feasible)
    (hc : HolderCost C l (lift l d x) d a err H) :
    ∀ᶠ T in Filter.atTop, C.chance d * (H * (Contract.pBad C a + errChance C a err)) +
      othersValue C l (lift l d x) d T ≤ protection C l (lift l d x) d T :=
  censor_bar hw hcur hf hc

theorem disclosure_bar_strict {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law}
    {l : C.Law} {d : W.Being} {x : W.Liberty} {a : W.Being} {err : C.State → Prop} {H : ℝ}
    (hw : C.WeighedFreedomStrict compt lift l) (hcur : ¬ C.free l d x) (hf : lift l d x ∈ C.feasible)
    (hc : HolderCost C l (lift l d x) d a err H) :
    ∀ᶠ T in Filter.atTop, C.chance d * (H * (Contract.pBad C a + errChance C a err)) +
      othersValue C l (lift l d x) d T < protection C l (lift l d x) d T :=
  censor_bar_strict hw hcur hf hc

theorem not_weighed_of_harmless {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law}
    {l : C.Law} {b : W.Being} {x : W.Liberty} {k : W.Being} {err : C.State → Prop} {v : ℝ}
    (hcur : ¬ C.free l b x) (hf : lift l b x ∈ C.feasible) (hc : HolderCost C l (lift l b x) b k err v)
    (hv : 0 < v) (hharm : ∀ c, c ≠ b → C.expWelfare l c ≤ C.expWelfare (lift l b x) c) :
    ¬ C.WeighedFreedom compt lift l := by
  intro hw
  classical
  obtain ⟨T, hT⟩ := (censor_bar hw hcur hf hc).exists
  have hp : protection C l (lift l b x) b T = 0 := Finset.sum_eq_zero fun c hc' => by
    rw [max_eq_right (by linarith [hharm c (Finset.ne_of_mem_erase hc')]), mul_zero]
  have ho : 0 ≤ othersValue C l (lift l b x) b T :=
    Finset.sum_nonneg fun c _ => mul_nonneg (C.chance_pos c).le (le_max_right _ _)
  have hpos : 0 < C.chance b * (v * (Contract.pBad C k + errChance C k err)) :=
    mul_pos (C.chance_pos b) (mul_pos hv (add_pos_of_pos_of_nonneg (Contract.pBad_pos hc.holder_actor)
      (errChance_nonneg k err)))
  linarith

theorem not_weighedStrict_of_harmless {compt : C.State → W.Being → Prop}
    {lift : C.Law → W.Being → W.Liberty → C.Law} {l : C.Law} {b : W.Being} {x : W.Liberty} {k : W.Being}
    {err : C.State → Prop} {v : ℝ} (hcur : ¬ C.free l b x) (hf : lift l b x ∈ C.feasible)
    (hc : HolderCost C l (lift l b x) b k err v) (hv : 0 < v)
    (hharm : ∀ c, c ≠ b → C.expWelfare l c ≤ C.expWelfare (lift l b x) c) :
    ¬ C.WeighedFreedomStrict compt lift l :=
  fun hw => not_weighed_of_harmless hcur hf hc hv hharm hw.weighed

theorem cascade_weighs {I : Institutions C} {t : ℝ}
    (hstep : ∃ l ∈ C.cascadeSuffering, C.WeighedFreedomStrict I.competent I.lift l) {l : C.Law}
    (hl : l ∈ C.Cascade I t) : C.WeighedFreedom I.competent I.lift l :=
  (Contract.cascade_freedom hstep hl).weighed

theorem cascade_weighs_strict {I : Institutions C} {t : ℝ}
    (hstep : ∃ l ∈ C.cascadeSuffering, C.WeighedFreedomStrict I.competent I.lift l) {l : C.Law}
    (hl : l ∈ C.Cascade I t) : C.WeighedFreedomStrict I.competent I.lift l :=
  Contract.cascade_freedom hstep hl

theorem cascade_censor_bar {I : Institutions C} {t : ℝ}
    (hstep : ∃ l ∈ C.cascadeSuffering, C.WeighedFreedomStrict I.competent I.lift l) {l : C.Law}
    (hl : l ∈ C.Cascade I t) {b : W.Being} {x : W.Liberty} {k : W.Being} {err : C.State → Prop} {v : ℝ}
    (hcur : ¬ C.free l b x) (hf : I.lift l b x ∈ C.feasible) (hc : HolderCost C l (I.lift l b x) b k err v) :
    ∀ᶠ T in Filter.atTop, C.chance b * (v * (Contract.pBad C k + errChance C k err)) +
      othersValue C l (I.lift l b x) b T ≤ protection C l (I.lift l b x) b T :=
  censor_bar (cascade_weighs hstep hl) hcur hf hc

theorem cascade_censor_bar_strict {I : Institutions C} {t : ℝ}
    (hstep : ∃ l ∈ C.cascadeSuffering, C.WeighedFreedomStrict I.competent I.lift l) {l : C.Law}
    (hl : l ∈ C.Cascade I t) {b : W.Being} {x : W.Liberty} {k : W.Being} {err : C.State → Prop} {v : ℝ}
    (hcur : ¬ C.free l b x) (hf : I.lift l b x ∈ C.feasible) (hc : HolderCost C l (I.lift l b x) b k err v) :
    ∀ᶠ T in Filter.atTop, C.chance b * (v * (Contract.pBad C k + errChance C k err)) +
      othersValue C l (I.lift l b x) b T < protection C l (I.lift l b x) b T :=
  censor_bar_strict (cascade_weighs_strict hstep hl) hcur hf hc

end Weighing

namespace Models

open Lex.Freedom.Small

theorem concave_trade {φ : ℝ → ℝ} (hφ : Chooser φ) {g H : ℝ} (hg : 0 ≤ g) (hgH : 2 * g ≤ H) :
    2 * φ (1 + g) + φ (-H) ≤ 2 * φ 1 + φ 0 := by
  rcases hg.eq_or_lt with rfl | hg
  · have : φ (-H) ≤ φ 0 := hφ.1 (by linarith)
    simp only [add_zero]
    linarith
  · have hH : 0 < H := by linarith
    have s1 := hφ.2.slope_anti_adjacent (Set.mem_univ (-H)) (Set.mem_univ (1 : ℝ)) (show -H < 0 by linarith)
      (show (0 : ℝ) < 1 by norm_num)
    have s2 := hφ.2.slope_anti_adjacent (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 + g)) (show (0 : ℝ) < 1 by norm_num)
      (show (1 : ℝ) < 1 + g by linarith)
    have hm : 0 ≤ φ 1 - φ 0 := sub_nonneg.2 (hφ.1 (by norm_num))
    simp only [sub_zero, div_one, zero_sub, neg_neg, add_sub_cancel_left] at s1 s2
    rw [le_div_iff₀ hH] at s1
    rw [div_le_iff₀ hg] at s2
    nlinarith [mul_nonneg hm (sub_nonneg.2 hgH)]

inductive Regime
  | free
  | censor
  | court
  deriving DecidableEq

noncomputable def regimeW (g H : ℝ) : Regime → S4 → B3 → ℝ
  | .free, _, b => if b = 0 then 1 + g else if b = 1 then 0 else -H
  | .censor, s, b => if b = 0 then (if s.1 = 1 then 0 else 1) else 0
  | .court, _, b => if b = 0 then 1 else 0

def regimeFree : Regime → B3 → Unit → Prop := fun l b _ => l = .free ∨ b ≠ 0

def regimeLift : Regime → B3 → Unit → Regime := fun _ _ _ => .free

noncomputable abbrev regimeM (feas : Set Regime) (g H : ℝ) : Contract world3 :=
  mk Regime feas (regimeW g H) regimeFree

theorem V3_free (φ : ℝ → ℝ) (g H : ℝ) : V3 φ (regimeW g H .free) = 4 * (2 * φ (1 + g) + 2 * φ 0 + φ (-H)) := by
  simp [V3, regimeW]; ring

theorem V3_censor (φ : ℝ → ℝ) (g H : ℝ) : V3 φ (regimeW g H .censor) = 4 * φ 1 + 16 * φ 0 := by
  simp [V3, Fintype.sum_prod_type, Fin.sum_univ_two, regimeW]; ring

theorem V3_court (φ : ℝ → ℝ) (g H : ℝ) : V3 φ (regimeW g H .court) = 8 * φ 1 + 12 * φ 0 := by
  simp [V3, regimeW]; ring

theorem bad_one {s : S4} (hs : bad3 s 1) : s.1 = 1 := by
  rcases hs with ⟨-, h⟩ | ⟨h, -⟩
  · exact absurd h (by decide)
  · exact h

theorem regime_interested (feas : Set Regime) (g H : ℝ) :
    InterestedCensor (regimeM feas g H) .censor .court 1 0 where
  censor_actor := by decide
  never_worse s := by
    show regimeW g H .censor s 0 ≤ regimeW g H .court s 0
    simp only [regimeW]
    split_ifs <;> norm_num
  bad_suppresses s hs := by
    show regimeW g H .censor s 0 < regimeW g H .court s 0
    simp [regimeW, bad_one hs]

theorem regime_holderCost (feas : Set Regime) (g H : ℝ) :
    HolderCost (regimeM feas g H) .censor .court 0 1 (fun _ => False) 1 where
  holder_actor := by decide
  never_gains := (regime_interested feas g H).never_worse
  bad_cost s hs := by
    show regimeW g H .censor s 0 + 1 ≤ regimeW g H .court s 0
    simp [regimeW, bad_one hs]
  err_cost _ h := h.elim

theorem regime_others (feas : Set Regime) (g H : ℝ) :
    DirectHarmOnly (regimeM feas g H) .censor .court 0 ∅ := by
  intro φ _ c hc _
  refine le_of_eq (Finset.sum_congr rfl fun s _ => ?_)
  show (1 : ℝ) * φ (regimeW g H .censor s c) = 1 * φ (regimeW g H .court s c)
  simp [regimeW, hc]

theorem court_superior_censor (feas : Set Regime) (g H : ℝ) :
    (regimeM feas g H).Superior .court .censor :=
  censorship_superior (regime_interested feas g H) (regime_others feas g H)

theorem censor_not_justified {feas : Set Regime} (h : Regime.court ∈ feas) (g H : ℝ) :
    ¬ (regimeM feas g H).Justified .censor :=
  not_justified_censorship h (regime_interested feas g H) (regime_others feas g H)

theorem harmless_interested (feas : Set Regime) {g : ℝ} (hg : 0 ≤ g) :
    InterestedCensor (regimeM feas g 0) .censor .free 1 0 where
  censor_actor := by decide
  never_worse s := by
    show regimeW g 0 .censor s 0 ≤ regimeW g 0 .free s 0
    simp only [regimeW]
    split_ifs <;> linarith
  bad_suppresses s hs := by
    show regimeW g 0 .censor s 0 < regimeW g 0 .free s 0
    simp only [regimeW, bad_one hs, ite_true]
    linarith

theorem harmless_others (feas : Set Regime) (g : ℝ) : DirectHarmOnly (regimeM feas g 0) .censor .free 0 ∅ := by
  intro φ _ c hc _
  refine le_of_eq (Finset.sum_congr rfl fun s _ => ?_)
  show (1 : ℝ) * φ (regimeW g 0 .censor s c) = 1 * φ (regimeW g 0 .free s c)
  by_cases h1 : c = 1
  · subst h1; simp [regimeW]
  · simp [regimeW, hc, h1]

theorem free_superior_censor (feas : Set Regime) {g : ℝ} (hg : 0 ≤ g) :
    (regimeM feas g 0).Superior .free .censor :=
  censorship_superior (harmless_interested feas hg) (harmless_others feas g)

theorem free_superior_court (feas : Set Regime) {g : ℝ} (hg : 0 < g) :
    (regimeM feas g 0).Superior .free .court := by
  refine Contract.superior_of_paretoBetter ⟨fun s b => ?_, ((0 : Fin 2), (0 : Fin 2)), (0 : B3), ?_⟩
  · show regimeW g 0 .court s b ≤ regimeW g 0 .free s b
    by_cases h0 : b = 0
    · subst h0; simp [regimeW]; linarith
    · by_cases h1 : b = 1
      · subst h1; simp [regimeW]
      · simp [regimeW, h0, h1]
  · show regimeW g 0 .court ((0 : Fin 2), (0 : Fin 2)) 0 < regimeW g 0 .free ((0 : Fin 2), (0 : Fin 2)) 0
    simp [regimeW, hg]

theorem court_prefers_iff (feas : Set Regime) {g H : ℝ} (hg : 0 ≤ g) :
    (regimeM feas g H).Prefers .court .free ↔ 2 * g ≤ H := by
  constructor
  · intro h
    obtain ⟨T, hT⟩ := (h.apply id chooser_id).exists
    rw [value_mk, value_mk, V3_free, V3_court] at hT
    simp only [id] at hT
    linarith
  · intro h
    exact prefers_mk fun φ hφ => by
      rw [V3_free, V3_court]
      have := concave_trade hφ hg h
      linarith

theorem court_superior_free (feas : Set Regime) {g H : ℝ} (hg : 0 ≤ g) (h : 2 * g < H) :
    (regimeM feas g H).Superior .court .free := by
  refine ⟨(court_prefers_iff feas hg).2 h.le, id, chooser_id, Filter.Eventually.of_forall fun T => ?_⟩
  rw [value_mk, value_mk, V3_free, V3_court]
  simp only [id]
  linarith

theorem range_justified {g H : ℝ} (hH : 0 < H) (h : H < 2 * g) :
    (regimeM Set.univ g H).Justified .free ∧ (regimeM Set.univ g H).Justified .court ∧
      ¬ (regimeM Set.univ g H).Justified .censor := by
  have hg : 0 ≤ g := by linarith
  refine ⟨⟨Set.mem_univ _, fun l' _ => ?_⟩, ⟨Set.mem_univ _, fun l' _ => ?_⟩,
    censor_not_justified (Set.mem_univ _) g H⟩
  · cases l'
    · exact Contract.superior_irrefl _
    · refine not_superior_mk ⟨id, chooser_id, ?_⟩
      rw [V3_free, V3_censor]
      simp only [id]
      linarith
    · refine not_superior_mk ⟨id, chooser_id, ?_⟩
      rw [V3_free, V3_court]
      simp only [id]
      linarith
  · cases l'
    · refine not_superior_mk ⟨fun x => min x 0, chooser_min 0, ?_⟩
      rw [V3_free, V3_court]
      have e1 : min (1 + g) (0 : ℝ) = 0 := min_eq_right (by linarith)
      have e2 : min (-H) (0 : ℝ) = -H := min_eq_left (by linarith)
      have e3 : min (1 : ℝ) 0 = 0 := min_eq_right (by norm_num)
      simp only [e1, e2, e3, min_self]
      linarith
    · exact Contract.superior_asymm (court_superior_censor Set.univ g H)
    · exact Contract.superior_irrefl _

theorem weighed_court_iff {g H : ℝ} (hg : 0 ≤ g) :
    (regimeM Set.univ g H).WeighedFreedom capAll regimeLift .court ↔ 2 * g ≤ H := by
  have hj : (regimeM Set.univ g H).judged capAll .court .free 0 = regimeW g H .free :=
    Freedom.judged_eq_of_le fun s _ => by
      show regimeW g H .court s 0 ≤ regimeW g H .free s 0
      simp only [regimeW, ite_true]
      linarith
  constructor
  · intro h
    obtain ⟨T, hT⟩ := (h 0 () (by show ¬ regimeFree .court 0 (); simp [regimeFree]) (Set.mem_univ _)).exists
    rw [show regimeLift .court 0 () = .free from rfl, hj, valueP_mk, value_mk, V3_free, V3_court] at hT
    simp only [id] at hT
    linarith
  · intro h b x hcur _
    have hb : b = 0 := by
      by_contra hb
      exact hcur (Or.inr hb)
    subst hb
    refine Filter.Eventually.of_forall fun T => ?_
    rw [show regimeLift .court 0 x = .free from rfl, hj, valueP_mk, value_mk, V3_free, V3_court]
    simp only [id]
    linarith

theorem weighedStrict_court_iff {g H : ℝ} (hg : 0 ≤ g) :
    (regimeM Set.univ g H).WeighedFreedomStrict capAll regimeLift .court ↔ 2 * g < H := by
  have hj : (regimeM Set.univ g H).judged capAll .court .free 0 = regimeW g H .free :=
    Freedom.judged_eq_of_le fun s _ => by
      show regimeW g H .court s 0 ≤ regimeW g H .free s 0
      simp only [regimeW, ite_true]
      linarith
  constructor
  · intro h
    obtain ⟨T, hT⟩ := (h 0 () (by show ¬ regimeFree .court 0 (); simp [regimeFree]) (Set.mem_univ _)).exists
    rw [show regimeLift .court 0 () = .free from rfl, hj, valueP_mk, value_mk, V3_free, V3_court] at hT
    simp only [id] at hT
    linarith
  · intro h b x hcur _
    have hb : b = 0 := by
      by_contra hb
      exact hcur (Or.inr hb)
    subst hb
    refine Filter.Eventually.of_forall fun T => ?_
    rw [show regimeLift .court 0 x = .free from rfl, hj, valueP_mk, value_mk, V3_free, V3_court]
    simp only [id]
    linarith

theorem weighed_censor_iff {g H : ℝ} (hg : 0 ≤ g) :
    (regimeM Set.univ g H).WeighedFreedom capAll regimeLift .censor ↔ 1 + 2 * g ≤ H := by
  have hj : (regimeM Set.univ g H).judged capAll .censor .free 0 = regimeW g H .free :=
    Freedom.judged_eq_of_le fun s _ => by
      show regimeW g H .censor s 0 ≤ regimeW g H .free s 0
      simp only [regimeW]
      split_ifs <;> linarith
  constructor
  · intro h
    obtain ⟨T, hT⟩ := (h 0 () (by show ¬ regimeFree .censor 0 (); simp [regimeFree]) (Set.mem_univ _)).exists
    rw [show regimeLift .censor 0 () = .free from rfl, hj, valueP_mk, value_mk, V3_free, V3_censor] at hT
    simp only [id] at hT
    linarith
  · intro h b x hcur _
    have hb : b = 0 := by
      by_contra hb
      exact hcur (Or.inr hb)
    subst hb
    refine Filter.Eventually.of_forall fun T => ?_
    rw [show regimeLift .censor 0 x = .free from rfl, hj, valueP_mk, value_mk, V3_free, V3_censor]
    simp only [id]
    linarith

theorem weighedStrict_censor_iff {g H : ℝ} (hg : 0 ≤ g) :
    (regimeM Set.univ g H).WeighedFreedomStrict capAll regimeLift .censor ↔ 1 + 2 * g < H := by
  have hj : (regimeM Set.univ g H).judged capAll .censor .free 0 = regimeW g H .free :=
    Freedom.judged_eq_of_le fun s _ => by
      show regimeW g H .censor s 0 ≤ regimeW g H .free s 0
      simp only [regimeW]
      split_ifs <;> linarith
  constructor
  · intro h
    obtain ⟨T, hT⟩ := (h 0 () (by show ¬ regimeFree .censor 0 (); simp [regimeFree]) (Set.mem_univ _)).exists
    rw [show regimeLift .censor 0 () = .free from rfl, hj, valueP_mk, value_mk, V3_free, V3_censor] at hT
    simp only [id] at hT
    linarith
  · intro h b x hcur _
    have hb : b = 0 := by
      by_contra hb
      exact hcur (Or.inr hb)
    subst hb
    refine Filter.Eventually.of_forall fun T => ?_
    rw [show regimeLift .censor 0 x = .free from rfl, hj, valueP_mk, value_mk, V3_free, V3_censor]
    simp only [id]
    linarith

theorem range_freedom_step {g H : ℝ} (hH : 0 < H) (h : H < 2 * g) :
    (regimeM Set.univ g H).Justified .free ∧
      (regimeM Set.univ g H).WeighedFreedom capAll regimeLift .free ∧
      (regimeM Set.univ g H).Justified .court ∧
      ¬ (regimeM Set.univ g H).WeighedFreedom capAll regimeLift .court := by
  have hg : 0 ≤ g := by linarith
  obtain ⟨hf, hc, -⟩ := range_justified hH h
  refine ⟨hf, fun b x hx => absurd (Or.inl rfl) hx, hc, fun hw => ?_⟩
  have := (weighed_court_iff hg).1 hw
  linarith

theorem range_freedom_step_strict {g H : ℝ} (hH : 0 < H) (h : H < 2 * g) :
    (regimeM Set.univ g H).Justified .free ∧
      (regimeM Set.univ g H).WeighedFreedomStrict capAll regimeLift .free ∧
      (regimeM Set.univ g H).Justified .court ∧
      ¬ (regimeM Set.univ g H).WeighedFreedomStrict capAll regimeLift .court := by
  obtain ⟨hf, -, hc, hn⟩ := range_freedom_step hH h
  exact ⟨hf, Contract.weighedFreedomStrict_of_free fun _ _ => Or.inl rfl, hc, fun hs => hn hs.weighed⟩

theorem speech_premises_consistent {g : ℝ} (hg : 0 ≤ g) :
    InterestedCensor (regimeM Set.univ g 0) .censor .free 1 0 ∧
      DirectHarmOnly (regimeM Set.univ g 0) .censor .free 0 ∅ ∧
      HolderCost (regimeM Set.univ g 0) .censor .court 0 1 (fun _ => False) 1 ∧
      (regimeM Set.univ g 0).Justified .free := by
  refine ⟨harmless_interested _ hg, harmless_others _ g, regime_holderCost _ g 0,
    Set.mem_univ _, fun l' _ => Contract.not_superior_of_le fun s b => ?_⟩
  show regimeW g 0 l' s b ≤ regimeW g 0 .free s b
  by_cases h0 : b = 0
  · subst h0
    cases l' <;> simp only [regimeW] <;> split_ifs <;> linarith
  · by_cases h1 : b = 1
    · subst h1
      cases l' <;> simp [regimeW]
    · cases l' <;> simp [regimeW, h0, h1]

theorem direct_harm_needed :
    (regimeM {.free, .censor} 0 2).Justified .censor ∧ ¬ (regimeM {.free, .censor} 0 2).free .censor 0 () ∧
      InterestedCensor (regimeM {.free, .censor} 0 2) .censor .free 1 0 := by
  refine ⟨⟨Or.inr rfl, fun l' hl' => ?_⟩, by show ¬ regimeFree .censor 0 (); simp [regimeFree], ?_⟩
  · rcases hl' with rfl | rfl
    · refine not_superior_mk ⟨fun x => min x 0, chooser_min 0, ?_⟩
      rw [V3_free, V3_censor]
      norm_num
    · exact Contract.superior_irrefl _
  · refine ⟨by decide, fun s => ?_, fun s hs => ?_⟩
    · show regimeW 0 2 .censor s 0 ≤ regimeW 0 2 .free s 0
      simp only [regimeW]
      split_ifs <;> norm_num
    · show regimeW 0 2 .censor s 0 < regimeW 0 2 .free s 0
      simp [regimeW, bad_one hs]

theorem interest_needed :
    (regimeM {.free, .court} 0 0).Justified .court ∧ ¬ (regimeM {.free, .court} 0 0).free .court 0 () ∧
      DirectHarmOnly (regimeM {.free, .court} 0 0) .court .free 0 ∅ ∧
      ∀ k, ¬ InterestedCensor (regimeM {.free, .court} 0 0) .court .free k 0 := by
  have heq : ∀ s c, regimeW 0 0 .free s c = regimeW 0 0 .court s c := fun s c => by
    by_cases h0 : c = 0
    · subst h0; simp [regimeW]
    · by_cases h1 : c = 1
      · subst h1; simp [regimeW]
      · simp [regimeW, h0, h1]
  refine ⟨⟨Or.inr rfl, fun l' hl' => ?_⟩, by show ¬ regimeFree .court 0 (); simp [regimeFree], ?_, ?_⟩
  · rcases hl' with rfl | rfl
    · exact Contract.not_superior_of_le fun s b => (heq s b).le
    · exact Contract.superior_irrefl _
  · intro φ _ c _ _
    exact le_of_eq (Finset.sum_congr rfl fun s _ => by
      show (1 : ℝ) * φ (regimeW 0 0 .court s c) = 1 * φ (regimeW 0 0 .free s c)
      rw [heq])
  · intro k hk
    obtain ⟨s, hs⟩ := ((regimeM {.free, .court} 0 0).bad_possible k hk.censor_actor).1
    have := hk.bad_suppresses s hs
    change regimeW 0 0 .court s 0 < regimeW 0 0 .free s 0 at this
    rw [heq] at this
    exact lt_irrefl _ this

theorem interest_strict :
    (regimeM {.free, .court} 0 0).WeighedFreedom capAll regimeLift .court ∧
      ¬ (regimeM {.free, .court} 0 0).WeighedFreedomStrict capAll regimeLift .court := by
  have hj : (regimeM {.free, .court} 0 0).judged capAll .court .free 0 = regimeW 0 0 .free :=
    Freedom.judged_eq_of_le fun s _ => by
      show regimeW 0 0 .court s 0 ≤ regimeW 0 0 .free s 0
      simp [regimeW]
  refine ⟨fun b x hcur _ => ?_, fun h => ?_⟩
  · have hb : b = 0 := by
      by_contra hb
      exact hcur (Or.inr hb)
    subst hb
    refine Filter.Eventually.of_forall fun T => ?_
    rw [show regimeLift .court 0 x = .free from rfl, hj, valueP_mk, value_mk, V3_free, V3_court]
    simp only [id]
    linarith
  · obtain ⟨T, hT⟩ := (h 0 () (by show ¬ regimeFree .court 0 (); simp [regimeFree]) (Or.inl rfl)).exists
    rw [show regimeLift .court 0 () = .free from rfl, hj, valueP_mk, value_mk, V3_free, V3_court] at hT
    simp only [id] at hT
    linarith

noncomputable def privW (H D : ℝ) : Bool → S4 → B3 → ℝ
  | true, _, b => if b = 0 then 1 else if b = 1 then 0 else -D
  | false, s, b => if b = 0 then (if s.1 = 1 then 1 - H else 1) else 0

noncomputable abbrev privM (H D : ℝ) : Contract world3 := mk Bool Set.univ (privW H D) (freeR 0)

theorem V3_control (φ : ℝ → ℝ) (H D : ℝ) : V3 φ (privW H D true) = 4 * (2 * φ 1 + 2 * φ 0 + φ (-D)) := by
  simp [V3, privW]; ring

theorem V3_exposure (φ : ℝ → ℝ) (H D : ℝ) :
    V3 φ (privW H D false) = 4 * φ 1 + 4 * φ (1 - H) + 12 * φ 0 := by
  simp [V3, Fintype.sum_prod_type, Fin.sum_univ_two, privW]; ring

theorem priv_exposure {H : ℝ} (hH : 0 < H) (D : ℝ) : Exposure (privM H D) false true 1 0 where
  holder_actor := by decide
  subject_never_worse s := by
    show privW H D false s 0 ≤ privW H D true s 0
    simp only [privW]
    split_ifs <;> linarith
  bad_holder_harms s hs := by
    show privW H D false s 0 < privW H D true s 0
    simp only [privW, bad_one hs, ite_true]
    linarith

theorem privacy_consistent {H : ℝ} (hH : 0 < H) :
    Exposure (privM H 0) false true 1 0 ∧ DirectHarmOnly (privM H 0) false true 0 ∅ ∧
      (privM H 0).Justified true ∧ ¬ (privM H 0).Justified false := by
  have hD : DirectHarmOnly (privM H 0) false true 0 ∅ := by
    intro φ _ c hc _
    refine le_of_eq (Finset.sum_congr rfl fun s _ => ?_)
    show (1 : ℝ) * φ (privW H 0 false s c) = 1 * φ (privW H 0 true s c)
    by_cases h1 : c = 1
    · subst h1; simp [privW]
    · simp [privW, hc, h1]
  refine ⟨priv_exposure hH 0, hD, justified_bool true (Contract.not_superior_of_le fun s b => ?_),
    not_justified_exposure (Set.mem_univ _) (priv_exposure hH 0) hD⟩
  show privW H 0 false s b ≤ privW H 0 true s b
  by_cases h0 : b = 0
  · subst h0
    simp only [privW]
    split_ifs <;> linarith
  · by_cases h1 : b = 1
    · subst h1; simp [privW]
    · simp [privW, h0, h1]

theorem privacy_exception : (privM 1 1).Justified false ∧ Exposure (privM 1 1) false true 1 0 := by
  refine ⟨justified_bool false (not_superior_mk ⟨fun x => min x 0, chooser_min 0, ?_⟩), priv_exposure one_pos 1⟩
  show V3 (fun x => min x 0) (privW 1 1 true) < V3 (fun x => min x 0) (privW 1 1 false)
  rw [V3_control, V3_exposure]
  norm_num

theorem privacy_weighed_iff {H D : ℝ} (hH : 0 ≤ H) :
    (privM H D).WeighedFreedom capAll liftB false ↔ H ≤ D := by
  have hj : (privM H D).judged capAll false true 0 = privW H D true :=
    Freedom.judged_eq_of_le fun s _ => by
      show privW H D false s 0 ≤ privW H D true s 0
      simp only [privW]
      split_ifs <;> linarith
  constructor
  · intro h
    obtain ⟨T, hT⟩ := (h 0 () (freeR_false 0) (Set.mem_univ _)).exists
    rw [show liftB false 0 () = true from rfl, hj, valueP_mk, value_mk, V3_control, V3_exposure] at hT
    simp only [id] at hT
    linarith
  · intro h b x hcur _
    obtain ⟨-, rfl⟩ := freeR_not (x := x) hcur
    refine Filter.Eventually.of_forall fun T => ?_
    rw [show liftB false 0 x = true from rfl, hj, valueP_mk, value_mk, V3_control, V3_exposure]
    simp only [id]
    linarith

theorem privacy_weighedStrict_iff {H D : ℝ} (hH : 0 ≤ H) :
    (privM H D).WeighedFreedomStrict capAll liftB false ↔ H < D := by
  have hj : (privM H D).judged capAll false true 0 = privW H D true :=
    Freedom.judged_eq_of_le fun s _ => by
      show privW H D false s 0 ≤ privW H D true s 0
      simp only [privW]
      split_ifs <;> linarith
  constructor
  · intro h
    obtain ⟨T, hT⟩ := (h 0 () (freeR_false 0) (Set.mem_univ _)).exists
    rw [show liftB false 0 () = true from rfl, hj, valueP_mk, value_mk, V3_control, V3_exposure] at hT
    simp only [id] at hT
    linarith
  · intro h b x hcur _
    obtain ⟨-, rfl⟩ := freeR_not (x := x) hcur
    refine Filter.Eventually.of_forall fun T => ?_
    rw [show liftB false 0 x = true from rfl, hj, valueP_mk, value_mk, V3_control, V3_exposure]
    simp only [id]
    linarith

theorem exposure_needed :
    (privM 0 0).Justified false ∧ ¬ (privM 0 0).free false 0 () ∧ ∀ a, ¬ Exposure (privM 0 0) false true a 0 := by
  have heq : ∀ s c, privW 0 0 true s c = privW 0 0 false s c := fun s c => by
    by_cases h0 : c = 0
    · subst h0; simp [privW]
    · by_cases h1 : c = 1
      · subst h1; simp [privW]
      · simp [privW, h0, h1]
  refine ⟨justified_bool false (Contract.not_superior_of_le fun s b => (heq s b).le), freeR_false 0,
    fun a ha => ?_⟩
  obtain ⟨s, hs⟩ := ((privM 0 0).bad_possible a ha.holder_actor).1
  have := ha.bad_holder_harms s hs
  change privW 0 0 false s 0 < privW 0 0 true s 0 at this
  rw [heq] at this
  exact lt_irrefl _ this

theorem exposure_strict :
    (privM 0 0).WeighedFreedom capAll liftB false ∧ ¬ (privM 0 0).WeighedFreedomStrict capAll liftB false :=
  ⟨(privacy_weighed_iff le_rfl).2 le_rfl, fun h => lt_irrefl (0 : ℝ) ((privacy_weighedStrict_iff le_rfl).1 h)⟩

end Models

section DisapprovalHarm

variable {W : World} {C : Contract W}

theorem directHarmOnly_of_only (D : Disapproval C) {l l' : C.Law} {t : W.Being} (h : D.Only l l' t) :
    DirectHarmOnly C l l' t ∅ :=
  fun _ hφ c hc _ => Finset.sum_le_sum fun s _ =>
    mul_le_mul_of_nonneg_left (hφ.1 (D.welfare_le_of_only h s c hc)) (C.prob_pos s).le

end DisapprovalHarm

end Lex.Speech
