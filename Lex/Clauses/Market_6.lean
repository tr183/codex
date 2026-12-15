import Lex.CostBenefit
import Lex.PropertyII
import Lex.Intermediaries
import Lex.Space
import Lex.Environment
import Lex.Property
import Lex.Animals
import Lex.Transitions

open Finset

namespace Lex
namespace Clauses
namespace Market

section M84

open CostBenefit

def M84_1 (n : ℕ) (h t : ℝ) : Prop := t = ((n : ℝ) - 1) * h

theorem M84_1_iff (n : ℕ) (a h t : ℝ) :
    M84_1 n h t ↔ ∀ t', commonsW n a h (a - t') ≤ commonsW n a h (a - t) := by
  constructor
  · intro ht t'
    have e := commons_gain n a h t'
    rw [M84_1] at ht; subst ht
    nlinarith [sq_nonneg (t' - ((n : ℝ) - 1) * h)]
  · intro hall
    have e := commons_gain n a h t
    have h1 := hall (((n : ℝ) - 1) * h)
    have hsq : (t - ((n : ℝ) - 1) * h) ^ 2 = 0 := by nlinarith [sq_nonneg (t - ((n : ℝ) - 1) * h)]
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hsq
    unfold M84_1; linarith

def M84_1c {W : World} (C : Contract W) (G : Finset W.Being) (n : ℕ) (a h : ℝ) : Prop :=
  ∀ [Nonempty C.State] (lO lC : C.Law) (t : ℝ), lC ∈ C.feasible → t ≠ ((n : ℝ) - 1) * h → G.Nonempty →
    (∀ s b, b ∈ G → C.welfare lO s b = commonsW n a h (a - t)) →
    (∀ s b, b ∈ G → C.welfare lC s b = commonsW n a h (a - ((n : ℝ) - 1) * h)) →
    (∀ s b, b ∉ G → C.welfare lO s b ≤ C.welfare lC s b) → ¬ C.Justified lO

theorem M84_1c_iff {W : World} (C : Contract W) (G : Finset W.Being) (n : ℕ) (a h : ℝ) :
    M84_1c C G n a h ↔ True :=
  iff_true_intro fun lO lC t hC ht hG hO hCw hout =>
    PropertyII.congestion_charge_not_justified hC ht hG.choose_spec hO hCw hout

def M84_1v (n : ℕ) (h1 h2 t : ℝ) : Prop :=
  (n : ℝ) ≠ 1 → h1 ≠ h2 → 0 < (t - ((n : ℝ) - 1) * h1) ^ 2 / 2 + (t - ((n : ℝ) - 1) * h2) ^ 2 / 2

theorem M84_1v_iff (n : ℕ) (h1 h2 t : ℝ) : M84_1v n h1 h2 t ↔ True :=
  iff_true_intro fun hn hh => PropertyII.peak_loss_pos hn hh

end M84

section M121

variable {ι : Type*}

def M121_1 (s : Finset ι) (hs : s.Nonempty) (v : ι → ℝ) : Prop := (∑ i ∈ s, v i) / s.card < s.sup' hs v

theorem M121_1_iff (s : Finset ι) (hs : s.Nonempty) (v : ι → ℝ) :
    M121_1 s hs v ↔ ∃ i ∈ s, v i < s.sup' hs v := by
  refine ⟨fun h => ?_, fun h => Intermediaries.lottery_lt_max s hs v h⟩
  by_contra hno
  push_neg at hno
  have heq : ∀ i ∈ s, v i = s.sup' hs v := fun i hi => le_antisymm (Finset.le_sup' v hi) (hno i hi)
  have hsum : ∑ i ∈ s, v i = s.card * s.sup' hs v := by
    rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul]
  have hc : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  rw [M121_1, hsum, mul_div_cancel_left₀ _ hc.ne'] at h
  exact lt_irrefl _ h

def M121_1a (v b m : ℝ) : Prop := Space.vickrey v b m ≤ Space.vickrey v v m

theorem M121_1a_iff (v b m : ℝ) : M121_1a v b m ↔ True := iff_true_intro (Space.vickrey_truthful v b m)

def M121_2 (γ K : ℝ) (n : ℕ) : Prop := Intermediaries.congestion γ n < K

theorem M121_2_iff (b γ K : ℝ) (n : ℕ) :
    M121_2 γ K n ↔ (n : ℝ) * b - K < n * b - Intermediaries.congestion γ n :=
  (Intermediaries.commons_better_iff b γ K n).symm

def M121_2l (γ K : ℝ) (n : ℕ) : Prop := n ≤ 1 → 0 < K → M121_2 γ K n

theorem M121_2l_iff (γ K : ℝ) (n : ℕ) : M121_2l γ K n ↔ True :=
  iff_true_intro fun hn hK => Intermediaries.commons_of_light_use hn hK

end M121

section M14

open Environment

variable {W : World}

def M14_1 (C : Contract W) (e0 t a c ρ : ℝ) : Prop :=
  OneEarth C → (∀ l s, C.env l s .earth 0 = e0) → MattersEnough C e0 t a c ρ →
    ∀ lS l, lS ∈ C.feasible → (∀ s b, t ≤ C.welfare lS s b) → C.Justified l → Contract.ProtectsEnvForGood C l

theorem M14_1_iff (C : Contract W) (e0 t a c ρ : ℝ) : M14_1 C e0 t a c ρ ↔ True :=
  iff_true_intro fun hE hp hM _ _ hSf hS h => justified_protectsEnvForGood hE hp hM hSf hS h

def M14_3 : Prop := (econ dipE).Justified false ∧ ¬ (econ dipE).ProtectsEnv false

theorem M14_3_iff : M14_3 ↔ True :=
  iff_true_intro ⟨dip_justified, dip_not_protectsEnv⟩

end M14

section M15

open Environment

variable {W : World}

def M15 (C : Contract W) : Prop :=
  ∀ l, C.Justified l → Frugal C → ∀ p, LaterGain C p → ∀ s n, C.use l s p n = Contract.taken C l s p n

theorem M15_iff (C : Contract W) : M15 C ↔ True :=
  iff_true_intro fun _ h hF _ hG s n => no_waste h hF hG s n

end M15

section M16

variable {W : World}

def M16_1 (C : Contract W) : Prop :=
  ∀ (lp lt : C.Law) (owner later : W.Being) (u p : ℝ → ℝ) (R : ℝ) (lvl : C.Action → ℝ),
    Property.PresentOwnership C lp lt owner later u p R lvl → lt ∈ C.feasible → ¬ C.Justified lp

theorem M16_1_iff (C : Contract W) : M16_1 C ↔ True :=
  iff_true_intro fun _ _ _ _ _ _ _ _ hP ht => Property.presentOwnership_not_justified hP ht

def M16_1o (p : ℝ → ℝ) (R c : ℝ) : Prop := StrictMonoOn p (Set.Icc 0 R) → c ∈ Set.Icc 0 R → p R ≤ p c → c = R

theorem M16_1o_iff (p : ℝ → ℝ) (R c : ℝ) : M16_1o p R c ↔ True :=
  iff_true_intro fun hp hc hb => Property.owner_takes_all hp hc hb

end M16

section M50

variable {σ : Type*} {S : Finset σ} {π : σ → ℝ}

noncomputable def M50_wait (S : Finset σ) (π X : σ → ℝ) (d κ : ℝ) : ℝ := ∑ s ∈ S, π s * max (X s) d - κ

def M50_1 (S : Finset σ) (π X : σ → ℝ) (d κ : ℝ) : Prop := M50_wait S π X d κ < d

def M50_1_fix (S : Finset σ) (π X : σ → ℝ) (d κ : ℝ) : Prop := M50_wait S π X d κ ≤ d

theorem M50_1_fix_iff (hm : ∑ s ∈ S, π s = 1) (X : σ → ℝ) (d κ : ℝ) :
    M50_1_fix S π X d κ ↔ ¬ κ < ∑ s ∈ S, π s * max (X s - d) 0 := by
  rw [← option_value_iff hm X d κ, M50_1_fix, M50_wait, not_lt]

theorem M50_1_gap (X : σ → ℝ) (d κ : ℝ) :
    (M50_1_fix S π X d κ ∧ ¬ M50_1 S π X d κ) ↔ M50_wait S π X d κ = d := by
  unfold M50_1_fix M50_1
  constructor
  · rintro ⟨h1, h2⟩; exact le_antisymm h1 (not_lt.1 h2)
  · intro h; exact ⟨h.le, by rw [h]; exact lt_irrefl _⟩

def M50_2 {κ : Type*} [Fintype κ] [DecidableEq κ] (V K : κ → ℝ) (B : ℝ) (x : κ → ℝ) : Prop :=
  (∀ i, 0 < K i) → Animals.ArkFeasible K B x →
    (∀ x', Animals.ArkFeasible K B x' → Animals.arkValue V x' ≤ Animals.arkValue V x) →
    ∀ i j, V j / K j < V i / K i → x i = 1 ∨ x j = 0

theorem M50_2_iff {κ : Type*} [Fintype κ] [DecidableEq κ] (V K : κ → ℝ) (B : ℝ) (x : κ → ℝ) :
    M50_2 V K B x ↔ True :=
  iff_true_intro fun hK hx hopt _ _ hr => Animals.weitzman_ranking hK hx hopt hr

end M50

section M51

open CostBenefit

variable {Θ X A : Type*} [Fintype Θ] [Fintype X] [Fintype A] [Nonempty A]

def M51_1 (π : Θ → ℝ) (u : A → Θ → ℝ) (P : Θ → X → ℝ) (k : ℝ) : Prop := k ≤ voi π u P

theorem M51_1_iff (π : Θ → ℝ) (u : A → Θ → ℝ) (P : Θ → X → ℝ) (k : ℝ) :
    M51_1 π u P k ↔ Speech.value π u (noInfo P) ≤ Speech.value π u P - k :=
  (eia_worth_iff π u P k).symm

def M51_1n (π : Θ → ℝ) (u : A → Θ → ℝ) (P : Θ → X → ℝ) (k : ℝ) : Prop :=
  (∃ a₀, ∀ x a, Speech.gain π u P a x ≤ Speech.gain π u P a₀ x) → 0 < k → ¬ M51_1 π u P k

theorem M51_1n_iff (π : Θ → ℝ) (u : A → Θ → ℝ) (P : Θ → X → ℝ) (k : ℝ) : M51_1n π u P k ↔ True := by
  refine iff_true_intro fun ⟨a₀, h⟩ hk hle => ?_
  have := voi_zero_of_common_best a₀ h
  unfold M51_1 at hle; linarith

end M51

section M52

open CostBenefit

def M52_1c (c t : ℝ) : Prop := 0 < c → 0 ≤ t → choice c t 0 0 = false

theorem M52_1c_iff (c t : ℝ) : M52_1c c t ↔ True :=
  iff_true_intro fun hc ht => charge_invites_dumping hc ht

def M52_1 (c h : ℝ) : Prop := socialCost c h (choice c 0 0 h) = min c h

theorem M52_1_iff (c h : ℝ) : M52_1 c h ↔ True := iff_true_intro (deposit_cost c h)

end M52

section M114

def M114_1 (n : ℕ) (w g c k : ℝ) : Prop :=
  0 ≤ k → c ≤ (n + 1) * k → c ≤ g →
    ∀ φ, Chooser φ → n * φ (w - k) + φ (w + g - k) ≤ n * φ w + φ (w + g - c)

theorem M114_1_iff (n : ℕ) (w g c k : ℝ) : M114_1 n w g c k ↔ True :=
  iff_true_intro fun hk hck hg _ hφ => Transitions.legacy_liability hφ hk hck hg

def M114_1cap (n : ℕ) (w g m kr k' : ℝ) : Prop :=
  0 ≤ k' → m ≤ (n + 1) * k' → m ≤ g →
    ∀ φ, Chooser φ → n * φ (w - (kr + k')) + φ (w + g - (kr + k')) ≤ n * φ (w - kr) + φ (w + g - m - kr)

theorem M114_1cap_iff (n : ℕ) (w g m kr k' : ℝ) : M114_1cap n w g m kr k' ↔ True :=
  iff_true_intro fun hk hm hg _ hφ => Transitions.legacy_capped hφ hk hm hg

end M114

end Market
end Clauses
end Lex
