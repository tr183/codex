import Lex.Education
import Lex.EducationII
import Lex.EqualityII
import Lex.StatusProxies

open Finset Filter

namespace Lex
namespace Clauses
namespace Market

section Contracts

variable {W : World} {C : Contract W}

def M115_1 (C : Contract W) (G : Finset W.Being) (lP lB : C.Law) (v : ℝ) : Prop :=
  Contract.Pool C G lP lB v → ∀ s₀ b₀, b₀ ∈ G → C.welfare lP s₀ b₀ < v → C.Superior lB lP

theorem M115_1_iff (G : Finset W.Being) (lP lB : C.Law) (v : ℝ) : M115_1 C G lP lB v ↔ True :=
  iff_true_intro fun h _ _ hb hlow => Education.basic_education_superior h hb hlow

end Contracts

def M116_1 (φ : ℝ → ℝ) (p q yL yH K θ : ℝ) : Prop :=
  θ * (p * yL + q * yH) = (p + q) * K →
    p * φ (yL - K) + q * φ (yH - K) ≤ p * φ ((1 - θ) * yL) + q * φ ((1 - θ) * yH)

theorem M116_1_iff {φ : ℝ → ℝ} (hφ : Chooser φ) {p q yL yH K θ : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : 0 < p + q)
    (hy : yL ≤ yH) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) : M116_1 φ p q yL yH K θ ↔ True :=
  iff_true_intro fun hfair => Education.icl_ge_mortgage hφ hp hq hpq hy hθ0 hθ1 hfair

def M117_3 (p m H q g : ℝ) : Prop := p * (m * H) ≤ (1 - p) * (q * g)

theorem M117_3_iff (p m H q g : ℝ) : M117_3 p m H q g ↔ ¬ (p * (m * (-H)) + (1 - p) * (q * g) < 0) := by
  rw [Education.ban_iff, not_lt]
  rfl

def M117_5 (a b : ℝ) : Prop := ∀ w, StatusProxies.wloss a b (a / (a + b)) ≤ StatusProxies.wloss a b w

theorem M117_5_iff {a b : ℝ} (h : 0 < a + b) : M117_5 a b ↔ True :=
  iff_true_intro fun w => StatusProxies.weight_optimal h w

def M117_5c (a b : ℝ) : Prop := a / (a + b) = 1

theorem M117_5c_iff {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) : M117_5c a b ↔ b = 0 :=
  StatusProxies.weight_eq_one_iff ha hb

def M136_2 (e₀ β ε : ℝ) : Prop :=
  EducationII.causeErr e₀ β 1 - EducationII.causeErr e₀ β ε = (1 - ε) * β * (1 - e₀)

theorem M136_2_iff (e₀ β ε : ℝ) : M136_2 e₀ β ε ↔ True :=
  iff_true_intro (EducationII.cause_gap e₀ β ε)

def M137_3 (b qL qH : ℝ) : Prop := EducationII.payTen b qL < EducationII.payTen b qH

theorem M137_3_iff {b qL qH : ℝ} (hb : 0 < b) (h : qL < qH) : M137_3 b qL qH ↔ True :=
  iff_true_intro (EducationII.carmichael_tenure hb h)

def M139_1 (A B π : ℝ) : Prop := EducationII.discThr A B < π

theorem M139_1_iff {A B π : ℝ} (hA : 0 < A) (hB : 0 < B) :
    M139_1 A B π ↔ EducationII.findLoss A π < EducationII.clearLoss B π :=
  (EducationII.find_better_iff hA hB).symm

def M139_1r (A A' B B' : ℝ) : Prop :=
  (A < A' → EducationII.discThr A B < EducationII.discThr A' B) ∧
    (B < B' → EducationII.discThr A B' < EducationII.discThr A B)

theorem M139_1r_iff {A A' B B' : ℝ} (hA : 0 < A) (hB : 0 < B) : M139_1r A A' B B' ↔ True := by
  refine iff_true_intro ⟨fun h => EducationII.discThr_strictMono hA hB h, fun h => ?_⟩
  unfold EducationII.discThr
  exact div_lt_div_of_pos_left hA (by linarith) (by linarith)

def M139_2 (B : ℝ) : Prop :=
  EducationII.discThr (B / 3) B = 1 / 4 ∧ EducationII.discThr B B = 1 / 2 ∧ EducationII.discThr (3 * B) B = 3 / 4

theorem M139_2_iff {B : ℝ} (hB : 0 < B) : M139_2 B ↔ True := by
  refine iff_true_intro ⟨?_, ?_, ?_⟩ <;> unfold EducationII.discThr <;> field_simp <;> ring

def M139_2u (A B t : ℝ) : Prop :=
  ∀ π, min t (EducationII.discThr A B) < π → π < max t (EducationII.discThr A B) →
    EducationII.ruleLoss A B (EducationII.discThr A B) π < EducationII.ruleLoss A B t π

theorem M139_2u_iff {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (t : ℝ) : M139_2u A B t ↔ True := by
  refine iff_true_intro fun π h1 h2 => ?_
  set d := EducationII.discThr A B with hd
  have hAB : 0 < A + B := by linarith
  rcases lt_trichotomy t d with htd | htd | htd
  · rw [min_eq_left htd.le] at h1
    rw [max_eq_right htd.le] at h2
    unfold EducationII.ruleLoss
    rw [if_neg (not_lt.2 h2.le), if_pos h1]
    unfold EducationII.findLoss EducationII.clearLoss
    have : π * (A + B) < A := by
      have := h2; rw [hd] at this; unfold EducationII.discThr at this
      rwa [lt_div_iff₀ hAB] at this
    nlinarith
  · subst htd
    rw [min_self] at h1; rw [max_self] at h2
    exact absurd (h1.trans h2) (lt_irrefl _)
  · rw [min_eq_right htd.le] at h1
    rw [max_eq_left htd.le] at h2
    unfold EducationII.ruleLoss
    rw [if_pos h1, if_neg (not_lt.2 h2.le)]
    exact (EducationII.find_better_iff hA hB).2 h1

def M139_4 (θ δ L k _k' : ℝ) : Prop := (1 - θ) * δ * L < k

def M139_4_fix (θ δ L k k' : ℝ) : Prop := (1 - θ) * δ * L < k - k'

theorem M139_4_fix_iff (e θ δ L k k' : ℝ) :
    M139_4_fix θ δ L k k' ↔ EducationII.qLoss e (θ * δ) L k' < EducationII.qLoss e δ L k :=
  (EducationII.indirect_better_iff e δ θ L k k').symm

theorem M139_4_gap {θ δ L k k' : ℝ} (hk' : 0 ≤ k') :
    (M139_4 θ δ L k k' ↔ M139_4_fix θ δ L k k') ↔ ¬ ((1 - θ) * δ * L < k ∧ k - k' ≤ (1 - θ) * δ * L) := by
  unfold M139_4 M139_4_fix
  constructor
  · rintro h ⟨h1, h2⟩
    exact absurd (h.1 h1) (not_lt.2 h2)
  · intro h
    refine ⟨fun h1 => not_le.1 fun h2 => h ⟨h1, h2⟩, fun h1 => by linarith⟩

def M140_1 {α : Type*} (A : Finset α) (κ : α → ℝ) (gain : ℝ) : Prop :=
  A.Nonempty → ∃ x₀ ∈ A, ∀ x ∈ A, gain - κ x ≤ gain - κ x₀

theorem M140_1_iff {α : Type*} (A : Finset α) (κ : α → ℝ) (gain : ℝ) : M140_1 A κ gain ↔ True :=
  iff_true_intro fun hA => EqualityII.cheapest_adaptation hA κ gain

def M140_4 (gain cost : ℝ) : Prop := cost ≤ gain

theorem M140_4_iff (base gain cost : ℝ) : M140_4 gain cost ↔ base ≤ base + gain - cost :=
  (EqualityII.reasonable_iff base gain cost).symm

end Market
end Clauses
end Lex
