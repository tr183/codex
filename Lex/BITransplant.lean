import Lex.BodilyIntegrity
import Lex.TransplantOneOff

open Finset

namespace Lex
namespace BITransplant

open BodilyIntegrity

structure Stake (ι : Type*) where
  n : ℝ
  N : ℝ
  t : ℝ
  b : ℝ
  h : ℝ
  d : ℝ
  s : ι → ℝ
  g : ι → ℝ

variable {W : World} {C : Contract W}

structure Menu (τ : TakingMap C) (ι : Type*) where
  organ : ι → Organ
  part : ι → Bool
  ground : Ground
  donor : Stake ι → W.Being
  ban : Stake ι → C.Law
  permit : Stake ι → C.Law
  permit_takes : ∀ x i, (⟨true, false, .organ (organ i) (part i), .transplant, ground⟩ : TakingKind) ∈
    τ.takes (permit x) (donor x)
  ban_respects : ∀ x, Respects τ (ban x)

namespace Menu

variable {τ : TakingMap C} {ι : Type*} (M : Menu τ ι)

theorem permit_taking_violates (i : ι) :
    violates (⟨true, false, .organ (M.organ i) (M.part i), .transplant, M.ground⟩ : TakingKind) = true := rfl

theorem permit_infeasible [Nonempty ι] (x : Stake ι) : M.permit x ∉ (limitBI τ).feasible := fun hl =>
  not_takes_of_violates τ hl (M.donor x) (M.permit_taking_violates (Classical.arbitrary ι))
    (M.permit_takes x (Classical.arbitrary ι))

theorem permit_not_justified [Nonempty ι] (x : Stake ι) : ¬ (limitBI τ).Justified (M.permit x) :=
  fun h => M.permit_infeasible x h.1

theorem feasible_eq_ban [Nonempty ι] (x : Stake ι) (hmenu : C.feasible = {M.ban x, M.permit x}) (l : C.Law) :
    l ∈ (limitBI τ).feasible ↔ l = M.ban x := by
  constructor
  · intro hl
    have h1 : l ∈ C.feasible := hl.1
    rw [hmenu] at h1
    rcases h1 with h1 | h1
    · exact h1
    · exact absurd (h1 ▸ hl) (M.permit_infeasible x)
  · rintro rfl
    exact ⟨by rw [hmenu]; exact Or.inl rfl, M.ban_respects x⟩

theorem ban_justified [Nonempty ι] (x : Stake ι) (hmenu : C.feasible = {M.ban x, M.permit x}) :
    (limitBI τ).Justified (M.ban x) := by
  refine ⟨(M.feasible_eq_ban x hmenu _).2 rfl, fun l' hl' => ?_⟩
  have e : l' = M.ban x := (M.feasible_eq_ban x hmenu l').1 hl'
  rw [e]
  exact Contract.superior_irrefl (C := limitBI τ) _

theorem ban_only_justified [Nonempty ι] (x : Stake ι) (hmenu : C.feasible = {M.ban x, M.permit x}) (l : C.Law) :
    (limitBI τ).Justified l ↔ l = M.ban x :=
  ⟨fun h => (M.feasible_eq_ban x hmenu l).1 h.1, by rintro rfl; exact M.ban_justified x hmenu⟩

theorem split_closed [Fintype ι] [Nonempty ι] (x : Stake ι) (hmenu : C.feasible = {M.ban x, M.permit x})
    (_hsplit : x.n * x.d < x.N * TransplantOneOff.yield x.t x.b x.h x.s x.g) :
    TransplantOneOff.banV x.n x.N x.t x.g id < TransplantOneOff.permV x.n x.N x.t x.b x.h x.d x.s x.g id ∧
      ¬ (limitBI τ).Justified (M.permit x) ∧ (limitBI τ).Justified (M.ban x) :=
  ⟨(TransplantOneOff.util_iff _ _ _ _ _ _ _ _).2 _hsplit, M.permit_not_justified x, M.ban_justified x hmenu⟩

theorem derived_ban_agrees [Fintype ι] [Nonempty ι] (x : Stake ι) (hmenu : C.feasible = {M.ban x, M.permit x})
    (hh : 0 < x.h) (hg0 : ∀ i, 0 ≤ x.g i) (hgh : ∀ i, x.g i ≤ x.h) (hs0 : ∀ i, 0 ≤ x.s i)
    (hs1 : ∀ i, x.s i ≤ 1) (ht : 0 ≤ x.t) (hN : 0 ≤ x.N) (hb : 0 ≤ x.b) (hd : 0 ≤ x.d)
    (hfit : x.N * (1 + x.b) + ∑ i, x.N * x.t * (1 - x.s i) ≤ x.n)
    (hY : TransplantOneOff.gain x.t x.s x.g ≤ (1 + x.b) * x.h) :
    (∀ φ, Chooser φ → TransplantOneOff.permV x.n x.N x.t x.b x.h x.d x.s x.g φ ≤
        TransplantOneOff.banV x.n x.N x.t x.g φ) ∧ (limitBI τ).Justified (M.ban x) :=
  ⟨fun _ hφ => TransplantOneOff.ban_of_gain_le hh hg0 hgh hs0 hs1 ht hN hb hd hfit hY hφ,
    M.ban_justified x hmenu⟩

theorem derived_certain_agrees [Fintype ι] [Nonempty ι] {n N h G : ℝ} {g : ι → ℝ} (x : Stake ι)
    (hmenu : C.feasible = {M.ban x, M.permit x}) (hG0 : 0 ≤ G) (hG : ∀ i, g i ≤ G) (hGh : G < h)
    (hg0 : ∀ i, 0 ≤ g i) (hN : 0 < N) (hfit : N ≤ n) :
    ¬ OneOffKilling.LSup (TransplantOneOff.permV n N 1 0 h 0 (fun _ => 1) g) (TransplantOneOff.banV n N 1 g) ∧
      (limitBI τ).Justified (M.ban x) :=
  ⟨TransplantOneOff.certain_never_superior hG0 hG hGh hg0 hN hfit, M.ban_justified x hmenu⟩

end Menu

end BITransplant
end Lex
