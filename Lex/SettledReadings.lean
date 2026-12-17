import Lex.K56Liberty
import Lex.LifeMoments
import Lex.VeilRobust
import Lex.Admission
import Lex.ConstSwitch
import Lex.CoreExtSilence
import Lex.StepsMin

open Finset Filter

namespace Lex.SettledReadings

section Draw

noncomputable def outcomewise (φ : ℝ → ℝ) (x y : ℝ) : ℝ := (φ x + φ y) / 2

noncomputable def averaged (φ : ℝ → ℝ) (x y : ℝ) : ℝ := φ ((x + y) / 2)

theorem outcomewise_le_averaged {φ : ℝ → ℝ} (hφ : Chooser φ) (x y : ℝ) : outcomewise φ x y ≤ averaged φ x y := by
  have h := Chooser.jensen2 hφ (p := 1 / 2) (a := x) (b := y) (by norm_num) (by norm_num)
  unfold outcomewise averaged
  rw [show (1 : ℝ) / 2 * x + (1 - 1 / 2) * y = (x + y) / 2 by ring] at h
  linarith

theorem outcomewise_id (x y : ℝ) : outcomewise id x y = averaged id x y := by
  simp only [outcomewise, averaged, id]

theorem outcomewise_differs {x y : ℝ} (hxy : x ≠ y) :
    outcomewise (fun z => min z ((x + y) / 2)) x y < averaged (fun z => min z ((x + y) / 2)) x y := by
  unfold outcomewise averaged
  dsimp only
  rw [min_self]
  rcases lt_or_gt_of_ne hxy with h | h
  · rw [min_eq_left (by linarith : x ≤ (x + y) / 2), min_eq_right (by linarith : (x + y) / 2 ≤ y)]; linarith
  · rw [min_eq_right (by linarith : (x + y) / 2 ≤ x), min_eq_left (by linarith : y ≤ (x + y) / 2)]; linarith

end Draw

section Liberty

variable {W : World}

structure Provision (W : World) where
  forbids : W.Being → W.Liberty → Prop
  price : W.Being → W.Liberty → ℝ
  withholdsPower : W.Being → Prop

def recognitionBar : Provision W := ⟨fun _ _ => False, fun _ _ => 0, fun _ => True⟩

def joinConsent : Provision W := ⟨fun _ _ => False, fun _ _ => 0, fun _ => True⟩

def exitCharge (k : ℝ) : Provision W := ⟨fun _ _ => False, fun _ _ => k, fun _ => False⟩

def noProvision : Provision W := ⟨fun _ _ => False, fun _ _ => 0, fun _ => False⟩

variable {C : Contract W} (prov : C.Law → Provision W)

theorem curtails_nothing_of (hR : K56Liberty.ForbidReading C fun l => (prov l).forbids) {l : C.Law}
    (hl : ∀ b x, ¬ (prov l).forbids b x) : ∀ b x, C.free l b x :=
  K56Liberty.free_of_forbidsNothing (forbids := fun l => (prov l).forbids) hR hl

theorem recognitionBar_curtails_nothing (hR : K56Liberty.ForbidReading C fun l => (prov l).forbids) {l : C.Law}
    (hl : prov l = recognitionBar) : ∀ b x, C.free l b x :=
  curtails_nothing_of prov hR fun b x => by rw [hl]; exact id

theorem joinConsent_curtails_nothing (hR : K56Liberty.ForbidReading C fun l => (prov l).forbids) {l : C.Law}
    (hl : prov l = joinConsent) : ∀ b x, C.free l b x :=
  curtails_nothing_of prov hR fun b x => by rw [hl]; exact id

theorem exitCharge_curtails_nothing (hR : K56Liberty.ForbidReading C fun l => (prov l).forbids) {l : C.Law} {k : ℝ}
    (hl : prov l = exitCharge k) : ∀ b x, C.free l b x :=
  curtails_nothing_of prov hR fun b x => by rw [hl]; exact id

theorem exitCharge_step2_const (hR : K56Liberty.ForbidReading C fun l => (prov l).forbids) {S : Set C.Law}
    (hS : ∀ l ∈ S, prov l = noProvision ∨ ∃ k, prov l = exitCharge k) (compt : C.State → W.Being → Prop)
    (lift : C.Law → W.Being → W.Liberty → C.Law) :
    ∀ a ∈ S, ∀ b ∈ S, (Contract.WeighedFreedomStrict C compt lift a ↔ Contract.WeighedFreedomStrict C compt lift b) := by
  refine K56Liberty.step2_const_of_forbidsNothing (forbids := fun l => (prov l).forbids) hR (fun l hl b x => ?_) compt
    lift
  show ¬ (prov l).forbids b x
  rcases hS l hl with h | ⟨k, h⟩ <;> rw [h] <;> exact id

end Liberty

section Life

variable {W : World} {C : Contract W} {τ : Type*} [Fintype τ]

theorem contract_is_life_form (T : ℕ) (φ : ℝ → ℝ) (l : C.Law) (d r : C.State → W.Being → τ → ℝ)
    (hdec : ∀ s b, C.welfare l s b = LifeMoments.total (d s b) (r s b)) :
    C.value T φ l = ∑ s ∈ C.states, ∑ b ∈ W.upto T, C.prob s * C.chance b * φ (LifeMoments.total (d s b) (r s b)) := by
  simp only [Contract.value, hdec]

theorem positionSpan_breaks_scale :
    (∑ b : Fin 2, (1 / 2 : ℝ) * (![1, 0] : Fin 2 → ℝ) b < ∑ b : Fin 2, (1 / 2 : ℝ) * (![0, 3 / 2] : Fin 2 → ℝ) b) ∧
      ∑ b : Fin 2, (1 / 2 : ℝ) * ((![0, 3 / 2] : Fin 2 → ℝ) b / (![1, 2] : Fin 2 → ℝ) b) <
        ∑ b : Fin 2, (1 / 2 : ℝ) * ((![1, 0] : Fin 2 → ℝ) b / (![1, 2] : Fin 2 → ℝ) b) := by
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

end Life

section Ambiguity

variable {W : World} {C : Contract W}

theorem meu_iff_admission {P : Set (C.State → W.Being → ℝ)} {l l' : C.Law} :
    VeilRobust.MEUPrefers C P l l' ↔
      ∀ᶠ T in atTop, Admission.WeakOn P (fun ω φ => VeilRobust.valueW C ω T φ l)
        (fun ω φ => VeilRobust.valueW C ω T φ l') := by
  rw [VeilRobust.meuPrefers_iff]
  rfl

theorem robustSuperior_beats_eventually {P : Set (C.State → W.Being → ℝ)} {l l' : C.Law}
    (h : VeilRobust.RobustSuperior C P l l') :
    ∀ᶠ T in atTop, Admission.Beats P (fun ω φ => VeilRobust.valueW C ω T φ l)
      (fun ω φ => VeilRobust.valueW C ω T φ l') := by
  obtain ⟨hw, ω, hω, φ, hφ, hs⟩ := h
  exact (hw.and hs).mono fun T hT => ⟨fun θ hθ ψ hψ => hT.1 θ hθ ψ hψ, ω, hω, φ, hφ, hT.2⟩

end Ambiguity

section Across

variable {Law Θ : Type*}

def JAcross (F : Set Law) (A : Set Θ) (val : Law → Θ → (ℝ → ℝ) → ℝ) : Set Law :=
  {l | l ∈ F ∧ ∀ l' ∈ F, ¬ Admission.Beats A (val l') (val l)}

theorem tests_across (Ps : List (Law → Prop)) (F : Set Law) (A : Set Θ) (val : Law → Θ → (ℝ → ℝ) → ℝ) :
    MinCascade.undom Ps (JAcross F A val) ⊆ JAcross F A val ∧
      ∀ l, (∃ l' ∈ F, Admission.Beats A (val l') (val l)) → l ∉ MinCascade.undom Ps (JAcross F A val) := by
  refine ⟨fun l hl => hl.1, fun l ⟨l', hl', hb⟩ hl => hl.1.2 l' hl' hb⟩

end Across

section Rights

variable {W : World} (C : Contract W)

def General (l : C.Law) : Prop :=
  ∃ R : W.Right → Prop, ∀ b r, W.capable b r → (C.holds l b r ↔ R r)

variable {C}

theorem rightsTest_of_general {l : C.Law} (h : General C l) : Contract.RightsTest C l := by
  obtain ⟨R, hR⟩ := h
  intro r b b' hb hb' _
  rw [hR b r hb, hR b' r hb']

theorem rights_const_of_general {S : Set C.Law} (hS : ∀ l ∈ S, General C l) :
    ∀ a ∈ S, ∀ b ∈ S, (Contract.RightsTest C a ↔ Contract.RightsTest C b) :=
  fun a ha b hb => iff_of_true (rightsTest_of_general (hS a ha)) (rightsTest_of_general (hS b hb))

theorem rights_drops_out {S : Set C.Law} (hS : ∀ l ∈ S, General C l)
    (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ) (compt : C.State → W.Being → Prop)
    (lift : C.Law → W.Being → W.Liberty → C.Law) (t : ℝ) :
    Contract.OrderOfDecision C A S compt lift t =
      MinCascade.undom [Contract.SufferingTest C A S, Contract.WeighedFreedomStrict C compt lift, Contract.Floor C t] S := by
  unfold Contract.OrderOfDecision Contract.odTests
  have h := StepsMin.undom_erase_const [Contract.SufferingTest C A S, Contract.WeighedFreedomStrict C compt lift]
    [Contract.Floor C t] (Contract.RightsTest C) (S := S) (rights_const_of_general hS)
  simpa using h

theorem piercing_rights_const {shield pierce : C.Law} (hs : General C shield) (hp : General C pierce) :
    Contract.RightsTest C shield ∧ Contract.RightsTest C pierce :=
  ⟨rightsTest_of_general hs, rightsTest_of_general hp⟩

end Rights

section Switch

noncomputable def switchBand (N : ℕ) (hN : 6 ≤ N) (D : ℝ) (hD : 0 < D) (m : ℝ) (hm : 0 ≤ m) : ConstSwitch.SW where
  N := N
  k := 5
  D := D
  δ := m * D / N
  k_gt := by norm_num
  kN := hN
  D_pos := hD
  δ_nonneg := by
    have : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    positivity

theorem band_both (N : ℕ) (hN : 6 ≤ N) (D : ℝ) (hD : 0 < D) :
    Admission.Split (Set.Icc (3 : ℝ) 80)
      (fun m φ => if hm : 0 ≤ m then (switchBand N hN D hD m hm).vPerm φ else 0)
      (fun m φ => if hm : 0 ≤ m then (switchBand N hN D hD m hm).vBan φ else 0) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  refine Admission.split_of_opposed ⟨80, ⟨by norm_num, le_rfl⟩, id, chooser_id, ?_⟩
    ⟨3, ⟨le_rfl, by norm_num⟩, id, chooser_id, ?_⟩
  · simp only [dif_pos (by norm_num : (0 : ℝ) ≤ 80), ConstSwitch.SW.vPerm_id, ConstSwitch.SW.vBan_id, switchBand]
    have : (N : ℝ) * (80 * D / N) = 80 * D := by field_simp
    push_cast
    nlinarith
  · simp only [dif_pos (by norm_num : (0 : ℝ) ≤ 3), ConstSwitch.SW.vPerm_id, ConstSwitch.SW.vBan_id, switchBand]
    have : (N : ℝ) * (3 * D / N) = 3 * D := by field_simp
    push_cast
    nlinarith

end Switch

section Silence

noncomputable def posterior (ξ m : ℝ) : ℝ := ξ * m / (ξ * m + (1 - ξ))

theorem fewfree_either_reading {ξ m : ℝ} (h0 : 0 ≤ ξ) (h1 : ξ < 1) (hm0 : 0 ≤ m) :
    (ξ ≤ 1 / 4 → m ≤ 1 → CoreExtSilence.expressRate ξ m < CoreExtSilence.silenceRate ξ) ∧
      (posterior ξ m ≤ 1 / 4 → CoreExtSilence.expressRate ξ m < CoreExtSilence.silenceRate ξ) := by
  refine ⟨fun hξ hm => CoreExtSilence.express_lower_of_lt_half h0 (by linarith) hm, fun hp => ?_⟩
  rw [CoreExtSilence.express_lower_iff_posterior h0 h1 hm0]
  unfold posterior at hp
  linarith

end Silence

end Lex.SettledReadings
