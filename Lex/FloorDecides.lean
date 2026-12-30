import Lex.Step1Goods
import Lex.OrdinalSuffering
import Lex.CoreAPG
import Lex.Composition

namespace Lex.FloorDecides

open Finset Contract MinCascade

section Contract

variable {W : World} {C : Contract W} {g d : C.Law → C.State → W.Being → ℝ} {σ : ℝ → ℝ} {θ t : ℝ}

theorem suffering_eq_zero_of_floor (hD : Step1Goods.Deprivation C g d σ θ)
    (hw : ∀ l s b, C.welfare l s b = g l s b - C.suffering l s b) (hθ : θ ≤ t) {l : C.Law} (hd : ∀ s b, d l s b = 0)
    (hl : Floor C t l) (s : C.State) (b : W.Being) : C.suffering l s b = 0 := by
  have h := hl s b
  rw [hw] at h
  rw [hD.split, hd, hD.zero _ (by linarith [C.suffering_nonneg l s b]), add_zero]

theorem floor_iff_goods (hD : Step1Goods.Deprivation C g d σ θ)
    (hw : ∀ l s b, C.welfare l s b = g l s b - C.suffering l s b) (hθ : θ ≤ t) {l : C.Law} (hd : ∀ s b, d l s b = 0) :
    Floor C t l ↔ ∀ s b, t ≤ g l s b := by
  refine ⟨fun h s b => ?_, fun h s b => ?_⟩
  · have := h s b
    rw [hw] at this
    linarith [C.suffering_nonneg l s b]
  · rw [hw, hD.split, hd, hD.zero _ (hθ.trans (h s b))]
    linarith [h s b]

theorem order_eq_floor_of_mono {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ}
    (hA : ∀ u v : C.State → W.Being → ℝ, (∀ s b, u s b ≤ v s b) → ∀ s b, A u s b ≤ A v s b) {S : Set C.Law}
    {compt : C.State → W.Being → Prop} (hF : ∀ a ∈ S, ∀ b ∈ S, FreedomTest C compt a → FreedomTest C compt b)
    (hR : ∀ a ∈ S, ∀ b ∈ S, AlikeReading.RightsTestR C A a → AlikeReading.RightsTestR C A b)
    (hz : ∀ l ∈ S, Floor C t l → ∀ s b, C.suffering l s b = 0) (hS : ∃ w ∈ S, Floor C t w) :
    OrderOfDecision C A S compt t = {l | l ∈ S ∧ Floor C t l} := by
  have pass : ∀ l ∈ S, Floor C t l → SufferingTest C A S l := by
    intro l hl hfl l' _ hsup
    exfalso
    obtain ⟨φ, hφ, hlt⟩ := hsup.2
    obtain ⟨T, hT⟩ := hlt.exists
    refine absurd hT (not_lt.2 ?_)
    unfold valueP
    refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_left (hφ.1 (hA _ _ (fun s b => ?_) s b)) (mul_pos (C.prob_pos s) (C.chance_pos b)).le
    change -C.suffering l' s b ≤ -C.suffering l s b
    rw [hz l hl hfl s b]
    linarith [C.suffering_nonneg l' s b]
  ext l
  constructor
  · rintro ⟨hl, hnd⟩
    refine ⟨hl, ?_⟩
    by_contra hfl
    obtain ⟨w, hw, hfw⟩ := hS
    refine hnd w hw ⟨fun P hP hPl => ?_, _, (PairModels.mem_odTests C).2 (Or.inr (Or.inr (Or.inr rfl))), hfw, hfl⟩
    rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
    · exact pass w hw hfw
    · exact hF l hl w hw hPl
    · exact hR l hl w hw hPl
    · exact hfw
  · rintro ⟨hl, hfl⟩
    refine ⟨hl, fun b hb hd => ?_⟩
    obtain ⟨-, P, hP, h1, h2⟩ := hd
    rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
    · exact h2 (pass l hl hfl)
    · exact h2 (hF b hb l hl h1)
    · exact h2 (hR b hb l hl h1)
    · exact h2 hfl

theorem order_eq_floor (hD : Step1Goods.Deprivation C g d σ θ)
    (hw : ∀ l s b, C.welfare l s b = g l s b - C.suffering l s b) (hθ : θ ≤ t) {S : Set C.Law}
    (hd : ∀ l ∈ S, ∀ s b, d l s b = 0) {compt : C.State → W.Being → Prop}
    (hF : ∀ a ∈ S, ∀ b ∈ S, FreedomTest C compt a → FreedomTest C compt b)
    (hR : ∀ a ∈ S, ∀ b ∈ S, RightsTest C a → RightsTest C b) (hS : ∃ w ∈ S, ∀ s b, t ≤ g w s b) :
    OrderOfDecision C id S compt t = {l | l ∈ S ∧ ∀ s b, t ≤ g l s b} := by
  rw [order_eq_floor_of_mono (A := id) (fun u v h => h) hF hR
    (fun l hl h => suffering_eq_zero_of_floor hD hw hθ (hd l hl) h)
    (hS.imp fun w h => ⟨h.1, (floor_iff_goods hD hw hθ (hd w h.1)).2 h.2⟩)]
  ext l
  exact and_congr_right fun hl => floor_iff_goods hD hw hθ (hd l hl)

theorem apgProfile_le {cap : W.Being → Prop} {u v : C.State → W.Being → ℝ} (h : ∀ s b, u s b ≤ v s b) (s : C.State)
    (b : W.Being) : C.apgProfile cap u s b ≤ C.apgProfile cap v s b := by
  unfold Contract.apgProfile
  split_ifs
  · rw [Contract.conductPart_eq, Contract.conductPart_eq]
    refine div_le_div_of_nonneg_right ?_ (Contract.classWeight_pos s).le
    unfold Contract.classSum
    exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x b) (C.prob_pos x).le
  · exact h s b

theorem order_eq_floor_apg {cap : W.Being → Prop} (hD : Step1Goods.Deprivation C g d σ θ)
    (hw : ∀ l s b, C.welfare l s b = g l s b - C.suffering l s b) (hθ : θ ≤ t) {S : Set C.Law}
    (hd : ∀ l ∈ S, ∀ s b, d l s b = 0) {compt : C.State → W.Being → Prop}
    (hF : ∀ a ∈ S, ∀ b ∈ S, FreedomTest C compt a → FreedomTest C compt b)
    (hR : ∀ a ∈ S, ∀ b ∈ S, AlikeReading.RightsTestR C (C.apgProfile cap) a →
      AlikeReading.RightsTestR C (C.apgProfile cap) b) (hS : ∃ w ∈ S, ∀ s b, t ≤ g w s b) :
    OrderOfDecision C (C.apgProfile cap) S compt t = {l | l ∈ S ∧ ∀ s b, t ≤ g l s b} := by
  rw [order_eq_floor_of_mono (A := C.apgProfile cap) (fun u v h => apgProfile_le h) hF hR
    (fun l hl h => suffering_eq_zero_of_floor hD hw hθ (hd l hl) h)
    (hS.imp fun w h => ⟨h.1, (floor_iff_goods hD hw hθ (hd w h.1)).2 h.2⟩)]
  ext l
  exact and_congr_right fun hl => floor_iff_goods hD hw hθ (hd l hl)

end Contract

theorem perm_iff_floor {α : Type*} [DecidableEq α] {T : Composition.Tests α} {N : Finset α}
    (hs : ∀ l ∈ T.J N, T.fl l → T.SuffPass (T.J N) l) (hw : ∃ w ∈ T.J N, T.fl w) {a : α} :
    a ∈ T.Perm N ↔ a ∈ T.J N ∧ T.fl a := by
  obtain ⟨w, hwJ, hwf⟩ := hw
  exact ⟨fun ha => ⟨(Composition.Tests.mem_PermOf.1 ha).1,
      Composition.Tests.protected_of_witness hwJ (hs w hwJ hwf) hwf a ha⟩,
    fun h => Composition.Tests.mem_perm_of_both h.1 (hs a h.1 h.2) h.2⟩

end Lex.FloorDecides
