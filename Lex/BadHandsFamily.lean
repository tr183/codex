import Lex.Axioms
import Lex.GeneralTheorems
import Lex.Concentration
import Lex.Catastrophe
import Lex.Corporations

open Finset

namespace Lex.BadHandsFamily

variable {W : World} {C : Contract W}

theorem harmInBadHands_paretoBetter {l l' : C.Law} {k t : W.Being} (h : Contract.HarmInBadHands C l l' k t) :
    C.ParetoBetter l' l := by
  refine ⟨fun s b => ?_, ?_⟩
  · by_cases hb : b = t
    · subst hb; exact h.victim_le s
    · exact h.others_le s b hb
  · obtain ⟨s₀, hs₀⟩ := (C.bad_possible k h.actor).1
    exact ⟨s₀, t, h.victim_lt s₀ hs₀⟩

theorem harmInBadHands_superior' {l l' : C.Law} {k t : W.Being} (h : Contract.HarmInBadHands C l l' k t) :
    C.Superior l' l :=
  Contract.superior_of_paretoBetter (harmInBadHands_paretoBetter h)

theorem badMinority_of_EC_mean (hE : C.EqualBadChance) (A : Finset W.Being) (hA : ∀ b, W.actor b → b ∈ A)
    (hAact : ∀ b ∈ A, W.actor b)
    (hmean : 2 * ∑ b ∈ A, Contract.pBad C b < (A.card : ℝ) * ∑ s ∈ C.states, C.prob s) : BadMinority C := by
  refine ⟨fun b hb => ?_⟩
  have heq : ∑ a ∈ A, Contract.pBad C a = (A.card : ℝ) * Contract.pBad C b := by
    rw [Finset.sum_congr rfl (fun a ha => hE.pBad_eq (hAact a ha) hb), Finset.sum_const, nsmul_eq_mul]
  have hc : (0 : ℝ) < A.card := by exact_mod_cast Finset.card_pos.2 ⟨b, hA b hb⟩
  rw [heq] at hmean
  show 2 * Contract.pBad C b < ∑ s ∈ C.states, C.prob s
  nlinarith

theorem EC_mean_of_badMinority (h : BadMinority C) (A : Finset W.Being) (hAact : ∀ b ∈ A, W.actor b)
    (hne : A.Nonempty) :
    2 * ∑ b ∈ A, Contract.pBad C b < (A.card : ℝ) * ∑ s ∈ C.states, C.prob s := by
  rw [Finset.mul_sum, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul]
  exact Finset.sum_lt_sum_of_nonempty hne fun b hb => by
    simpa using h.lt_half b (hAact b hb)

open Classical in
noncomputable def exposureToHazard (E : Concentration.Exposure C) : Catastrophe.Hazard C where
  after s b := decide (E.exposed s b)
  q _ := E.p
  uniform b := by simpa using E.uniform b
  q_mem _ := E.p_mem
  inhabited := E.inhabited

open Classical in
def hazardToExposure (Z : Catastrophe.Hazard C) (p : ℝ) (hq : ∀ n, Z.q n = p) : Concentration.Exposure C where
  exposed s b := Z.after s b = true
  p := p
  uniform b := by rw [← hq (W.gen b)]; convert Z.uniform b using 2; ext; simp
  inhabited := Z.inhabited

theorem mass_pos_of_nonempty [h : Nonempty C.State] : 0 < ∑ s ∈ C.states, C.prob s := by
  obtain ⟨s⟩ := h
  exact Finset.sum_pos (fun s _ => C.prob_pos s) ⟨s, C.mem_states s⟩

open Classical in
noncomputable def hazardOfGen [Nonempty C.State] (A : C.State → ℕ → Bool) : Catastrophe.Hazard C where
  after s b := A s (W.gen b)
  q n := (∑ s ∈ C.states.filter (fun s => A s n = true), C.prob s) / ∑ s ∈ C.states, C.prob s
  uniform b := by rw [div_mul_cancel₀ _ (mass_pos_of_nonempty (C := C)).ne']
  q_mem n := by
    have hm := mass_pos_of_nonempty (C := C)
    refine ⟨div_nonneg (Finset.sum_nonneg fun s _ => (C.prob_pos s).le) hm.le, (div_le_one hm).2 ?_⟩
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun s _ _ => (C.prob_pos s).le
  inhabited := inferInstance

open Classical in
noncomputable def exposureOfHolders [Nonempty C.State] (hE : C.EqualBadChance) (holder : W.Being → W.Being)
    (hh : ∀ b, W.actor (holder b)) (a : W.Being) (ha : W.actor a) : Concentration.Exposure C where
  exposed s b := C.bad s (holder b)
  p := Contract.pBad C a / ∑ s ∈ C.states, C.prob s
  uniform b := by
    rw [div_mul_cancel₀ _ (mass_pos_of_nonempty (C := C)).ne']
    exact hE.pBad_eq (hh b) ha
  inhabited := inferInstance

open Classical in

noncomputable def exposureOfOneHolder [Nonempty C.State] (a : W.Being) : Concentration.Exposure C where
  exposed s _ := C.bad s a
  p := Contract.pBad C a / ∑ s ∈ C.states, C.prob s
  uniform _ := by
    rw [div_mul_cancel₀ _ (mass_pos_of_nonempty (C := C)).ne']
    rfl
  inhabited := inferInstance

open Classical in

def CtrlInvariant (C : Contract W) {K : Type*} (ctrl : W.Being ⊕ W.Entity → K) (H : Finset (W.Being ⊕ W.Entity)) :
    Prop :=
  ∀ l l' : C.Law, (∀ s d c, Contract.ctrlPower C ctrl H l' s d c = Contract.ctrlPower C ctrl H l s d c) →
    ∀ s b, C.welfare l' s b = C.welfare l s b

open Classical in
theorem ctrlInvariant_of_badHands {owner : W.Being ⊕ W.Entity → W.Being} {H : Finset (W.Being ⊕ W.Entity)}
    {F : C.State → W.Being → (Domain → ℝ) → ℝ} (hB : Corporations.BadHands C owner H F) :
    CtrlInvariant C owner H :=
  fun _ _ hagg s b => hB.welfare_eq owner (fun s c => C.bad s c) (fun _ _ => Iff.rfl) hagg s b

open Classical in

theorem commonControl_justified_iff' {K : Type*} {ctrl : W.Being ⊕ W.Entity → K} {H : Finset (W.Being ⊕ W.Entity)}
    (hI : CtrlInvariant C ctrl H) {l l' : C.Law} (hf : l ∈ C.feasible) (hf' : l' ∈ C.feasible)
    (hagg : ∀ s d c, Contract.ctrlPower C ctrl H l' s d c = Contract.ctrlPower C ctrl H l s d c) :
    C.Justified l ↔ C.Justified l' :=
  General.justified_iff_congr hf hf' (hI l l' hagg)

end Lex.BadHandsFamily
