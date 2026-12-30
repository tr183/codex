import Lex.BareLifeCases
import Lex.DreadSym
import Lex.CompelledDonation
import Lex.SanctionCost

namespace Lex.BareLifeBans

open Finset Filter Contract RankedRules
open BareLosses (lostG lost superior_iff_losses prefers_iff_lossesG prefers_iff_losses)

variable {W : World} {C : Contract W}

open Classical in

noncomputable def massOf (C : Contract W) (G : Finset W.Being) (P : C.State → W.Being → Prop) : ℝ :=
  ∑ s ∈ C.states, ∑ b ∈ G, C.prob s * C.chance b * (if P s b then 1 else 0)

theorem massOf_nonneg (G : Finset W.Being) (P : C.State → W.Being → Prop) : 0 ≤ massOf C G P :=
  Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun b _ =>
    mul_nonneg (C.weight_pos s b).le (by split_ifs <;> norm_num)

theorem fall {z x t : ℝ} (ht : 0 ≤ t) :
    max (min z (z - t) - min (z - x) (z - t)) 0 = max (x - t) 0 := by
  rw [min_eq_right (by linarith : z - t ≤ z)]
  rcases le_total x t with h | h
  · rw [min_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
  · rw [min_eq_left (by linarith)]; congr 1; ring

theorem fall_above {z x k : ℝ} (hx : 0 ≤ x) (hk : z ≤ k) : max (min z k - min (z - x) k) 0 = max (x - 0) 0 := by
  rw [min_eq_left hk, min_eq_left (by linarith)]; congr 1; ring

section Life

variable {lB lP : C.Law} {G : Finset W.Being} {victim spared : C.State → W.Being → Prop} {z h D : ℝ}

theorem lost_victims (hh : 0 ≤ h) (hD : 0 ≤ D)
    (hv : ∀ s b, victim s b → C.welfare lB s b = z ∧ C.welfare lP s b = z - h)
    (hs : ∀ s b, spared s b → C.welfare lB s b = z - D ∧ C.welfare lP s b = z)
    (ho : ∀ s b, ¬ victim s b → ¬ spared s b → C.welfare lB s b = C.welfare lP s b)
    {k t : ℝ} (hk : k = z - t ∧ 0 ≤ t ∨ z ≤ k ∧ t = 0) :
    lostG C G lB lP k = massOf C G victim * max (h - t) 0 ∧ lostG C G lP lB k = massOf C G spared * max (D - t) 0 := by
  classical
  have ev : ∀ x : ℝ, 0 ≤ x → max (min z k - min (z - x) k) 0 = max (x - t) 0 := fun x hx => by
    rcases hk with ⟨rfl, ht⟩ | ⟨hk, rfl⟩
    · exact fall ht
    · exact fall_above hx hk
  have ev' : ∀ x : ℝ, 0 ≤ x → max (min (z - x) k - min z k) 0 = 0 := fun x hx =>
    max_eq_right (sub_nonpos.2 (min_le_min_right k (by linarith)))
  constructor <;> unfold lostG massOf <;> rw [Finset.sum_mul] <;> refine Finset.sum_congr rfl fun s _ => ?_ <;>
    rw [Finset.sum_mul] <;> refine Finset.sum_congr rfl fun b _ => ?_ <;> rw [mul_assoc (C.prob s * C.chance b)] <;>
    congr 1
  · by_cases h1 : victim s b
    · rw [(hv s b h1).1, (hv s b h1).2, ev h hh, ite_eq_left h1, one_mul]
    · rw [ite_eq_right h1, zero_mul]
      by_cases h2 : spared s b
      · rw [(hs s b h2).1, (hs s b h2).2, ev' D hD]
      · rw [ho s b h1 h2, sub_self, max_self]
  · by_cases h2 : spared s b
    · rw [(hs s b h2).1, (hs s b h2).2, ev D hD, ite_eq_left h2, one_mul]
    · rw [ite_eq_right h2, zero_mul]
      by_cases h1 : victim s b
      · rw [(hv s b h1).1, (hv s b h1).2, ev' h hh]
      · rw [ho s b h1 h2, sub_self, max_self]

theorem level_cases (z k : ℝ) : ∃ t, k = z - t ∧ 0 ≤ t ∨ z ≤ k ∧ t = 0 := by
  rcases le_total k z with h | h
  · exact ⟨z - k, Or.inl ⟨by ring, sub_nonneg.2 h⟩⟩
  · exact ⟨0, Or.inr ⟨h, rfl⟩⟩

theorem ban_iff (hh : 0 ≤ h) (hD : 0 ≤ D) (hG : ∀ s b, victim s b ∨ spared s b → b ∈ G)
    (hv : ∀ s b, victim s b → C.welfare lB s b = z ∧ C.welfare lP s b = z - h)
    (hs : ∀ s b, spared s b → C.welfare lB s b = z - D ∧ C.welfare lP s b = z)
    (ho : ∀ s b, ¬ victim s b → ¬ spared s b → C.welfare lB s b = C.welfare lP s b) :
    C.Prefers lB lP ↔ massOf C G spared * D ≤ massOf C G victim * h ∧ (0 < massOf C G spared → D ≤ h) := by
  have hout : ∀ s b, b ∉ G → C.welfare lB s b = C.welfare lP s b := fun s b hb =>
    ho s b (fun h1 => hb (hG s b (Or.inl h1))) fun h1 => hb (hG s b (Or.inr h1))
  have hV := massOf_nonneg (C := C) G victim
  have hK := massOf_nonneg (C := C) G spared
  rw [prefers_iff_lossesG hout]
  constructor
  · intro H
    have at_ : ∀ t, 0 ≤ t → massOf C G spared * max (D - t) 0 ≤ massOf C G victim * max (h - t) 0 := fun t ht => by
      have e := lost_victims (G := G) hh hD hv hs ho (k := z - t) (t := t) (Or.inl ⟨rfl, ht⟩)
      have := H (z - t)
      rwa [e.1, e.2] at this
    constructor
    · have := at_ 0 le_rfl
      rwa [sub_zero, sub_zero, max_eq_left hD, max_eq_left hh] at this
    · intro hK0
      by_contra hlt
      have hlt := not_le.1 hlt
      have := at_ h hh
      rw [sub_self, max_self, mul_zero, max_eq_left (sub_nonneg.2 hlt.le)] at this
      exact absurd this (not_le.2 (mul_pos hK0 (sub_pos.2 hlt)))
  · rintro ⟨h1, h2⟩ k
    obtain ⟨t, ht⟩ := level_cases z k
    have e := lost_victims (G := G) hh hD hv hs ho ht
    rw [e.1, e.2]
    have ht0 : 0 ≤ t := ht.elim And.right fun x => x.2.symm.le
    rcases hK.eq_or_lt with h0 | h0
    · rw [← h0, zero_mul]; exact mul_nonneg hV (le_max_right _ _)
    · have hDh := h2 h0
      rcases le_total D t with h3 | h3
      · rw [max_eq_right (sub_nonpos.2 h3), mul_zero]; exact mul_nonneg hV (le_max_right _ _)
      · rw [max_eq_left (sub_nonneg.2 h3), max_eq_left (by linarith)]
        rcases hD.eq_or_lt with h4 | h4
        · have : t = 0 := le_antisymm (h4 ▸ h3) ht0
          rw [this, sub_zero, sub_zero]; exact h1
        · have h5 : massOf C G spared * D * (D - t) ≤ massOf C G victim * h * (D - t) :=
            mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 h3)
          have h6 : h * (D - t) ≤ D * (h - t) := by nlinarith
          have h7 := mul_le_mul_of_nonneg_left h6 hV
          refine le_of_mul_le_mul_right (a := D) ?_ h4
          nlinarith

theorem ban_superior_iff (hh : 0 ≤ h) (hD : 0 ≤ D) (hG : ∀ s b, victim s b ∨ spared s b → b ∈ G)
    (hv : ∀ s b, victim s b → C.welfare lB s b = z ∧ C.welfare lP s b = z - h)
    (hs : ∀ s b, spared s b → C.welfare lB s b = z - D ∧ C.welfare lP s b = z)
    (ho : ∀ s b, ¬ victim s b → ¬ spared s b → C.welfare lB s b = C.welfare lP s b) :
    C.Superior lB lP ↔ (massOf C G spared * D ≤ massOf C G victim * h ∧ (0 < massOf C G spared → D ≤ h)) ∧
      (massOf C G spared * D < massOf C G victim * h ∨ 0 < massOf C G victim ∧ D < h) := by
  have hout : ∀ s b, b ∉ G → C.welfare lB s b = C.welfare lP s b := fun s b hb =>
    ho s b (fun h1 => hb (hG s b (Or.inl h1))) fun h1 => hb (hG s b (Or.inr h1))
  have hV := massOf_nonneg (C := C) G victim
  have hK := massOf_nonneg (C := C) G spared
  rw [superior_iff_losses hout, ← prefers_iff_lossesG hout, ban_iff hh hD hG hv hs ho]
  refine and_congr_right fun hw => ?_
  constructor
  · rintro ⟨k, hlt⟩
    by_contra hn
    push Not at hn
    obtain ⟨t, ht⟩ := level_cases z k
    have e := lost_victims (G := G) hh hD hv hs ho ht
    rw [e.1, e.2] at hlt
    have hVh := hn.1
    have ht0 : 0 ≤ t := ht.elim And.right fun x => x.2.symm.le
    rcases hV.eq_or_lt with h0 | h0
    · rw [← h0, zero_mul] at hlt
      exact absurd hlt (not_lt.2 (mul_nonneg hK (le_max_right _ _)))
    · have hhD := hn.2 h0

      have hle : massOf C G victim * max (h - t) 0 ≤ massOf C G spared * max (D - t) 0 := by
        rcases le_total h t with h3 | h3
        · rw [max_eq_right (sub_nonpos.2 h3), mul_zero]; exact mul_nonneg hK (le_max_right _ _)
        · rw [max_eq_left (sub_nonneg.2 h3), max_eq_left (by linarith)]
          rcases hh.eq_or_lt with h4 | h4
          · have h5 : t = 0 := le_antisymm (h4 ▸ h3) ht0
            rw [h5, sub_zero, sub_zero]; exact hVh
          · have h5 : D * (h - t) ≤ h * (D - t) := by nlinarith
            have h6 := mul_le_mul_of_nonneg_left h5 hK
            have h7 := mul_le_mul_of_nonneg_right hVh (sub_nonneg.2 h3)
            refine le_of_mul_le_mul_right (a := h) ?_ h4
            nlinarith
      linarith
  · rintro (hlt | ⟨h0, hlt⟩)
    · have e := lost_victims (G := G) hh hD hv hs ho (k := z - 0) (t := 0) (Or.inl ⟨rfl, le_rfl⟩)
      exact ⟨z - 0, by rw [e.1, e.2, sub_zero, sub_zero, max_eq_left hD, max_eq_left hh]; exact hlt⟩
    · have e := lost_victims (G := G) hh hD hv hs ho (k := z - D) (t := D) (Or.inl ⟨rfl, hD⟩)
      exact ⟨z - D, by
        rw [e.1, e.2, sub_self, max_self, mul_zero, max_eq_left (sub_nonneg.2 hlt.le)]
        exact mul_pos h0 (sub_pos.2 hlt)⟩

theorem ban_of_low_stakes (hD : 0 ≤ D) (hG : ∀ s b, victim s b ∨ spared s b → b ∈ G)
    (hv : ∀ s b, victim s b → C.welfare lB s b = z ∧ C.welfare lP s b = z - h)
    (hs : ∀ s b, spared s b → C.welfare lB s b = z - D ∧ C.welfare lP s b = z)
    (ho : ∀ s b, ¬ victim s b → ¬ spared s b → C.welfare lB s b = C.welfare lP s b)
    (some : ∃ s b, victim s b) {k b : ℝ} (hb : 0 ≤ b)
    (hk : (1 + b) * massOf C G spared ≤ k * massOf C G victim) (hstake : k * D ≤ (1 + b) * h) (hdeep : D < h) :
    Verdict C lB lP := by
  classical
  have hh : 0 ≤ h := hD.trans hdeep.le
  refine verdict_of_superior ((ban_superior_iff hh hD hG hv hs ho).2 ⟨⟨?_, fun _ => hdeep.le⟩, Or.inr ⟨?_, hdeep⟩⟩)
  · have h1 := mul_le_mul_of_nonneg_right hk hD
    have h2 := mul_le_mul_of_nonneg_right hstake (massOf_nonneg (C := C) G victim)
    refine le_of_mul_le_mul_left (a := 1 + b) ?_ (by linarith)
    nlinarith
  · obtain ⟨s, c, hc⟩ := some
    have hn : ∀ s b, 0 ≤ C.prob s * C.chance b * (if victim s b then (1 : ℝ) else 0) := fun s b =>
      mul_nonneg (C.weight_pos s b).le (by split_ifs <;> norm_num)
    unfold massOf
    exact Finset.sum_pos' (fun s _ => Finset.sum_nonneg fun b _ => hn s b) ⟨s, C.mem_states s,
      Finset.sum_pos' (fun b _ => hn s b) ⟨c, hG s c (Or.inl hc), by rw [ite_eq_left hc, mul_one]; exact C.weight_pos s c⟩⟩

end Life

theorem threshold_exact {K b mT mA B : ℝ} (hK : 0 ≤ K) (hA : 0 ≤ mA) :
    (∀ v, 0 ≤ v → v ≤ 1 → DreadSym.net v K b mT mA B ≤ 0) ↔ K ≤ ((1 + mT) * (1 + b) - B) / (1 + mA) := by
  have hA' : 0 < 1 + mA := by linarith
  rw [le_div_iff₀ hA']
  unfold DreadSym.net
  constructor
  · intro H
    have := H 1 zero_le_one le_rfl
    linarith
  · intro H v _ h1
    have : v * K ≤ K := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this hA'.le]

theorem ban_below_threshold {cap : W.Being → Prop} (hcap : ∀ b, cap b) (b₀ : W.Being)
    {wB wP : C.State → W.Being → ℝ} {m u v K b mT mA B : ℝ} (hu : 0 ≤ u) (h0 : 0 ≤ v) (h1 : v ≤ 1) (hK : 0 ≤ K)
    (hA : 0 ≤ mA) (hB : ∀ c, HybridRisk.ex C wB c = m)
    (hP : ∀ c, HybridRisk.ex C wP c = m + u * DreadSym.net v K b mT mA B)
    (hstake : K ≤ ((1 + mT) * (1 + b) - B) / (1 + mA)) : HybridRisk.PrefersH C cap wB wP := by
  refine (CompelledDonation.alike_iff hcap b₀ hB hP).2 ?_
  have := (threshold_exact hK hA).2 hstake v h0 h1
  nlinarith [mul_nonneg hu (neg_nonneg.2 this)]

theorem condition_of_unreliable {M : RulesAbove.PairModel} (h : PremiseUT.Unreliable M) :
    ∀ᶠ T in atTop, ∀ k, lost M.C M.lP M.lB T k ≤ lost M.C M.lB M.lP T k :=
  prefers_iff_losses.1 h.superior.1

theorem condition_of_deathToll {lB lP : C.Law} (M : DeathToll C lB lP) :
    ∀ᶠ T in atTop, ∀ k, lost C lP lB T k ≤ lost C lB lP T k :=
  prefers_iff_losses.1 M.ban_verdict.superior.1

theorem rejected_of_condition {S : Set RulesAbove.PairModel}
    (h : ∀ M ∈ S, ∀ᶠ T in atTop, ∀ k, lost M.C M.lP M.lB T k ≤ lost M.C M.lB M.lP T k)
    (hs : ∃ M ∈ S, ∃ k, ∀ᶠ T in atTop, lost M.C M.lP M.lB T k < lost M.C M.lB M.lP T k) :
    RulesAbove.PairModel.PermRejected S := by
  refine ⟨fun M hM => prefers_iff_losses.2 (h M hM), ?_⟩
  obtain ⟨M, hM, k, hk⟩ := hs
  exact ⟨M, hM, (BareLosses.superior_of_losses (h M hM) hk).2⟩

section Models

open SmallTable
open BareLosses (shallow shallow_but_banned)

theorem condition_without_UT : (mk shallow).Superior true false ∧
    ¬ PremiseUT.Unreliable ⟨_, mk shallow, false, true⟩ := by
  refine ⟨shallow_but_banned.1, ?_⟩
  rintro (hU | ⟨-, -, -, -, lo, hi, -, -, hB, -⟩ | ⟨lo, hi, hB, -⟩)
  · have h1 := (BareLifeCases.unreliable_iff.1 hU).1 (0 : Fin 3) (3 : Fin 5)
    have h2 : shallow false 0 3 ≤ shallow true 0 3 := h1
    norm_num [shallow] at h2
  · exact shallow_but_banned.2 ⟨lo, hi, hB⟩
  · exact shallow_but_banned.2 ⟨lo, hi, hB⟩

def reliable (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ :=
  if s = 0 ∧ b = 2 then (if l then 5 else 0) else if s = 0 ∧ (b = 3 ∨ b = 4) then (if l then 1 else 5) else 5

theorem condition_needed : ¬ (mk reliable).Prefers true false := by
  intro h
  obtain ⟨T, hT⟩ := h.exists
  have := hT id chooser_id
  rw [SmallTable.value_eq, SmallTable.value_eq] at this
  simp only [id, Fin.sum_univ_three, Fin.sum_univ_five, reliable] at this
  norm_num at this

def threeLaws (l : Fin 3) (s : Fin 3) (b : Fin 5) : ℝ :=
  if s = 0 ∧ b = 2 then (if l = 0 then 5 else 4) else if s = 0 ∧ b = 3 then (if l = 2 then 5 else 2) else 5

theorem dt_independent : (mk threeLaws).Superior 0 1 ∧ ¬ (mk threeLaws).Prefers 0 2 ∧
    ¬ SanctionCost.Premise (mk threeLaws) id (fun l => l ≠ 0) := by
  have h02 : ¬ (mk threeLaws).Prefers 0 2 := by
    intro h
    obtain ⟨T, hT⟩ := h.exists
    have := hT id chooser_id
    rw [SmallTable.value_eq, SmallTable.value_eq] at this
    simp only [id, Fin.sum_univ_three, Fin.sum_univ_five, threeLaws] at this
    norm_num at this
  refine ⟨superior_of_paretoBetter ⟨fun s b => ?_, (0 : Fin 3), (2 : Fin 5), ?_⟩, h02, fun h => ?_⟩
  · show threeLaws 1 s b ≤ threeLaws 0 s b
    unfold threeLaws
    split_ifs <;> norm_num at *
  · show threeLaws 1 0 2 < threeLaws 0 0 2
    norm_num [threeLaws]
  · obtain ⟨lR, -, hn, off, m, R⟩ := h (2 : Fin 3) trivial (by decide)
    have h0 : lR = (0 : Fin 3) := not_not.1 hn
    subst h0
    exact h02 R.superior_expost.1

def low (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ :=
  if s = 0 ∧ b = 2 then (if l then 5 else 0) else if s = 0 ∧ (b = 3 ∨ b = 4) then (if l then 3 else 5) else 5

example : Verdict (mk low) true false := by
  have hm : ∀ P : Fin 3 → Fin 5 → Prop, [∀ s b, Decidable (P s b)] →
      massOf (mk low) Finset.univ P = ∑ s : Fin 3, ∑ b : Fin 5, if P s b then (1 : ℝ) else 0 := fun P _ => by
    unfold massOf
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ => ?_
    show (1 : ℝ) * 1 * _ = _
    rw [one_mul, one_mul]
    congr
  refine ban_of_low_stakes (G := Finset.univ) (victim := fun (s : Fin 3) (b : Fin 5) => s = 0 ∧ b = 2)
    (spared := fun (s : Fin 3) (b : Fin 5) => s = 0 ∧ (b = 3 ∨ b = 4)) (z := 5) (h := 5) (D := 2) (k := 2) (b := 0)
    (by norm_num) (fun _ _ _ => Finset.mem_univ _) (fun s b h => ?_) (fun s b h => ?_) (fun s b h1 h2 => ?_)
    ⟨(0 : Fin 3), (2 : Fin 5), rfl, rfl⟩ le_rfl ?_ (by norm_num) (by norm_num)
  · exact ⟨show low true s b = 5 by simp [low, h], show low false s b = 5 - 5 by simp [low, h]⟩
  · rcases h with ⟨rfl, rfl | rfl⟩
    · exact ⟨show low true 0 3 = 5 - 2 by norm_num [low], show low false 0 3 = 5 by norm_num [low]⟩
    · exact ⟨show low true 0 4 = 5 - 2 by norm_num [low], show low false 0 4 = 5 by norm_num [low]⟩
  · show low true s b = low false s b
    simp only [low, h1, h2, ite_false]
  · rw [hm, hm]
    simp only [Fin.sum_univ_three, Fin.sum_univ_five]
    norm_num

end Models

end Lex.BareLifeBans
