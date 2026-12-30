import Lex.BareRemedy
import Lex.ReadingsDerived

namespace Lex.BareBailout

open Finset Contract Filter

variable {W : World} {C : Contract W} {G : Finset W.Being}

theorem hard_budget_iff [hne : Nonempty C.State] (cap : W.Being → Prop) {lS lH : C.Law} {base : C.State → W.Being → ℝ} {α : W.Being → ℝ} {f : ℝ → ℝ} {R dR dρ : ℝ}
    (hR : ∀ d, f d - R * d ≤ f dR - R * dR) (hα : ∀ b ∈ G, 0 < α b) (hG : G.Nonempty)
    (soft : ∀ s, ∀ b ∈ G, C.welfare lS s b = base s b + α b * (f dρ - R * dρ)) (hard : ∀ s, ∀ b ∈ G, C.welfare lH s b = base s b + α b * (f dR - R * dR))
    (out : ∀ s b, b ∉ G → C.welfare lH s b = C.welfare lS s b) :
    (C.SuperiorAPG cap lH lS ↔ f dρ - R * dρ < f dR - R * dR) ∧ (f dρ - R * dρ < f dR - R * dR → lH ∈ C.feasible → ¬ C.JustifiedAPG cap lS) := by
  have h1 : f dρ - R * dρ < f dR - R * dR → C.SuperiorAPG cap lH lS := fun h => by
    obtain ⟨b, hb⟩ := hG
    refine ReadingsDerived.superiorAPG_of_paretoBetter cap ⟨fun s x => ?_, hne.some, b, ?_⟩
    · by_cases hx : x ∈ G
      · rw [soft s x hx, hard s x hx]; linarith [mul_le_mul_of_nonneg_left h.le (hα x hx).le]
      · exact (out s x hx).ge
    · rw [soft _ b hb, hard _ b hb]; linarith [mul_lt_mul_of_pos_left h (hα b hb)]
  refine ⟨⟨fun hs => lt_of_le_of_ne (hR dρ) fun he => ?_, h1⟩, fun h hf hj => hj.2 lH hf (h1 h)⟩
  have hw : C.welfare lH = C.welfare lS := by
    funext s x
    by_cases hx : x ∈ G
    · rw [soft s x hx, hard s x hx, he]
    · exact out s x hx
  obtain ⟨-, φ, -, hev⟩ := hs
  obtain ⟨T, hT⟩ := hev.exists
  unfold Contract.valueAPG at hT
  rw [hw] at hT
  exact lt_irrefl _ hT

section Numbers

open SmallTable

noncomputable def other (s : Fin 3) (b : Fin 5) : ℝ := if b = 0 then (if s = 0 then 30 else 60) else 20

noncomputable def tab (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ := if b = 0 ∨ b = 1 then other s b + 1 / 2 * (if l then 9 else 5) else 7

example (cap : Fin 5 → Prop) : ¬ (mk tab).JustifiedAPG cap false := by
  have hne : Nonempty (mk tab).State := ⟨(0 : Fin 3)⟩
  refine (hard_budget_iff (C := mk tab) (G := ({0, 1} : Finset (Fin 5))) cap (lS := false) (lH := true) (base := other) (α := fun _ => 1 / 2) (f := fun d => 10 * d - d * d) (R := 4) (dR := 3) (dρ := 5)
    (fun d => by nlinarith [sq_nonneg (d - 3)]) (fun _ _ => by norm_num) ⟨(0 : Fin 5), by decide⟩ (fun s b hb => ?_) (fun s b hb => ?_) fun s b hb => ?_).2 (by norm_num) trivial
  · rw [Finset.mem_insert, Finset.mem_singleton] at hb
    show tab false s b = _
    simp only [tab, hb, ite_true]; norm_num
  · rw [Finset.mem_insert, Finset.mem_singleton] at hb
    show tab true s b = _
    simp only [tab, hb, ite_true]; norm_num
  · rw [Finset.mem_insert, Finset.mem_singleton] at hb
    show tab true s b = tab false s b
    simp only [tab, hb, ite_false]

end Numbers

end Lex.BareBailout

#print axioms Lex.BareBailout.hard_budget_iff
