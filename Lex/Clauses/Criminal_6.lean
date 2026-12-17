import Lex.Clauses.Criminal_5
import Lex.Lineages
import Lex.Rectification

open Finset Filter

namespace Lex
namespace Clauses
namespace Criminal

section R5

variable {W : World} {C : Contract W}

def R5_2 (χ : ℝ) (k : ℕ) (Δ x : ℝ) : Prop := x = 1 / (k : ℝ) * (χ * Δ)

theorem R5_2_iff {b h : W.Being} (hb : W.kind b ≠ .animal) (hh : W.kind h = .human) (hs : W.Single h) {lK lD : C.Law}
    (hout : ∀ s c, c ≠ b → C.welfare lK s c = C.welfare lD s c) (φ : ℝ → ℝ) (x : ℝ) :
    R5_2 (C.chance h) (copies b) (∑ s ∈ C.states, C.prob s * (φ (C.welfare lK s b) - φ (C.welfare lD s b))) x ↔
      ∀ᶠ T in atTop, C.value T φ lK - C.value T φ lD = x := by
  have hc := Lineages.deletion_cost (C := C) hb hh hs hout φ
  have e : 1 / (copies b : ℝ) * (C.chance h *
      ∑ s ∈ C.states, C.prob s * (φ (C.welfare lK s b) - φ (C.welfare lD s b))) =
      C.chance h / copies b * ∑ s ∈ C.states, C.prob s * (φ (C.welfare lK s b) - φ (C.welfare lD s b)) := by
    ring
  rw [R5_2, e]
  constructor
  · rintro rfl; exact hc
  · intro h'
    obtain ⟨T, h1, h2⟩ := (hc.and h').exists
    rw [← h2, h1]

def R5_3 (g s : ℝ) : Prop := g ≤ s

theorem R5_3_iff (g F s : ℝ) : R5_3 g s ↔ Lex.Criminal.Deterred g 0 F s :=
  (Lex.Criminal.deterred_ai_alone_iff g F s).symm

end R5

section R6

open JointCrimeCourts

def R6_2_before (G K π c F : ℝ) : Prop := F = (G / π - K) / c

def R6_2 (G K π π₀ c F : ℝ) : Prop := F = (G - π * K) / (c * (π - π₀))

theorem R6_2_iff_of_no_wrongful {G π : ℝ} (hp : 0 < π) (F : ℝ) :
    R6_2_before G G π 1 F ↔ IsLeast {F' | DeterredConf G π 0 F'} F := by
  have e : {F' | DeterredConf G π 0 F'} = Set.Ici ((1 - π) * G / (π - 0)) := by
    ext F'; simp [least_conf_iff (show (0 : ℝ) < π from hp)]
  rw [e, R6_2_before, div_one, sub_zero, show G / π - G = (1 - π) * G / π by rw [eq_div_iff hp.ne', sub_mul, div_mul_cancel₀ _ hp.ne']; ring]
  exact ⟨fun h => h ▸ isLeast_Ici, fun h => (isLeast_Ici.unique h).symm⟩

theorem R6_2_iff {G π π₀ : ℝ} (hp : π₀ < π) (F : ℝ) :
    R6_2 G G π π₀ 1 F ↔ IsLeast {F' | DeterredConf G π π₀ F'} F := by
  have e : {F' | DeterredConf G π π₀ F'} = Set.Ici ((1 - π) * G / (π - π₀)) := by
    ext F'; simp [least_conf_iff hp]
  rw [e, R6_2, one_mul, show G - π * G = (1 - π) * G by ring]
  exact ⟨fun h => h ▸ isLeast_Ici, fun h => (isLeast_Ici.unique h).symm⟩

def R6_2_fix (G K π π₀ c F : ℝ) : Prop := F = (G - π * K) / (c * (π - π₀))

theorem R6_2_fix_iff {G π π₀ : ℝ} (hp : π₀ < π) (F : ℝ) :
    R6_2_fix G G π π₀ 1 F ↔ IsLeast {F' | DeterredConf G π π₀ F'} F := by
  have e : {F' | DeterredConf G π π₀ F'} = Set.Ici ((1 - π) * G / (π - π₀)) := by
    ext F'; simp [least_conf_iff hp]
  rw [e, R6_2_fix, one_mul, show G - π * G = (1 - π) * G by ring]
  exact ⟨fun h => h ▸ isLeast_Ici, fun h => (isLeast_Ici.unique h).symm⟩

theorem R6_2_gap {G π π₀ : ℝ} (hG : 0 < G) (hε : 0 < π₀) (hp : π₀ < π) (hp1 : π < 1) {F : ℝ}
    (h : R6_2_before G G π 1 F) : ¬ DeterredConf G π π₀ F := by
  have hπ : 0 < π := hε.trans hp
  rw [R6_2_before, div_one, show G / π - G = (1 - π) * G / π by rw [eq_div_iff hπ.ne', sub_mul, div_mul_cancel₀ _ hπ.ne']; ring] at h
  rw [h]; exact separate_conf_underdeters hG hε hp hp1

def R6_3c (g α A : ℝ) : Prop := α * A < g

theorem R6_3c_iff {g α A : ℝ} (hα : 0 ≤ α) :
    R6_3c g α A ↔ ∀ F, F ≤ A → ¬ Lex.Criminal.Deterred g α F 0 := by
  constructor
  · intro h F hF; exact Lex.Criminal.entity_fine_cannot_deter hα h hF
  · intro h
    by_contra hn
    simp only [R6_3c, not_lt] at hn
    exact h A le_rfl (by unfold Lex.Criminal.Deterred; linarith)

variable {W : World} {C : Contract W}

def R6_4 (E : CriminalGaps.EntityCase C) : Prop := E.y = E.x ∧ E.wr ≤ E.wm - E.x

theorem R6_4_iff (E : CriminalGaps.EntityCase C) (hm : 0 < E.mass) (hyx : E.y ≤ E.x) (hx : 0 < E.x) :
    R6_4 E ↔ C.Prefers E.lE E.lP := by
  rw [E.entity_prefers_iff hm, R6_4]
  constructor
  · rintro ⟨hxy, hw⟩
    refine ⟨hxy.ge, ?_⟩
    rw [hxy]
    have h1 : min E.wm E.wr ≤ E.wr := min_le_right _ _
    exact le_min (h1.trans hw) (h1.trans (by linarith))
  · rintro ⟨hxy, hw⟩
    have hxy' : E.y = E.x := le_antisymm hyx hxy
    refine ⟨hxy', ?_⟩
    rw [hxy'] at hw
    by_contra hn
    push Not at hn
    have := le_min_iff.1 hw
    rcases le_total E.wm E.wr with h | h
    · rw [min_eq_left h] at this; linarith [this.1]
    · rw [min_eq_right h] at this; linarith [this.1]

end R6

section R55

open Rectification

def R55_2 (S uH uC e : ℝ) : Prop := e = min S (uH - uC)

theorem R55_2_iff (S uH uC e : ℝ) : R55_2 S uH uC e ↔ IsGreatest {x | x ≤ S ∧ HandsOver uH uC x} e := by
  have hmem : min S (uH - uC) ∈ {x | x ≤ S ∧ HandsOver uH uC x} :=
    ⟨min_le_left _ _, by unfold HandsOver; linarith [min_le_right S (uH - uC)]⟩
  have hg : IsGreatest {x | x ≤ S ∧ HandsOver uH uC x} (min S (uH - uC)) := by
    refine ⟨hmem, fun x hx => ?_⟩
    have := (best_sanction (D := id) monotone_id hx.1 hx.2).2
    simpa using this
  rw [R55_2]
  exact ⟨fun h => h ▸ hg, fun h => (h.unique hg)⟩

end R55

end Criminal
end Clauses
end Lex
