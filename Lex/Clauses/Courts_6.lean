import Lex.Clauses.Courts_1
import Lex.Litigation
import Lex.Policing

open Finset

namespace Lex
namespace Clauses
namespace Courts

section K1

variable {W : World} {C : Contract W} {l l' : C.Law}

open Classical in

theorem expect_phi_ite (φ : ℝ → ℝ) {b : W.Being} {w L : ℝ} {E : C.State → W.Being → Prop}
    (h : ∀ s, C.welfare l s b = w - if E s b then L else 0) :
    C.expect φ l b = (∑ s ∈ C.states, C.prob s) * φ w - (φ w - φ (w - L)) * Lex.Courts.mass C E b := by
  classical
  unfold Contract.expect Lex.Courts.mass
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [h s]
  split_ifs
  · ring
  · rw [sub_zero]; ring

theorem reform_gain_nonneg (R : Lex.Courts.Reform C l l') (hl : R.Lowers) : 0 ≤ R.gain :=
  Finset.sum_nonneg fun b hb =>
    mul_nonneg (mul_nonneg (C.chance_pos b).le (R.L_nonneg b hb)) (sub_nonneg.2 (hl b hb))

theorem abolish_superior (R : Lex.Courts.Reform C l l') (hl : R.Lowers) (hg : R.gain = 0) (hb : 0 < R.burden) :
    C.Superior l l' := by
  have hz : ∀ b ∈ R.parties, C.chance b * R.L b * (Lex.Courts.mass C R.wrong b - Lex.Courts.mass C R.wrong' b) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun b hb' =>
      mul_nonneg (mul_nonneg (C.chance_pos b).le (R.L_nonneg b hb')) (sub_nonneg.2 (hl b hb'))).1 hg
  have hparty : ∀ φ : ℝ → ℝ, ∀ b ∈ R.parties, C.expect φ l' b = C.expect φ l b := by
    intro φ b hb'
    rw [expect_phi_ite φ (R.party_l' · b hb'), expect_phi_ite φ (R.party_l · b hb')]
    rcases mul_eq_zero.1 (hz b hb') with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact absurd h (C.chance_pos b).ne'
      · rw [h, sub_zero, sub_self, zero_mul, zero_mul]
    · rw [sub_eq_zero.1 h]
  refine ⟨Filter.Eventually.of_forall fun T φ hφ => ?_, id, chooser_id, ?_⟩
  · rw [Contract.value_eq, Contract.value_eq]
    refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (C.chance_pos b).le
    by_cases hp : b ∈ R.parties
    · exact (hparty φ b hp).le
    · by_cases hj : b ∈ R.payers
      · unfold Contract.expect
        exact Finset.sum_le_sum fun s _ =>
          mul_le_mul_of_nonneg_left (hφ.1 (R.payer_le hj)) (C.prob_pos s).le
      · exact (R.diff_other φ hp hj).le
  · exact R.eventually_value_id_sub.mono fun T hT => by linarith

def K1_3 (gain : ℝ) : Prop := 0 < gain

theorem K1_3_iff (R : Lex.Courts.Reform C l l') (hp : R.Progressive) (hl : R.Lowers) (hb : 0 < R.burden) :
    K1_3 R.gain ↔ ¬ C.Superior l l' := by
  refine ⟨fun h => R.not_superior_back hp h, fun hs => ?_⟩
  rcases (reform_gain_nonneg R hl).lt_or_eq with h | h
  · exact h
  · exact absurd (abolish_superior R hl h.symm hb) hs

end K1

section K60

variable {W : World} {C : Contract W}

theorem concealment_prefers {x y : W.Being} {k L : ℝ} {hide : C.State → Prop} {lN lD : C.Law}
    (h : Litigation.Concealment C x y k L hide lN lD) (hxy : x ≠ y) (hch : C.chance x = C.chance y)
    (hk : 0 ≤ k) (hkL : k ≤ L) : C.Prefers lD lN := by
  refine Contract.prefers_of_pair hxy hch (fun s => ?_) h.rest
  have hx := h.holder s
  have hy := h.opponent s
  by_cases hs : hide s
  · simp only [hs, ↓reduceIte] at hx hy
    have hw := h.weaker s hs
    exact Or.inr ⟨Or.inl ⟨by linarith, by linarith⟩, by linarith⟩
  · simp only [hs, ↓reduceIte, sub_zero] at hx hy
    exact Or.inl ⟨by linarith, by linarith⟩

open Litigation.Models (coW coM)
open Worlds.Small (V)

theorem K60_1_tie : Litigation.Concealment (coM 3) 0 1 3 3 (fun s => s.2 = 0) false true ∧
    ¬ (coM 3).Superior true false := by
  refine ⟨⟨fun s => ?_, fun s => ?_, fun s hs => ?_, fun s b h0 h1 => ?_⟩, ?_⟩
  · show coW 3 true s 0 = coW 3 false s 0 - _
    by_cases h : s.2 = 0 <;> simp [coW, h]
  · show coW 3 false s 1 = coW 3 true s 1 - _
    by_cases h : s.2 = 0 <;> simp [coW, h]
  · show coW 3 true s 1 - 3 ≤ coW 3 true s 0
    have hs' : s.2 = 0 := hs
    simp [coW, hs']
  · show coW 3 false s b ≤ coW 3 true s b
    by_cases h : s.2 = 0 <;> simp [coW, h, h0, h1]
  · rintro ⟨-, φ, -, hlt⟩
    obtain ⟨T, hT⟩ := hlt.exists
    rw [Worlds.Small.value_mk, Worlds.Small.value_mk] at hT
    have e : V φ (coW 3 false) = V φ (coW 3 true) := by
      simp only [V, coW, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two]
      norm_num
      ring
    linarith

noncomputable def cwS (l : Bool) (s : Worlds.Small.S) (b : Worlds.Small.B) : ℝ :=
  if s.2 = 0 then (if l = false then (if b = 0 then 3 else if b = 1 then -3 else 0) else 0) else 0

theorem K60_1_strict : Litigation.Concealment (Litigation.Models.mk Bool Set.univ cwS) 0 1 3 3 (fun s => s.2 = 0)
    false true ∧ (Litigation.Models.mk Bool Set.univ cwS).Superior true false := by
  have hC : Litigation.Concealment (Litigation.Models.mk Bool Set.univ cwS) 0 1 3 3 (fun s => s.2 = 0) false true := by
    refine ⟨fun s => ?_, fun s => ?_, fun s hs => ?_, fun s b h0 h1 => ?_⟩
    · show cwS true s 0 = cwS false s 0 - _
      by_cases h : s.2 = 0 <;> simp [cwS, h]
    · show cwS false s 1 = cwS true s 1 - _
      by_cases h : s.2 = 0 <;> simp [cwS, h]
    · show cwS true s 1 - 3 ≤ cwS true s 0
      have hs' : s.2 = 0 := hs
      simp [cwS, hs']
    · show cwS false s b ≤ cwS true s b
      by_cases h : s.2 = 0 <;> simp [cwS, h, h0, h1]
  refine ⟨hC, concealment_prefers hC (by decide) (by simp [Worlds.Small.ch]) (by norm_num) le_rfl,
    fun x => min x 0, chooser_min 0, Filter.Eventually.of_forall fun T => ?_⟩
  rw [Worlds.Small.value_mk, Worlds.Small.value_mk]
  simp only [V, cwS, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two]
  norm_num

end K60

section K26

open Worlds.Free (mk2 value_mk2)

def hold (o : Bool) : Fin 2 := if o then 1 else 0

noncomputable def σT (l : Bool) (s b : Fin 2) : ℝ :=
  if s = 0 then (if l then (if b = 0 then 1 else 0) else (if b = 1 then 1 else 0)) else 0

noncomputable def σS (l : Bool) (s b : Fin 2) : ℝ :=
  if s = 0 then (if l then 1 else (if b = 1 then 2 else 0)) else 0

theorem σT_nonneg (l : Bool) (s b : Fin 2) : 0 ≤ σT l s b := by unfold σT; split_ifs <;> norm_num

theorem σS_nonneg (l : Bool) (s b : Fin 2) : 0 ≤ σS l s b := by unfold σS; split_ifs <;> norm_num

noncomputable abbrev CT : Contract (Worlds.humans 2) :=
  mk2 (n := 2) le_rfl Bool Unit σT σT_nonneg fun _ _ _ => ()

noncomputable abbrev CS : Contract (Worlds.humans 2) :=
  mk2 (n := 2) le_rfl Bool Unit σS σS_nonneg fun _ _ _ => ()

noncomputable def RT : Checks.Remedy CT hold false true where
  acting := false
  checking := true
  distinct := by decide
  affected := Finset.univ
  harm b := if b = 1 then 1 else 0
  cost s b := if s = 0 ∧ b = 0 then 1 else 0
  harm_nonneg b := by split_ifs <;> norm_num
  cost_nonneg s b := by split_ifs <;> norm_num
  harm_out b hb := absurd (Finset.mem_univ b) hb
  cost_out s b hb := absurd (Finset.mem_univ b) hb
  welfare_eq s b := by
    show -σT true s b = -σT false s b + _ - _
    fin_cases s <;> fin_cases b <;> simp [σT, hold, Worlds.oneBad]

noncomputable def RS : Checks.Remedy CS hold false true where
  acting := false
  checking := true
  distinct := by decide
  affected := Finset.univ
  harm b := if b = 1 then 1 else 0
  cost s b := if s = 0 ∧ b = 0 then 1 else 0
  harm_nonneg b := by split_ifs <;> norm_num
  cost_nonneg s b := by split_ifs <;> norm_num
  harm_out b hb := absurd (Finset.mem_univ b) hb
  cost_out s b hb := absurd (Finset.mem_univ b) hb
  welfare_eq s b := by
    show -σS true s b = -σS false s b + _ - _
    fin_cases s <;> fin_cases b <;> norm_num [σS, hold, Worlds.oneBad]

theorem K26_3_tie : RT.Progressive ∧ RT.gain = RT.burden ∧ ¬ CT.Superior true false := by
  refine ⟨?_, ?_, ?_⟩
  · intro s b s' b' h1 h2
    unfold Checks.Remedy.prevented at h1 ⊢
    fin_cases s <;> fin_cases b <;> fin_cases s' <;> fin_cases b' <;>
      simp_all [RT, σT, hold, Worlds.oneBad]
  · unfold Checks.Remedy.gain Checks.Remedy.burden Checks.Remedy.prevented
    simp only [Fin.sum_univ_two, Fin.isValue]
    norm_num [RT, σT, hold, Worlds.oneBad, Fin.sum_univ_two]
  · rintro ⟨-, φ, -, hlt⟩
    obtain ⟨T, hT⟩ := hlt.exists
    rw [value_mk2, value_mk2] at hT
    have e : ∑ s : Fin 2, ∑ b : Fin 2, φ (-σT false s b) = ∑ s : Fin 2, ∑ b : Fin 2, φ (-σT true s b) := by
      simp only [σT, Fin.sum_univ_two]
      norm_num
      ring
    linarith

theorem K26_3_strict : RS.Progressive ∧ RS.gain = RS.burden ∧ CS.Superior true false := by
  have hp : RS.Progressive := by
    intro s b s' b' h1 h2
    unfold Checks.Remedy.prevented at h1 ⊢
    fin_cases s <;> fin_cases b <;> fin_cases s' <;> fin_cases b' <;>
      simp_all [RS, σS, hold, Worlds.oneBad]
  have hg : RS.gain = RS.burden := by
    unfold Checks.Remedy.gain Checks.Remedy.burden Checks.Remedy.prevented
    simp only [Fin.sum_univ_two, Fin.isValue]
    norm_num [RS, σS, hold, Worlds.oneBad, Fin.sum_univ_two]
  refine ⟨hp, hg, (RS.prefers_iff hp).2 hg.ge, fun x => min x (-1), chooser_min (-1),
    Filter.Eventually.of_forall fun T => ?_⟩
  rw [value_mk2, value_mk2]
  simp only [σS, Fin.sum_univ_two]
  norm_num

end K26

end Courts
end Clauses
end Lex
