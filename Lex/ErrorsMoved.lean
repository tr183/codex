import Lex.Courts
import Lex.FiniteLots

namespace Lex.ErrorsMoved

open Contract Courts Finset Classical

variable {W : World} {C : Contract W} {l l' : C.Law} (R : Reform C l l')

noncomputable def fall (b : W.Being) : ℝ := Courts.mass C R.wrong b - Courts.mass C R.wrong' b

theorem out (hc : R.payers = ∅) (s : C.State) (b : W.Being) (hb : b ∉ R.parties) : C.welfare l' s b = C.welfare l s b :=
  R.other s b hb (by rw [hc]; exact notMem_empty b)

theorem delta_eq (φ : ℝ → ℝ) : C.delta R.parties φ l' l = ∑ b ∈ R.parties, C.chance b * fall R b * (φ (R.w b) - φ (R.w b - R.L b)) := by
  unfold Contract.delta
  rw [sum_comm]
  refine sum_congr rfl fun b hb => ?_
  unfold fall Courts.mass
  rw [← sum_sub_distrib, mul_sum, sum_mul]
  refine sum_congr rfl fun s _ => ?_
  rw [R.party_l s b hb, R.party_l' s b hb]
  by_cases h1 : R.wrong s b <;> by_cases h2 : R.wrong' s b <;> simp only [h1, h2, ↓reduceIte, sub_zero, sub_self, mul_zero, zero_mul] <;> ring

theorem delta_id : C.delta R.parties id l' l = R.gain := by
  rw [delta_eq]
  exact sum_congr rfl fun b _ => by simp only [id, fall]; ring

variable {R}

theorem gain_of_prefers (hc : R.payers = ∅) (h : C.Prefers l' l) : 0 ≤ R.gain := by
  obtain ⟨T, h1, h2⟩ := ((h.apply id chooser_id).and (eventually_value_sub R.parties (fun s b hb => out R hc s b hb) id)).exists
  rw [delta_id] at h2
  linarith

theorem delta_ge {m : ℝ} (hlow : ∀ b ∈ R.parties, 0 < fall R b → R.w b ≤ m) (hhigh : ∀ b ∈ R.parties, fall R b < 0 → m ≤ R.w b - R.L b) {φ : ℝ → ℝ} (hφ : Chooser φ) :
    ∃ k, 0 ≤ k ∧ k * R.gain ≤ C.delta R.parties φ l' l := by
  obtain ⟨k, hk0, hk⟩ := chooser_supergradient hφ m
  refine ⟨k, hk0, ?_⟩
  rw [delta_eq]
  unfold Reform.gain
  rw [mul_sum]
  refine sum_le_sum fun b hb => ?_
  have hL := R.L_nonneg b hb
  have hχ := (C.chance_pos b).le
  rcases lt_trichotomy (fall R b) 0 with hf | hf | hf
  · have h1 := hhigh b hb hf
    have := chord_bound hφ hk (x := R.w b) (y := R.w b - R.L b) ⟨fun _ => h1, fun h => by linarith⟩
    have h2 : C.chance b * -fall R b * (φ (R.w b) - φ (R.w b - R.L b)) ≤ C.chance b * -fall R b * (k * R.L b) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hχ (by linarith))
    show k * (C.chance b * R.L b * fall R b) ≤ _
    linarith
  · show k * (C.chance b * R.L b * fall R b) ≤ _
    rw [hf]; simp
  · have h1 := hlow b hb hf
    have := chord_bound hφ hk (x := R.w b - R.L b) (y := R.w b) ⟨fun h => by linarith, fun _ => h1⟩
    have h2 : C.chance b * fall R b * (k * R.L b) ≤ C.chance b * fall R b * (φ (R.w b) - φ (R.w b - R.L b)) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hχ hf.le)
    show k * (C.chance b * R.L b * fall R b) ≤ _
    linarith

theorem prefers_iff_of_above (hc : R.payers = ∅) {m : ℝ} (hlow : ∀ b ∈ R.parties, 0 < fall R b → R.w b ≤ m) (hhigh : ∀ b ∈ R.parties, fall R b < 0 → m ≤ R.w b - R.L b) :
    C.Prefers l' l ↔ 0 ≤ R.gain := by
  refine ⟨gain_of_prefers hc, fun h => prefers_of_delta R.parties (fun s b hb => out R hc s b hb) fun φ hφ => ?_⟩
  obtain ⟨k, hk, hle⟩ := delta_ge hlow hhigh hφ
  exact (mul_nonneg hk h).trans hle

theorem superior_of_above (hc : R.payers = ∅) {m : ℝ} (hlow : ∀ b ∈ R.parties, 0 < fall R b → R.w b ≤ m) (hhigh : ∀ b ∈ R.parties, fall R b < 0 → m ≤ R.w b - R.L b)
    (h : 0 < R.gain) : C.Superior l' l := by
  refine superior_of_delta R.parties (fun s b hb => out R hc s b hb) (fun φ hφ => ?_) (by rw [delta_id]; exact h)
  obtain ⟨k, hk, hle⟩ := delta_ge hlow hhigh hφ
  exact (mul_nonneg hk h.le).trans hle

theorem not_prefers_of_lower (hc : R.payers = ∅) {b₀ : W.Being} (hb₀ : b₀ ∈ R.parties) (hf : fall R b₀ < 0) (hL : 0 < R.L b₀) {k : ℝ} (hk : R.w b₀ - R.L b₀ < k)
    (h : ∀ b ∈ R.parties, 0 < fall R b → k ≤ R.w b - R.L b) : ¬ C.Prefers l' l := by
  intro hp
  have hneg : C.delta R.parties (fun x => min x k) l' l < 0 := by
    rw [delta_eq]
    refine sum_neg' (fun b hb => ?_) ⟨b₀, hb₀, ?_⟩
    · have hmono : min (R.w b - R.L b) k ≤ min (R.w b) k := min_le_min_right k (by linarith [R.L_nonneg b hb])
      rcases lt_or_ge 0 (fall R b) with hf' | hf'
      · have h1 := h b hb hf'
        rw [min_eq_right h1, min_eq_right (h1.trans (by linarith [R.L_nonneg b hb]))]; simp
      · exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (C.chance_pos b).le hf') (by linarith)
    · refine mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (C.chance_pos b₀) hf) (sub_pos.2 ?_)
      rw [min_eq_left hk.le]
      exact lt_min (by linarith) hk
  obtain ⟨T, h1, h2⟩ := ((hp.apply _ (chooser_min k)).and (eventually_value_sub R.parties (fun s b hb => out R hc s b hb) (fun x => min x k))).exists
  linarith

open FiniteLots in

theorem total_not_enough : ∑ i, ![(0 : ℝ), 2, 10, 10] i = 22 ∧ ∑ i, ![(2 : ℝ), 2, 8, 8] i = 20 ∧ ¬ Weak univ ![1, 1, 1, 1] ![(0 : ℝ), 2, 10, 10] ![2, 2, 8, 8] := by
  refine ⟨by rw [Fin.sum_univ_four]; norm_num, by rw [Fin.sum_univ_four]; norm_num, fun h => ?_⟩
  have := weak_iff_caps.1 h 2
  rw [Fin.sum_univ_four, Fin.sum_univ_four] at this
  norm_num at this

end Lex.ErrorsMoved
