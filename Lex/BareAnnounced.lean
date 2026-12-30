import Lex.BareReform

namespace Lex.BareAnnounced

open Finset Contract Filter

variable {W : World} {C : Contract W} {l l' : C.Law} {ι : Type*} [DecidableEq ι]
variable {D : W.Being → C.State → Prop} {cell : W.Being → C.State → ι} {w : W.Being → ι → ℝ} {y : C.State → W.Being → ℝ}

structure Announces (C : Contract W) (l l' : C.Law) (D : W.Being → C.State → Prop) (cell : W.Being → C.State → ι) (w : W.Being → ι → ℝ)
    (y : C.State → W.Being → ℝ) : Prop where
  same : ∀ s b, ¬ D b s → C.welfare l s b ≤ C.welfare l' s b
  sure : ∀ s b, D b s → w b (cell b s) ≤ C.welfare l' s b
  other_acts : ∀ s b, D b s → C.welfare l s b ≤ y s b
  own_choice : ∀ b i, 0 ≤ ∑ s ∈ C.states, open Classical in if D b s ∧ cell b s = i then C.prob s * (w b i - y s b) else 0

namespace Announces

variable (H : Announces C l l' D cell w y)
include H

theorem each {φ : ℝ → ℝ} (hφ : Chooser φ) (b : W.Being) :
    0 ≤ ∑ s ∈ C.states, C.prob s * (φ (C.welfare l' s b) - φ (C.welfare l s b)) := by
  classical

  choose k hk0 hk using fun i => chooser_supergradient hφ (w b i)
  have h1 : ∀ s ∈ C.states, (if D b s then k (cell b s) * (C.prob s * (w b (cell b s) - y s b)) else 0) ≤
      C.prob s * (φ (C.welfare l' s b) - φ (C.welfare l s b)) := fun s _ => by
    have hp := (C.prob_pos s).le
    split_ifs with hD
    · have g1 := hφ.1 (H.sure s b hD)
      have g2 := hφ.1 (H.other_acts s b hD)
      have g3 := hk (cell b s) (y s b)
      have : k (cell b s) * (w b (cell b s) - y s b) ≤ φ (C.welfare l' s b) - φ (C.welfare l s b) := by linarith
      have := mul_le_mul_of_nonneg_left this hp
      linarith
    · exact mul_nonneg hp (sub_nonneg.2 (hφ.1 (H.same s b hD)))
  refine le_trans ?_ (Finset.sum_le_sum h1)
  rw [← Finset.sum_fiberwise_of_maps_to (s := C.states) (t := C.states.image (cell b)) (g := cell b) fun s hs => Finset.mem_image_of_mem _ hs]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [Finset.sum_filter]
  have e : ∀ s ∈ C.states, (if cell b s = i then (if D b s then k (cell b s) * (C.prob s * (w b (cell b s) - y s b)) else 0) else 0) =
      k i * if D b s ∧ cell b s = i then C.prob s * (w b i - y s b) else 0 := fun s _ => by
    by_cases h1 : cell b s = i
    · subst h1; by_cases h2 : D b s <;> simp [h2]
    · simp [h1]
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum]
  refine mul_nonneg (hk0 i) ((H.own_choice b i).trans_eq (Finset.sum_congr rfl fun s _ => ?_))
  congr

theorem prefers : C.Prefers l' l := Eventually.of_forall fun T φ hφ => by
  have e := BareReform.valueP_sub_eq (C := C) (u := C.welfare l') (v := C.welfare l) T φ
  have : 0 ≤ Contract.valueP C T φ (C.welfare l') - Contract.valueP C T φ (C.welfare l) := by
    rw [e]; exact Finset.sum_nonneg fun b _ => mul_nonneg (C.chance_pos b).le (H.each hφ b)
  exact sub_nonneg.1 this

theorem superior (hs : ∃ b, 0 < ∑ s ∈ C.states, C.prob s * (C.welfare l' s b - C.welfare l s b)) :
    C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  obtain ⟨b₀, hb₀⟩ := hs
  have hS : C.Superior l' l := by
    refine ⟨H.prefers, id, chooser_id, (eventually_ge_atTop (W.gen b₀)).mono fun T hT => ?_⟩
    have e := BareReform.valueP_sub_eq (C := C) (u := C.welfare l') (v := C.welfare l) T id
    have : 0 < Contract.valueP C T id (C.welfare l') - Contract.valueP C T id (C.welfare l) := by
      rw [e]
      exact Finset.sum_pos' (fun b _ => mul_nonneg (C.chance_pos b).le (H.each chooser_id b))
        ⟨b₀, W.mem_upto.2 hT, mul_pos (C.chance_pos b₀) hb₀⟩
    exact sub_pos.1 this
  exact ⟨hS, fun hf => not_justified_of_superior hf hS⟩

end Announces

theorem announced_beats_secret (H : Announces C l l' D cell w y)
    (hs : (∃ b, (∀ s, ¬ D b s) ∧ ∃ s, C.welfare l s b < C.welfare l' s b) ∨
      ∃ b, 0 < ∑ s ∈ C.states, C.prob s * (C.welfare l' s b - C.welfare l s b)) :
    C.Superior l' l ∧ (l' ∈ C.feasible → ¬ C.Justified l) := by
  refine H.superior ?_
  rcases hs with ⟨b, hb, s, hlt⟩ | h
  · exact ⟨b, Finset.sum_pos' (fun s _ => mul_nonneg (C.prob_pos s).le (sub_nonneg.2 (H.same s b (hb s))))
      ⟨s, C.mem_states s, mul_pos (C.prob_pos s) (sub_pos.2 hlt)⟩⟩
  · exact h

omit [DecidableEq ι] in

theorem announced_tie (h : ∀ s b, C.welfare l' s b = C.welfare l s b) : ¬ C.Superior l' l ∧ ¬ C.Superior l l' := by
  have e : ∀ {a b : C.Law}, (∀ s x, C.welfare a s x = C.welfare b s x) → ¬ C.Superior a b := fun {a b} hab ⟨_, φ, _, hφ'⟩ => by
    obtain ⟨T, hT⟩ := hφ'.exists
    refine absurd hT (not_lt.2 (le_of_eq ?_))
    unfold Contract.value
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun x _ => by rw [hab]
  exact ⟨e h, e fun s x => (h s x).symm⟩

section Numbers

open SmallTable

noncomputable def secret (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ :=
  if b = 2 then (if l then 10 else if s = 2 then 11 else 6) else if b = 3 then (if l then 8 else 5) else 9

theorem secret_announces : Announces (mk secret) false true (fun (b : Fin 5) (_ : Fin 3) => b = 2) (fun _ _ => ()) (fun _ _ => 10)
    (fun (s : Fin 3) (b : Fin 5) => secret false s b) := by
  refine ⟨fun s b hb => ?_, fun s b hb => ?_, fun s b _ => le_rfl, fun b i => ?_⟩
  · show secret false s b ≤ secret true s b
    unfold secret; rw [ite_eq_right hb, ite_eq_right hb]; split_ifs <;> norm_num at *
  · show (10 : ℝ) ≤ secret true s b
    unfold secret; rw [ite_eq_left hb]; norm_num
  · show 0 ≤ ∑ s : Fin 3, _
    by_cases hb : b = (2 : Fin 5)
    · subst hb
      simp only [Fin.sum_univ_three, and_true, ite_true]
      show (0 : ℝ) ≤ 1 * (10 - secret false 0 2) + 1 * (10 - secret false 1 2) + 1 * (10 - secret false 2 2)
      norm_num [secret]
    · exact Finset.sum_nonneg fun s _ => by rw [ite_eq_right fun h => hb h.1]

theorem numbers_announced : (mk secret).Superior true false ∧ ¬ (mk secret).Justified false := by
  have := announced_beats_secret secret_announces (Or.inl ⟨(3 : Fin 5), fun _ => by decide, (0 : Fin 3), by
    show secret false 0 3 < secret true 0 3; norm_num [secret]⟩)
  exact ⟨this.1, this.2 trivial⟩

end Numbers

end Lex.BareAnnounced

#print axioms Lex.BareAnnounced.announced_beats_secret
#print axioms Lex.BareAnnounced.Announces.prefers
#print axioms Lex.BareAnnounced.announced_tie
#print axioms Lex.BareAnnounced.numbers_announced
