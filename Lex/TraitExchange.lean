import Lex.TraitThreshold
import Lex.AlikeBase
import Lex.PairModels
import Lex.Inst.Restriction

open Finset

namespace Lex

namespace Contract

variable {W : World} {C : Contract W}

open Classical in

theorem SwapOf.expWelfare_act {b b' : W.Being} (σ : SwapOf C b b') (l : C.Law) :
    C.expWelfare (σ.act l) b' = C.expWelfare l b := by
  unfold expWelfare
  symm
  refine Finset.sum_equiv σ.τ (fun s => iff_of_true (C.mem_states s) (C.mem_states _)) fun s _ => ?_
  rw [σ.prob_τ, σ.welfare_act, Equiv.swap_apply_right]

theorem AlikeV.symm {b b' : W.Being} (h : AlikeV C b b') : AlikeV C b' b := AlikeReading.AlikeO.symm h

open Classical in

theorem AlikeV.exists_expWelfare {b b' : W.Being} (h : AlikeV C b b') {l : C.Law} (hl : l ∈ C.feasible) :
    ∃ l' ∈ C.feasible, C.expWelfare l' b' = C.expWelfare l b := by
  obtain ⟨-, -, ⟨m⟩⟩ := h
  obtain ⟨l', hl', k⟩ := m.fwd l hl
  refine ⟨l', hl', m.sum_eq fun s s' hs => ?_⟩
  have e : C.welfare l' s' b' = C.welfare l s _ := congrArg (·.1.1.1) (k.obs s s' hs b')
  rw [e, Equiv.swap_apply_right]

theorem not_alikeV_of_expWelfare {b b' : W.Being} {l : C.Law} (hl : l ∈ C.feasible)
    (h : ∀ l' ∈ C.feasible, C.expWelfare l' b' ≠ C.expWelfare l b) : ¬ AlikeV C b b' := fun ha => by
  obtain ⟨l', hl', e⟩ := ha.exists_expWelfare hl
  exact h l' hl' e

end Contract

namespace TraitThreshold

open Contract

variable {W : World} {C : Contract W}

theorem not_alikeAt_of_wrongful {b b' : W.Being} {lT : C.Law} {w c pT pN : ℝ} (hc : c ≠ 0)
    (hT1 : pT ≠ 1) (hne : pT ≠ pN) (hb : C.expWelfare lT b = w - (1 - pT) * c)
    (hb' : ∀ l ∈ C.feasible, C.expWelfare l b' = w ∨ C.expWelfare l b' = w - (1 - pN) * c) :
    ¬ AlikeReading.AlikeAt C id lT b b' := by
  refine AlikeReading.not_alikeAt_of_expWelfare fun l' hl' e => ?_
  rw [hb] at e
  rcases hb' l' hl' with h | h <;> rw [h] at e
  · have : (1 - pT) * c = 0 := by linarith
    rcases mul_eq_zero.1 this with h0 | h0
    · exact hT1 (by linarith)
    · exact hc h0
  · have : (pT - pN) * c = 0 := by linarith
    rcases mul_eq_zero.1 this with h0 | h0
    · exact hne (by linarith)
    · exact hc h0

theorem not_alikeV_of_wrongful {b b' : W.Being} {lT : C.Law} (hf : lT ∈ C.feasible) {w c pT pN : ℝ} (hc : c ≠ 0)
    (hT1 : pT ≠ 1) (hne : pT ≠ pN) (hb : C.expWelfare lT b = w - (1 - pT) * c)
    (hb' : ∀ l ∈ C.feasible, C.expWelfare l b' = w ∨ C.expWelfare l b' = w - (1 - pN) * c) : ¬ AlikeV C b b' := fun h =>
  not_alikeAt_of_wrongful hc hT1 hne hb hb' (AlikeReading.AlikeR.alikeAt h hf)

theorem targeting_passes_freedom_only_if {compt : C.State → W.Being → Prop} {lT lL : C.Law} {b : W.Being}
    {x : W.Liberty} {K : Case} (hR : Reduces C lT lL K) (hx : ¬ C.free lT b x) (hl : ExactLift C lT b x lL)
    (hf : lL ∈ C.feasible) (hF : FreedomTest C compt lT) : (1 - K.p) * K.c < K.p * K.d * K.H := by
  by_contra hn
  have hle : K.measured id ≤ K.unmeasured id := by
    by_contra h
    exact hn (K.utilitarian_gt_iff.1 (not_le.1 h))
  obtain ⟨κ, h0, -, hv⟩ := hR
  refine PairModels.freedom_fail hx hl hf (Filter.Eventually.of_forall fun T => ?_) hF
  have e := hv T id chooser_id
  have : κ T * (K.measured id - K.unmeasured id) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (h0 T) (by linarith)
  linarith

theorem targeting_kept_only_if_every_chooser_G3 {compt : C.State → W.Being → Prop} {lT lL : C.Law} {b : W.Being}
    {x : W.Liberty} {K : Case} (hR : Reduces C lT lL K) (hx : ¬ C.free lT b x) (hl : ExactLift C lT b x lL)
    (hf : lL ∈ C.feasible) (hF : FreedomTest C compt lT) (hG3 : K.p ≤ 1 / 2) :
    ∀ φ : ℝ → ℝ, Chooser φ → K.unmeasured φ ≤ K.measured φ := by
  have h := targeting_passes_freedom_only_if hR hx hl hf hF
  refine K.every_prefers_measured_iff.2 (Or.inr ⟨?_, h.le⟩)
  by_contra hcH
  have h1 : K.p * K.d * K.H ≤ K.p * K.H :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_right K.p_nonneg K.d_le_one) K.H_nonneg
  have h2 : K.p * K.H ≤ K.p * K.c := mul_le_mul_of_nonneg_left (not_le.1 hcH).le K.p_nonneg
  have h3 : K.p * K.c ≤ (1 - K.p) * K.c := mul_le_mul_of_nonneg_right (by linarith) K.c_nonneg
  linarith

theorem split_fails_freedom_G3 {compt : C.State → W.Being → Prop} {lT lL : C.Law} {b : W.Being}
    {x : W.Liberty} {K : Case} (hR : Reduces C lT lL K) (hx : ¬ C.free lT b x) (hl : ExactLift C lT b x lL)
    (hf : lL ∈ C.feasible) (hG3 : K.p ≤ 1 / 2) (hS : K.Split) : ¬ FreedomTest C compt lT := fun hF => by
  obtain ⟨-, φ, hφ, h⟩ := hS
  exact absurd (targeting_kept_only_if_every_chooser_G3 hR hx hl hf hF hG3 φ hφ) (not_le.2 h)

namespace Profiling

open Lex.Checks.TwoOffices (world kindT)
open Lex.Inst.Restriction.UnequalModel (badU)

abbrev PLaw := Bool × Bool

noncomputable def loss (l : PLaw) (s : Fin 3) (b : Fin 5) : ℝ :=
  if b = 0 then (if l.1 = true ∧ s ≠ 0 then 3 else 0)
  else if b = 1 then (if l.2 = true ∧ s = 0 then 3 else 0)
  else if b = 4 then (if (s = 0 ∧ l.1 = false) ∨ (s ≠ 0 ∧ l.2 = false) then 2 else 0)
  else 0

theorem loss_nonneg (l : PLaw) (s : Fin 3) (b : Fin 5) : 0 ≤ loss l s b := by
  unfold loss; split_ifs <;> norm_num

def holdsP (l : PLaw) (b : Fin 5) : Prop := (b = 0 → l.1 = false) ∧ (b = 1 → l.2 = false)

noncomputable abbrev cp : Contract world :=
  Assemble.assemble PLaw Set.univ
    { State := Fin 3, states := Finset.univ, bad := badU
      some_bad := fun s => ⟨if s = 0 then 0 else 1, by fin_cases s <;> decide⟩
      some_good := fun s => ⟨if s = 0 then 1 else 0, trivial, by fin_cases s <;> decide⟩
      bad_possible := fun b _ => by fin_cases b <;> decide
      animal_lower := fun b _ hb _ => by apply le_of_lt; fin_cases b <;> simp [kindT] at hb }
    { welfare := fun l s b => 0 - loss l s b, suffering := fun l s b => loss l s b
      share := fun _ _ _ => 0, good := fun _ x _ => x, env := fun _ _ _ _ => 1, use := fun _ _ _ _ => 1
      regen := fun _ x => x + 1, suffering_nonneg := loss_nonneg
      welfare_eq := fun _ _ _ => rfl, good_mono_share := fun _ _ _ _ h => h
      regen_mono := fun _ _ _ h => by simpa using h
      budget := fun _ _ _ _ _ _ => by simp }
    (N := { holds := fun l b _ => holdsP l b })

abbrev lT : PLaw := (false, true)

abbrev lB : PLaw := (false, false)

theorem expWelfare_eq (l : PLaw) (b : Fin 5) :
    cp.expWelfare l b = -(loss l 0 b + loss l 1 b + loss l 2 b) := by
  simp only [Contract.expWelfare, Fin.sum_univ_three]
  ring

theorem not_alikeAt {b : Fin 5} (hb : b ≠ 1) : ¬ AlikeReading.AlikeAt cp id lT (1 : Fin 5) b := by
  refine AlikeReading.not_alikeAt_of_expWelfare (C := cp) (l := lT) fun l' _ => ?_
  rw [expWelfare_eq, expWelfare_eq]
  obtain ⟨x, y⟩ := l'
  fin_cases b <;> cases x <;> cases y <;> simp [loss] at hb ⊢ <;> norm_num

theorem not_alike {b : Fin 5} (hb : b ≠ 1) : ¬ AlikeV cp (1 : Fin 5) b := fun h =>
  not_alikeAt hb (AlikeReading.AlikeR.alikeAt h (Set.mem_univ _))

theorem rightsTest_targeting : RightsTest cp lT := by
  intro r b b' _ _ hal
  by_cases h : b = 1
  · subst h
    by_cases h' : b' = 1
    · subst h'; exact Iff.rfl
    · exact absurd hal (not_alikeAt h')
  · by_cases h' : b' = 1
    · subst h'
      exact absurd (AlikeReading.AlikeAtO.symm hal) (not_alikeAt h)
    · exact iff_of_true ⟨fun _ => rfl, fun e => absurd e h⟩ ⟨fun _ => rfl, fun e => absurd e h'⟩

theorem targeting_withholds : ¬ cp.holds lT (1 : Fin 5) () ∧ cp.holds lT (0 : Fin 5) () :=
  ⟨fun h => absurd (h.2 rfl) (by simp), ⟨fun _ => rfl, fun e => absurd e (by decide)⟩⟩

theorem value_eq (T : ℕ) (φ : ℝ → ℝ) (l : PLaw) :
    cp.value T φ l = ∑ s : Fin 3, ∑ b : Fin 5, φ (0 - loss l s b) := by
  have hu : world.upto T = (Finset.univ : Finset (Fin 5)) := by
    ext b
    simp only [Finset.mem_univ, iff_true]
    exact (World.mem_upto (W := world)).2 (Nat.zero_le T)
  rw [Contract.value, hu]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ => by
    show (1 : ℝ) * 1 * φ _ = _
    rw [one_mul, one_mul]

theorem split (T : ℕ) : cp.value T id lB < cp.value T id lT ∧
    Chooser (fun x : ℝ => min x (-2)) ∧
      cp.value T (fun x : ℝ => min x (-2)) lT < cp.value T (fun x : ℝ => min x (-2)) lB := by
  refine ⟨?_, chooser_min _, ?_⟩
  · rw [value_eq, value_eq]
    simp [Fin.sum_univ_three, Fin.sum_univ_five, loss]
    norm_num
  · rw [value_eq, value_eq]
    simp [Fin.sum_univ_three, Fin.sum_univ_five, loss]
    norm_num

theorem rights_test_silent : (RightsTest cp lT ↔ RightsTest cp lB) ∧ ¬ AlikeV cp (1 : Fin 5) (0 : Fin 5) :=
  ⟨iff_of_true rightsTest_targeting (rightsTest_of_same_holds cp fun r b b' _ _ =>
    iff_of_true ⟨fun _ => rfl, fun _ => rfl⟩ ⟨fun _ => rfl, fun _ => rfl⟩), not_alike (by decide)⟩

end Profiling

end TraitThreshold

end Lex
