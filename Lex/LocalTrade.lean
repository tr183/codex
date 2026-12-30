import Lex.RegCivil
import Lex.InfoGuarantee

namespace Lex.LocalTrade

open Finset Contract

variable {W : World} {C : Contract W}

theorem classSum_nonneg_of_cells {ι : Type*} [DecidableEq ι] (f : C.State → ℝ) (info : C.State → ι) (s : C.State)
    (h : ∀ j, 0 ≤ ∑ x ∈ (C.conductClass s).filter (fun x => info x = j), C.prob x * f x) : 0 ≤ C.classSum f s := by
  classical
  unfold classSum
  rw [← Finset.sum_fiberwise_of_maps_to (s := C.conductClass s) (t := (C.conductClass s).image info) (g := info)
    fun x hx => Finset.mem_image_of_mem _ hx]
  exact Finset.sum_nonneg fun j _ => h j

theorem lift_superiorAPG {cap : W.Being → Prop} {ban lift : C.Law} (party : W.Being → Prop) {ι : Type*} [DecidableEq ι]
    (info : W.Being → C.State → ι)
    (outside : ∀ b, ¬ party b → ∀ s, C.welfare lift s b = C.welfare ban s b)
    (consent : ∀ b, party b → cap b → ∀ s j, 0 ≤ ∑ x ∈ (C.conductClass s).filter (fun x => info b x = j),
      C.prob x * (C.welfare lift x b - C.welfare ban x b))
    (known : ∀ b, party b → ¬ cap b → ∀ s, C.welfare ban s b ≤ C.welfare lift s b)
    (gain : ∃ s b, cap b ∧ 0 < C.classSum (fun x => C.welfare lift x b - C.welfare ban x b) s) :
    C.SuperiorAPG cap lift ban := by
  refine RegCivil.superiorAPG_of_classMeans (fun b hb s => RegCivil.conductPart_le_of_classSum_diff ?_)
    (fun b hb s => ?_) ?_
  · by_cases hp : party b
    · exact classSum_nonneg_of_cells _ (info b) s (consent b hp hb s)
    · unfold classSum
      exact Finset.sum_nonneg fun x _ => by
        show 0 ≤ C.prob x * (C.welfare lift x b - C.welfare ban x b)
        rw [outside b hp x, sub_self, mul_zero]
  · by_cases hp : party b
    · exact known b hp hb s
    · exact (outside b hp s).ge
  · obtain ⟨s, b, hb, hpos⟩ := gain
    refine ⟨s, b, ?_⟩
    unfold apgProfile
    simp only [hb, ite_true]
    rw [conductPart_eq, conductPart_eq]
    apply div_lt_div_of_pos_right _ (C.classWeight_pos s)
    have e : C.classSum (fun x => C.welfare lift x b - C.welfare ban x b) s =
        C.classSum (fun x => C.welfare lift x b) s - C.classSum (fun x => C.welfare ban x b) s := by
      unfold classSum; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun x _ => by ring
    linarith [e ▸ hpos]

theorem ban_not_justifiedAPG {cap : W.Being → Prop} {ban lift : C.Law} (hf : lift ∈ C.feasible)
    (h : C.SuperiorAPG cap lift ban) : ¬ C.JustifiedAPG cap ban := fun hj => hj.2 lift hf h

theorem lift_superior {ban lift : C.Law} (party : W.Being → Prop)
    (outside : ∀ b, ¬ party b → ∀ s, C.welfare lift s b = C.welfare ban s b)
    (consent : ∀ b, party b → ∀ s, C.welfare ban s b ≤ C.welfare lift s b)
    (gain : ∃ s b, C.welfare ban s b < C.welfare lift s b) : C.Superior lift ban :=
  superior_of_paretoBetter ⟨fun s b => by
    by_cases hp : party b
    · exact consent b hp s
    · exact (outside b hp s).ge, gain⟩

section Numbers

open InfoGuarantee
open Worlds.Space4 (sw B4)

noncomputable def qE : Fin 2 → ℝ := ![1 / 4, 3 / 4]

theorem qE_pos : ∀ ω, 0 < qE ω := fun ω => by fin_cases ω <;> simp [qE]

noncomputable def wE (b : ℝ) (l : Bool) (ω : Fin 2) (a : B4) : ℝ :=
  if l ∧ (a = 0 ∨ a = 3) then ![2, b] ω else 1

theorem mean_wE (b : ℝ) {a : B4} (ha : a = 0 ∨ a = 3) : mean (Fin 2) qE (fun ω => wE b true ω a) = 1 / 2 + 3 / 4 * b := by
  simp [mean, wE, qE, ha, Fin.sum_univ_two]; ring

example : ¬ (natC (Fin 2) qE qE_pos Bool Set.univ (wE 1)).JustifiedAPG (fun _ => True) false := by
  classical
  refine ban_not_justifiedAPG (lift := true) (Set.mem_univ _) (lift_superiorAPG (fun a : B4 => a = 0 ∨ a = 3)
    (fun _ s => s.2) (fun b hb s => ?_) (fun b hb _ s j => ?_) (fun _ _ h => absurd trivial h) ⟨(0, 0), (0 : B4), trivial, ?_⟩)
  · show wE 1 true s.2 b = wE 1 false s.2 b
    simp only [wE, true_and]
    rw [ite_eq_right hb]; simp
  · refine Finset.sum_nonneg fun x _ => mul_nonneg (qE_pos x.2).le ?_
    show 0 ≤ wE 1 true x.2 b - wE 1 false x.2 b
    obtain ⟨-, ω⟩ := x
    fin_cases ω <;> simp [wE, hb]
  · refine Finset.sum_pos' (fun x _ => mul_nonneg (qE_pos x.2).le ?_) ⟨(0, 0), mem_conductClass_self _, ?_⟩
    · show 0 ≤ wE 1 true x.2 0 - wE 1 false x.2 0
      obtain ⟨-, ω⟩ := x
      fin_cases ω <;> simp [wE]
    · show 0 < qE 0 * (wE 1 true 0 0 - wE 1 false 0 0)
      simp [wE, qE]

example : ¬ (natC (Fin 2) qE qE_pos Bool Set.univ (wE 0)).SuperiorAPG (fun _ => True) true false := by
  rw [superiorAPG_iff_sup2 qE_pos (c := 1) fun k ω => by simp [wE]]
  intro h
  have h1 := h.1 id chooser_id
  have e : ∀ a : B4, mean (Fin 2) qE (fun ω => wE 0 false ω a) = 1 := fun a => by
    simp [wE, mean, qE, Fin.sum_univ_two]; norm_num
  simp only [dm, vm, id] at h1
  rw [e, e, mean_wE 0 (Or.inl rfl), mean_wE 0 (Or.inr rfl)] at h1
  norm_num at h1

end Numbers

end Lex.LocalTrade
