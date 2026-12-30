import Lex.Freedom
import Lex.Criminal

namespace Lex.BareLibertyTest

open Contract Finset Filter

variable {W : World} {C : Contract W} {compt : C.State → W.Being → Prop} {l l' : C.Law} {b : W.Being} {x : W.Liberty}

theorem protection_le {P : Finset W.Being} {c : W.Being → ℝ} (hc : ∀ a ∈ P, 0 ≤ c a)
    (ho : ∀ a ∈ P, a ≠ b → C.expWelfare l a ≤ C.expWelfare l' a + c a)
    (hout : ∀ a, a ≠ b → a ∉ P → C.expWelfare l a ≤ C.expWelfare l' a) (T : ℕ) :
    protection C l l' b T ≤ ∑ a ∈ P, C.chance a * c a := by
  classical
  unfold protection
  have h1 : ∀ a ∈ (W.upto T).erase b, C.chance a * max (C.expWelfare l a - C.expWelfare l' a) 0 ≤
      if a ∈ P then C.chance a * c a else 0 := by
    intro a ha
    have hab := Finset.ne_of_mem_erase ha
    split_ifs with h
    · exact mul_le_mul_of_nonneg_left (max_le (by linarith [ho a h hab]) (hc a h)) (C.chance_pos a).le
    · rw [max_eq_right (by linarith [hout a hab h]), mul_zero]
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.sum_filter]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun a ha => (Finset.mem_filter.1 ha).2)
    fun a ha _ => mul_nonneg (C.chance_pos a).le (hc a ha)

theorem lift_ge {P : Finset W.Being} {c : W.Being → ℝ} (hc : ∀ a ∈ P, 0 ≤ c a)
    (ho : ∀ a ∈ P, a ≠ b → C.expWelfare l a ≤ C.expWelfare l' a + c a)
    (hout : ∀ a, a ≠ b → a ∉ P → C.expWelfare l a ≤ C.expWelfare l' a) {T : ℕ} (hT : W.gen b ≤ T) :
    C.value T id l + (C.chance b * holderValue C compt l l' b - ∑ a ∈ P, C.chance a * c a) ≤
      C.valueP T id (C.judged compt l l' b) := by
  have h1 := weighing_identity compt l l' b hT
  have h2 := protection_le hc ho hout T
  have h3 : 0 ≤ othersValue C l l' b T := Finset.sum_nonneg fun a _ => mul_nonneg (C.chance_pos a).le (le_max_right _ _)
  linarith

theorem bar_fails {lift : C.Law → W.Being → W.Liberty → C.Law} (hx : ¬ C.free l b x) {P : Finset W.Being} {c : W.Being → ℝ}
    (hc : ∀ a ∈ P, 0 ≤ c a) (ho : ∀ a ∈ P, a ≠ b → C.expWelfare l a ≤ C.expWelfare l' a + c a)
    (hout : ∀ a, a ≠ b → a ∉ P → C.expWelfare l a ≤ C.expWelfare l' a) (hf : l' ∈ C.feasible)
    (hw : ∑ a ∈ P, C.chance a * c a ≤ C.chance b * holderValue C compt l l' b) :
    (lift l b x = l' → ¬ C.WeighedFreedomStrict compt lift l) ∧ (ExactLift C l b x l' → ¬ C.FreedomTest compt l) ∧
      (lift l b x = l' → ∑ a ∈ P, C.chance a * c a < C.chance b * holderValue C compt l l' b → ¬ C.WeighedFreedom compt lift l) := by
  have key : ∀ᶠ T in atTop, C.value T id l + (C.chance b * holderValue C compt l l' b - ∑ a ∈ P, C.chance a * c a) ≤
      C.valueP T id (C.judged compt l l' b) := by
    filter_upwards [eventually_ge_atTop (W.gen b)] with T hT
    exact lift_ge hc ho hout hT
  refine ⟨fun hl h => ?_, fun hl h => ?_, fun hl hs h => ?_⟩
  · obtain ⟨T, h1, h2⟩ := (key.and (h b x hx (hl ▸ hf))).exists
    rw [hl] at h2; linarith
  · obtain ⟨T, h1, h2⟩ := (key.and (h b x hx l' hf hl)).exists
    linarith
  · obtain ⟨T, h1, h2⟩ := (key.and (h b x hx (hl ▸ hf))).exists
    rw [hl] at h2; linarith

theorem cost_of_disapproval (D : Disapproval C) {a : W.Being} {r : C.State → ℝ}
    (h : ∀ s, D.felt l s a - D.felt l' s a ≤ D.disapproval l' s a - D.disapproval l s a + r s) :
    C.expWelfare l a ≤ C.expWelfare l' a + ∑ s ∈ C.states, C.prob s * r s := by
  unfold Contract.expWelfare
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (C.prob_pos s).le
  have := h s
  rw [D.welfare_eq, D.welfare_eq]; linarith

theorem worth_of_holder {g : C.State → ℝ} (hg : ∀ s, compt s b → g s ≤ max (C.welfare l' s b - C.welfare l s b) 0)
    (hg' : ∀ s, ¬ compt s b → g s ≤ C.welfare l' s b - C.welfare l s b) :
    ∑ s ∈ C.states, C.prob s * g s ≤ holderValue C compt l l' b := by
  unfold holderValue
  refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (C.prob_pos s).le
  unfold Contract.judged
  by_cases h : compt s b
  · rw [ite_eq_left ⟨rfl, h⟩]
    refine (hg s h).trans ?_
    rcases le_total (C.welfare l' s b) (C.welfare l s b) with h1 | h1
    · rw [max_eq_right h1, max_eq_right (by linarith)]; linarith
    · rw [max_eq_left h1, max_eq_left (by linarith)]
  · rw [ite_eq_right fun h1 => h h1.2]
    exact hg' s h

theorem not_kept_of_bar {S : Set C.Law} {Q : C.Law → Prop} (hS : ∃ m ∈ S, Q m) (h : ¬ Q l) : l ∉ C.filterOr S Q :=
  fun hl => h (Contract.filterOr_of_exists hS hl)

theorem not_in_cascade_of_bar (I : Institutions C) (t : ℝ)
    (hS : ∃ m ∈ Contract.cascadeSuffering C, C.WeighedFreedomStrict I.competent I.lift m)
    (h : ¬ C.WeighedFreedomStrict I.competent I.lift l) : l ∉ Contract.Cascade C I t :=
  fun hl => not_kept_of_bar hS h (Contract.cascade_subset_freedom I t hl)

theorem not_exAnte_of_prefers {lift : C.Law → W.Being → W.Liberty → C.Law} (hx : ¬ C.free l b x) (hf : lift l b x ∈ C.feasible) :
    (C.Prefers (lift l b x) l → ¬ C.ExAnteFreedomStrict compt lift l) ∧ (C.Superior (lift l b x) l → ¬ C.ExAnteFreedom compt lift l) := by
  have hle : ∀ s a, C.welfare (lift l b x) s a ≤ C.judged compt l (lift l b x) b s a := by
    intro s a; unfold Contract.judged; split_ifs
    · exact le_max_left _ _
    · exact le_rfl
  have hv : ∀ (φ : ℝ → ℝ), Chooser φ → ∀ T, C.value T φ (lift l b x) ≤ C.valueP T φ (C.judged compt l (lift l b x) b) :=
    fun φ hφ T => Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_left (hφ.1 (hle s a)) (Contract.weight_pos s a).le
  refine ⟨fun h h' => h' b x hx hf (h.mono fun T hT φ hφ => (hT φ hφ).trans (hv φ hφ T)), fun h h' => h' b x hx hf ?_⟩
  obtain ⟨h1, φ, hφ, h2⟩ := h
  exact ⟨h1.mono fun T hT φ hφ => (hT φ hφ).trans (hv φ hφ T), φ, hφ, h2.mono fun T hT => hT.trans_le (hv φ hφ T)⟩

theorem of_selfRegarding {lift : C.Law → W.Being → W.Liberty → C.Law} (hx : ¬ C.free l b x) (hf : lift l b x ∈ C.feasible)
    (hsr : Criminal.SelfRegarding C lift l b x) (hinc : ∀ s, ¬ compt s b → C.welfare l s b ≤ C.welfare (lift l b x) s b) :
    ¬ C.WeighedFreedomStrict compt lift l := by
  refine (bar_fails (P := ∅) (c := fun _ => 0) (l' := lift l b x) hx (fun _ h => absurd h (Finset.notMem_empty _))
    (fun _ h => absurd h (Finset.notMem_empty _)) (fun a ha _ => ?_) hf ?_).1 rfl
  · exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hsr s a ha) (C.prob_pos s).le
  · rw [Finset.sum_empty]
    refine mul_nonneg (C.chance_pos b).le ?_
    have := worth_of_holder (C := C) (compt := compt) (l := l) (l' := lift l b x) (b := b) (g := fun _ => 0)
      (fun s _ => le_max_right _ _) fun s h => by linarith [hinc s h]
    simpa using this

section Numbers

open Freedom Freedom.Small

noncomputable def barC : Contract world3 := mk Bool Set.univ (fun l _ a => if l then ![5, 7, 1] a else ![0, 10, 2] a) fun l a _ => l ∨ a ≠ 0

example : ¬ barC.FreedomTest (fun _ _ => True) false := by
  have e : ∀ (l : Bool) (a : Fin 3), barC.expWelfare l a = 4 * (if l then ![5, 7, 1] a else ![0, 10, 2] a) := fun l a => by
    refine (expWelfare_mk l a).trans ?_
    simp
  refine (bar_fails (C := barC) (l := false) (l' := true) (b := (0 : Fin 3)) (x := ()) (lift := fun _ _ _ => true) (P := {1, 2})
    (c := fun a => if a = 1 then 12 else 4) ?_ ?_ ?_ ?_ trivial ?_).2.1 ?_
  · intro h; simp [barC] at h
  · intro a _; split_ifs <;> norm_num
  · intro a ha _
    rw [e, e]; fin_cases a <;> simp_all <;> norm_num
  · intro a h1 h2; fin_cases a <;> simp_all
  · have := worth_of_holder (C := barC) (compt := fun _ _ => True) (l := false) (l' := true) (b := (0 : Fin 3)) (g := fun _ => 5)
      (fun s _ => by show (5 : ℝ) ≤ max ((5 : ℝ) - 0) 0; norm_num) fun s h => absurd trivial h
    have h2 : ∑ s ∈ barC.states, barC.prob s * (5 : ℝ) = 20 := by
      show ∑ s ∈ (Finset.univ : Finset S4), (1 : ℝ) * 5 = 20
      simp; norm_num
    rw [h2] at this
    have h3 : barC.chance (0 : Fin 3) = 2 := by show chance3 0 = 2; simp [chance3]
    have h4 : ∑ a ∈ ({1, 2} : Finset (Fin 3)), barC.chance a * (if a = 1 then (12 : ℝ) else 4) = 28 := by
      show ∑ a ∈ ({1, 2} : Finset (Fin 3)), chance3 a * (if a = 1 then (12 : ℝ) else 4) = 28
      rw [Finset.sum_pair (by decide)]; simp [chance3]; norm_num
    refine h4.le.trans ?_
    rw [h3]; linarith
  · refine ⟨Or.inl rfl, fun c y h => ?_, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ => rfl, fun _ => rfl, fun _ => Iff.rfl⟩
    have hc : c ≠ (0 : Fin 3) := fun h0 => h ⟨h0, rfl⟩
    exact ⟨fun _ => Or.inr hc, fun _ => Or.inl rfl⟩

end Numbers

end Lex.BareLibertyTest

#print axioms Lex.BareLibertyTest.protection_le
#print axioms Lex.BareLibertyTest.lift_ge
#print axioms Lex.BareLibertyTest.bar_fails
#print axioms Lex.BareLibertyTest.cost_of_disapproval
#print axioms Lex.BareLibertyTest.worth_of_holder
#print axioms Lex.BareLibertyTest.not_kept_of_bar
#print axioms Lex.BareLibertyTest.not_in_cascade_of_bar
#print axioms Lex.BareLibertyTest.not_exAnte_of_prefers
#print axioms Lex.BareLibertyTest.of_selfRegarding
