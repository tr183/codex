import Lex.CoreAPG

open Finset Filter

namespace Lex.EqualRightsAPG

open Contract

variable {W : World} {C : Contract W}

theorem conductPart_draw {a b : W.Being} {d : C.Law} {v : ℝ}
    (hcost : ∀ s, C.welfare d s a + C.welfare d s b = v)
    (hfair : ∀ s, C.classSum (fun x => C.welfare d x a) s = C.classSum (fun x => C.welfare d x b) s)
    (s : C.State) :
    C.conductPart (C.welfare d) s a = v / 2 ∧ C.conductPart (C.welfare d) s b = v / 2 := by
  have hW := (classWeight_pos (C := C) s).ne'
  have hsum : C.classSum (fun x => C.welfare d x a) s + C.classSum (fun x => C.welfare d x b) s =
      v * C.classWeight s := by
    rw [← classSum_add]
    simp only [hcost]
    exact classSum_const (f := fun _ => v) fun _ _ => rfl
  rw [conductPart_eq, conductPart_eq, hfair s]
  rw [hfair s] at hsum
  have e : C.classSum (fun x => C.welfare d x b) s / C.classWeight s = v / 2 := by
    rw [div_eq_div_iff hW two_ne_zero]
    linarith
  exact ⟨e, e⟩

open Classical in

theorem draw_superiorAPG_fixed {cap : W.Being → Prop} {a b : W.Being} (hab : a ≠ b) (ha : cap a) (hb : cap b)
    (hch : C.chance a = C.chance b) [Nonempty C.State] {d f : C.Law} {x y : ℝ} (hxy : y < x)
    (hfa : ∀ s, C.welfare f s a = x) (hfb : ∀ s, C.welfare f s b = y)
    (hcost : ∀ s, C.welfare d s a + C.welfare d s b = x + y)
    (hfair : ∀ s, C.classSum (fun s' => C.welfare d s' a) s = C.classSum (fun s' => C.welfare d s' b) s)
    (hrest : ∀ c, c ≠ a → c ≠ b → ∀ s, C.welfare d s c = C.welfare f s c) :
    C.SuperiorAPG cap d f := by
  have hda : ∀ s, C.apgProfile cap (C.welfare d) s a = (x + y) / 2 := fun s => by
    simp only [Contract.apgProfile, if_pos ha]
    exact (conductPart_draw hcost hfair s).1
  have hdb : ∀ s, C.apgProfile cap (C.welfare d) s b = (x + y) / 2 := fun s => by
    simp only [Contract.apgProfile, if_pos hb]
    exact (conductPart_draw hcost hfair s).2
  have hfa' : ∀ s, C.apgProfile cap (C.welfare f) s a = x := fun s => by
    simp only [Contract.apgProfile, if_pos ha]
    rw [conductPart_of_const (w := C.welfare f) (b := a) (fun s s' _ => by rw [hfa, hfa])]
    exact hfa s
  have hfb' : ∀ s, C.apgProfile cap (C.welfare f) s b = y := fun s => by
    simp only [Contract.apgProfile, if_pos hb]
    rw [conductPart_of_const (w := C.welfare f) (b := b) (fun s s' _ => by rw [hfb, hfb])]
    exact hfb s
  have hc : ∀ c, c ≠ a → c ≠ b → ∀ s,
      C.apgProfile cap (C.welfare d) s c = C.apgProfile cap (C.welfare f) s c := by
    intro c h1 h2 s
    simp only [Contract.apgProfile]
    split_ifs
    · exact conductPart_col (hrest c h1 h2) s
    · exact hrest c h1 h2 s
  have hPs : 0 < ∑ s ∈ C.states, C.prob s := by
    obtain ⟨s₀⟩ := ‹Nonempty C.State›
    exact Finset.sum_pos (fun s _ => C.prob_pos s) ⟨s₀, C.mem_states s₀⟩
  have key : ∀ (φ : ℝ → ℝ) (T : ℕ), a ∈ W.upto T → b ∈ W.upto T →
      C.valueP T φ (C.apgProfile cap (C.welfare d)) - C.valueP T φ (C.apgProfile cap (C.welfare f)) =
        C.chance b * (∑ s ∈ C.states, C.prob s) * (2 * φ ((x + y) / 2) - φ x - φ y) := by
    intro φ T ha' hb'
    rw [valueP_eq_beings, valueP_eq_beings, ← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ ha']
    have hb'' : b ∈ (W.upto T).erase a := Finset.mem_erase.2 ⟨hab.symm, hb'⟩
    rw [← Finset.add_sum_erase _ _ hb'']
    have hz : ∑ c ∈ ((W.upto T).erase a).erase b,
        (C.chance c * ∑ s ∈ C.states, C.prob s * φ (C.apgProfile cap (C.welfare d) s c) -
          C.chance c * ∑ s ∈ C.states, C.prob s * φ (C.apgProfile cap (C.welfare f) s c)) = 0 := by
      refine Finset.sum_eq_zero fun c hc' => ?_
      obtain ⟨hcb, hc''⟩ := Finset.mem_erase.1 hc'
      obtain ⟨hca, -⟩ := Finset.mem_erase.1 hc''
      simp only [hc c hca hcb, sub_self]
    rw [hz]
    simp only [hda, hdb, hfa', hfb', ← Finset.sum_mul, hch]
    ring
  have hev : ∀ᶠ T in atTop, a ∈ W.upto T ∧ b ∈ W.upto T :=
    eventually_atTop.2 ⟨max (W.gen a) (W.gen b), fun T hT =>
      ⟨W.mem_upto.2 ((le_max_left _ _).trans hT), W.mem_upto.2 ((le_max_right _ _).trans hT)⟩⟩
  refine ⟨hev.mono fun T hT φ hφ => ?_, fun z => min z ((x + y) / 2), chooser_min _, hev.mono fun T hT => ?_⟩
  · have hJ := hφ.2.2 (Set.mem_univ x) (Set.mem_univ y) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hJ
    have e : (1 / 2 : ℝ) * x + 1 / 2 * y = (x + y) / 2 := by ring
    rw [e] at hJ
    have h := key φ T hT.1 hT.2
    have hnn : 0 ≤ C.chance b * (∑ s ∈ C.states, C.prob s) * (2 * φ ((x + y) / 2) - φ x - φ y) :=
      mul_nonneg (mul_nonneg (C.chance_pos b).le hPs.le) (by linarith)
    show C.valueP T φ (C.apgProfile cap (C.welfare f)) ≤ C.valueP T φ (C.apgProfile cap (C.welfare d))
    linarith
  · have h := key (fun z => min z ((x + y) / 2)) T hT.1 hT.2
    have e1 : min x ((x + y) / 2) = (x + y) / 2 := min_eq_right (by linarith)
    have e2 : min y ((x + y) / 2) = y := min_eq_left (by linarith)
    simp only [min_self, e1, e2] at h
    have hpos : 0 < C.chance b * (∑ s ∈ C.states, C.prob s) * (2 * ((x + y) / 2) - (x + y) / 2 - y) :=
      mul_pos (mul_pos (C.chance_pos b) hPs) (by linarith)
    show C.valueP T _ (C.apgProfile cap (C.welfare f)) < C.valueP T _ (C.apgProfile cap (C.welfare d))
    linarith

theorem not_justifiedAPG_fixed {cap : W.Being → Prop} {a b : W.Being} (hab : a ≠ b) (ha : cap a) (hb : cap b)
    (hch : C.chance a = C.chance b) [Nonempty C.State] {d f : C.Law} {x y : ℝ} (hxy : y < x)
    (hfa : ∀ s, C.welfare f s a = x) (hfb : ∀ s, C.welfare f s b = y)
    (hcost : ∀ s, C.welfare d s a + C.welfare d s b = x + y)
    (hfair : ∀ s, C.classSum (fun s' => C.welfare d s' a) s = C.classSum (fun s' => C.welfare d s' b) s)
    (hrest : ∀ c, c ≠ a → c ≠ b → ∀ s, C.welfare d s c = C.welfare f s c) (hd : d ∈ C.feasible) :
    ¬ C.JustifiedAPG cap f := fun h =>
  h.2 d hd (draw_superiorAPG_fixed hab ha hb hch hxy hfa hfb hcost hfair hrest)

end Lex.EqualRightsAPG

#print axioms Lex.EqualRightsAPG.conductPart_draw
#print axioms Lex.EqualRightsAPG.draw_superiorAPG_fixed
#print axioms Lex.EqualRightsAPG.not_justifiedAPG_fixed
