import Lex.BareReadings

namespace Lex.BareOrderBridge

open Contract MinCascade CoreOD NatureFreeOrder APCommonFactor BareReadings

variable {W : World} {C : Contract W} {cap : W.Being → Prop}

def SureOrAlike (C : Contract W) (cap : W.Being → Prop) (f : C.Law → C.State → W.Being → ℝ) (F : Set C.Law) : Prop :=
  ∀ b, cap b → (∀ l ∈ F, ConductOnly C (f l) b) ∨ ∀ l ∈ F, ∀ l' ∈ F, ∀ s, f l s b = f l' s b

def Tied (R : C.Law → Prop) (S : Set C.Law) : Prop := ∀ a ∈ S, ∀ b ∈ S, R a → R b

theorem SureOrAlike.noOwnRisk {f : C.Law → C.State → W.Being → ℝ} {F : Set C.Law} (h : SureOrAlike C cap f F) {l l' : C.Law}
    (hl : l ∈ F) (hl' : l' ∈ F) : NoOwnRiskF C cap (kG C) (f l) (f l') := fun b hb => (h b hb).elim
  (fun h => .inr ⟨onFactorG_of_conduct (h l hl), onFactorG_of_conduct (h l' hl')⟩) fun h => .inl fun s => h l hl l' hl' s

theorem SureOrAlike.neg {F : Set C.Law} (h : SureOrAlike C cap C.suffering F) : SureOrAlike C cap (negS C) F := fun b hb =>
  (h b hb).imp (fun h l hl s s' e => congrArg Neg.neg (h l hl s s' e)) fun h l hl l' hl' s => congrArg Neg.neg (h l hl l' hl' s)

theorem sufferingTest_iff {S : Set C.Law} (hw : SureOrAlike C cap C.welfare S) (hs : SureOrAlike C cap C.suffering S) {l : C.Law}
    (hl : l ∈ S) : SufferingTest C (C.apgProfile cap) S l ↔ SufferingTest C id S l := by
  unfold SufferingTest ExcusedV
  refine forall₂_congr fun l' hl' => ?_
  have h1 := superiorF_iff (hs.neg.noOwnRisk hl' hl)
  have h2 := prefersF_iff (hw.noOwnRisk hl hl')
  have e1 : Contract.SuperiorP C (C.apgProfile cap (negS C l')) (C.apgProfile cap (negS C l)) ↔
      SuperiorF C cap (kG C) (negS C l') (negS C l) := by
    unfold SuperiorF Contract.SuperiorP PrefersF Contract.PrefersP
    simp only [valueF_eq_flat]; rfl
  have e2 : Contract.PrefersP C (C.apgProfile cap (C.welfare l)) (C.apgProfile cap (C.welfare l')) ↔
      PrefersF C cap (kG C) (C.welfare l) (C.welfare l') := prefersF_iff_flat.symm
  exact imp_congr (e1.trans h1) (e2.trans h2)

theorem order_eq_tied {S : Set C.Law} (hw : SureOrAlike C cap C.welfare S) (hs : SureOrAlike C cap C.suffering S)
    (hr : Tied (RightsTest C) S) (hr' : Tied (AlikeReading.RightsTestR C (C.apgProfile cap)) S) (compt : C.State → W.Being → Prop) (t : ℝ) :
    OrderOfDecision C (C.apgProfile cap) S compt t = OrderOfDecision C id S compt t := by
  unfold OrderOfDecision odTests
  exact undom_third_tied (fun l hl => sufferingTest_iff hw hs hl) hr' hr

theorem tied_of_uniform {S : Set C.Law}
    (h : ∀ l ∈ S, ∀ r x y, W.capable x r → W.capable y r → (C.holds l x r ↔ C.holds l y r))
    (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ) : Tied (AlikeReading.RightsTestR C A) S :=
  fun _ _ b hb _ r x y cx cy _ => h b hb r x y cx cy

theorem left_eq (hw : SureOrAlike C cap C.welfare C.feasible) : JG C cap = StepOrder.J C := Set.ext fun l => by
  show C.JustifiedAPG cap l ↔ C.Justified l
  rw [CoreAPGBridge.justifiedAPG_iff_justifiedF]
  exact ⟨fun hj => (justified_iff_justifiedF fun l' hl' => hw.noOwnRisk hl' hj.1).2 hj,
    fun hj => (justified_iff_justifiedF fun l' hl' => hw.noOwnRisk hl' hj.1).1 hj⟩

def NoNature (C : Contract W) (cap : W.Being → Prop) : Prop :=
  (∀ l ∈ C.feasible, C.NatureFree cap l) ∧ ∀ l, C.Justified l → SufferingNatureFree C cap l

theorem noNature_of_sep (h : C.Separating) : NoNature C cap :=
  ⟨fun l _ b _ s s' e => congrArg (C.welfare l · b) (h s s' e), fun l _ b _ s s' e => congrArg (C.suffering l · b) (h s s' e)⟩

theorem NoNature.sureOrAlike (h : NoNature C cap) :
    SureOrAlike C cap C.welfare C.feasible ∧ SureOrAlike C cap C.suffering {l | C.Justified l} :=
  ⟨fun b hb => .inl fun l hl s s' e => h.1 l hl b hb s s' (Contract.conduct_eq_of_bad e),
    fun b hb => .inl fun l hl s s' e => h.2 l hl b hb s s' (Contract.conduct_eq_of_bad e)⟩

theorem orderG_eq (hw : SureOrAlike C cap C.welfare C.feasible) (hs : SureOrAlike C cap C.suffering {l | C.Justified l})
    (hr : NoNature C cap ∨ Tied (RightsTest C) {l | C.Justified l} ∧
      Tied (AlikeReading.RightsTestR C (C.apgProfile cap)) {l | C.Justified l})
    (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law) (t : ℝ) :
    orderG C cap compt lift t = OrderOfDecision C id (StepOrder.J C) compt t := by
  rcases hr with h | ⟨h1, h2⟩
  · exact orderG_eq_of_natureFree h.1 h.2 compt lift t
  · show OrderOfDecision C (C.apgProfile cap) (JG C cap) compt t = _
    rw [left_eq hw]
    exact order_eq_tied (S := StepOrder.J C) (fun b hb => (hw b hb).imp (fun h l (hl : C.Justified l) => h l hl.1)
      fun h l (hl : C.Justified l) l' (hl' : C.Justified l') => h l hl.1 l' hl'.1) hs h1 h2 compt t

theorem orderG_eq_of_old (h : NoNature C cap) (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law) (t : ℝ) :
    orderG C cap compt lift t = OrderOfDecision C id (StepOrder.J C) compt t :=
  orderG_eq h.sureOrAlike.1 h.sureOrAlike.2 (.inl h) compt lift t

theorem orderG_eq_of_uniform (hw : SureOrAlike C cap C.welfare C.feasible) (hs : SureOrAlike C cap C.suffering {l | C.Justified l})
    (h : ∀ l, C.Justified l → ∀ r x y, W.capable x r → W.capable y r → (C.holds l x r ↔ C.holds l y r))
    (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law) (t : ℝ) :
    orderG C cap compt lift t = OrderOfDecision C id (StepOrder.J C) compt t :=
  orderG_eq hw hs (.inr ⟨tied_of_uniform (S := {l | C.Justified l}) h id, tied_of_uniform (S := {l | C.Justified l}) h _⟩) compt lift t

open Lex.Checks.TwoOffices (world)
open AlikeReading (mkQ q4 conductPart_mk4 mk4)

def ill (l : Bool) (s : Fin 4) (b : Fin 5) : ℝ := if b = 0 then (if s = 1 ∨ s = 3 then 4 else 0) else if b = 1 ∧ l = true then 1 else 0

theorem ill_nonneg (l : Bool) (s : Fin 4) (b : Fin 5) : 0 ≤ ill l s b := by unfold ill; split_ifs <;> norm_num

noncomputable abbrev sick : Contract world := mk4 ill ill_nonneg fun _ _ => True

theorem sick_sureOrAlike (F : Set Bool) : SureOrAlike sick (fun _ => True) sick.welfare F ∧
    SureOrAlike sick (fun _ => True) sick.suffering F := by
  have h : ∀ b : Fin 5, (∀ (l : Bool) (s s' : Fin 4), ill l s b = ill l s' b) ∨ ∀ (l l' : Bool) (s : Fin 4), ill l s b = ill l' s b := by
    intro b
    by_cases hb : b = 0
    · right; intro l l' s; unfold ill; rw [ite_eq_left hb, ite_eq_left hb]
    · left; intro l s s'; unfold ill; rw [ite_eq_right hb, ite_eq_right hb]
  refine ⟨fun b _ => (h b).imp (fun h l _ s s' _ => ?_) fun h l _ l' _ s => ?_,
    fun b _ => (h b).imp (fun h l _ s s' _ => h l s s') fun h l _ l' _ s => h l l' s⟩
  · exact congrArg (fun x : ℝ => 0 - x) (h l s s')
  · exact congrArg (fun x : ℝ => 0 - x) (h l l' s)

example (compt : Fin 4 → Fin 5 → Prop) (lift : Bool → Fin 5 → (world).Liberty → Bool) (t : ℝ) :
    orderG sick (fun _ => True) compt lift t = OrderOfDecision sick id (StepOrder.J sick) compt t :=
  orderG_eq_of_uniform (sick_sureOrAlike _).1 (sick_sureOrAlike _).2 (fun _ _ _ _ _ _ _ => Iff.rfl) compt lift t

theorem sick_not_old : ¬ NoNature sick fun _ => True := fun h => by
  have h1 := h.1 false (Set.mem_univ _) (0 : Fin 5) trivial (0 : Fin 4) (1 : Fin 4) ((AlikeReading.conduct_mkQ (s₁ := 0) (s₂ := 2) (ht := rfl) (hf := rfl) (0 : Fin 4) 1).2 rfl).symm
  have h2 : (0 : ℝ) - ill false 0 0 = 0 - ill false 1 0 := h1
  simp [ill] at h2

def pain (_ : Fin 3) (s : Fin 4) (b : Fin 5) : ℝ := if b = 0 ∧ (s = 0 ∨ s = 1) ∨ b = 1 ∧ (s = 0 ∨ s = 2) then 4 else 0

theorem pain_nonneg (l : Fin 3) (s : Fin 4) (b : Fin 5) : 0 ≤ pain l s b := by unfold pain; split_ifs <;> norm_num

def H (l : Fin 3) (b : Fin 5) : Prop := (l = 1 → b ≠ 1) ∧ (l = 2 → b ≠ 0)

noncomputable abbrev tri : Contract world :=
  mkQ (fun _ => 1) (fun _ => one_pos) q4 0 2 rfl rfl (Fin 3) pain pain_nonneg H

theorem tri_apg (l : Fin 3) (s : Fin 4) (b : Fin 5) : tri.apgProfile (fun _ => True) (tri.welfare l) s b =
    if b = 0 ∧ q4 s = true then -4 else if b = 1 then -2 else 0 := by
  unfold Contract.apgProfile
  rw [ite_eq_left trivial]
  refine (conductPart_mk4 (loss := fun _ _ _ => 0) (h0 := fun _ _ _ => le_rfl) (H := fun _ _ => True)
    (tri.welfare l) s b).trans ?_
  show (if q4 s then ((0 - pain l 0 b) + (0 - pain l 1 b)) / 2 else ((0 - pain l 2 b) + (0 - pain l 3 b)) / 2) = _
  fin_cases s <;> fin_cases b <;> simp [pain, q4] <;> norm_num

open Classical in
theorem tri_not_alike {l : Fin 3} {b b' : Fin 5} (h : AlikeReading.AlikeAt tri (tri.apgProfile fun _ => True) l b b') :
    (b = 1 → b' = 1) ∧ (b' = 1 → b = 1) := by
  have key : ∀ {x y : Fin 5}, AlikeReading.AlikeAt tri (tri.apgProfile fun _ => True) l x y → ∀ c : Fin 5,
      @Equiv.swap (Fin 5) (fun _ _ => Classical.propDecidable _) x y c = 1 → c = 1 := by
    rintro x y ⟨-, -, l', -, m, hm⟩ c hc
    obtain ⟨s', -, hs⟩ : ∃ s' ∈ tri.states, 0 < m.γ (0 : Fin 4) s' := by
      by_contra hn
      push Not at hn
      have h1 := m.left (0 : Fin 4)
      have h2 : (0 : ℝ) < tri.prob (0 : Fin 4) := tri.prob_pos _
      exact absurd (Finset.sum_nonpos hn) (not_le.2 (h1 ▸ h2))
    have e : tri.apgProfile (fun _ => True) (tri.welfare l') s' c = tri.apgProfile (fun _ => True) (tri.welfare l) (0 : Fin 4)
        (@Equiv.swap (Fin 5) (fun _ _ => Classical.propDecidable _) x y c) := congrArg (·.2.1) (hm.obs _ s' hs c)
    rw [hc, tri_apg, tri_apg] at e
    revert e
    split_ifs <;> simp_all
  exact ⟨fun e => key h b' ((@Equiv.swap_apply_right (Fin 5) (fun _ _ => Classical.propDecidable _) b b').trans e),
    fun e => key h b ((@Equiv.swap_apply_left (Fin 5) (fun _ _ => Classical.propDecidable _) b b').trans e)⟩

open Classical in
theorem tri_alike : AlikeV tri (0 : Fin 5) (1 : Fin 5) :=
  alikeV_of_swapOf (C := tri) rfl
    { act := Equiv.swap 1 2
      τ := Equiv.swap 1 2
      prob_τ := fun _ => rfl
      capable_σ := fun _ => Iff.rfl
      feasible_act := fun _ => Iff.rfl
      welfare_act := fun l s c => by
        show 0 - pain l _ c = 0 - pain l s _
        fin_cases s <;> fin_cases c <;> simp [pain, Equiv.swap_apply_def]
      suffering_act := fun l s c => by
        show pain l _ c = pain l s _
        fin_cases s <;> fin_cases c <;> simp [pain, Equiv.swap_apply_def]
      holds_act := fun l c _ => by
        show H _ c ↔ H l _
        fin_cases l <;> fin_cases c <;> simp [H, Equiv.swap_apply_def]
      power_act := fun _ _ _ _ => rfl }

theorem rights_needed (compt : Fin 4 → Fin 5 → Prop) (t : ℝ) :
    (SureOrAlike tri (fun _ => True) tri.welfare Set.univ ∧ SureOrAlike tri (fun _ => True) tri.suffering Set.univ) ∧
      (1 : Fin 3) ∈ OrderOfDecision tri (tri.apgProfile fun _ => True) Set.univ compt t ∧
      (1 : Fin 3) ∉ OrderOfDecision tri id Set.univ compt t := by
  have hS : ∀ (A) (l : Fin 3), SufferingTest tri A Set.univ l := fun A l =>
    OrderOnSplits.sufferingTest_of_negS_eq tri A fun _ _ => rfl
  have hF : ∀ l : Fin 3, FreedomTest tri compt l := fun l => freedomTest_of_free tri fun _ _ => trivial
  have hQ : ∀ l l' : Fin 3, Floor tri t l → Floor tri t l' := fun _ _ h => h
  have r1 : AlikeReading.RightsTestR tri (tri.apgProfile fun _ => True) (1 : Fin 3) := fun r b b' _ _ hal => by
    have k := tri_not_alike hal
    show H 1 b ↔ H 1 b'
    have e : ∀ x : Fin 5, H 1 x ↔ x ≠ 1 := fun x => by simp [H]
    rw [e, e]
    exact ⟨fun h h' => h (k.2 h'), fun h h' => h (k.1 h')⟩
  have n1 : ¬ RightsTest tri (1 : Fin 3) := not_rightsTest_of_alike tri (r := ()) (AlikeReading.AlikeR.alikeAt tri_alike (Set.mem_univ _))
    trivial trivial (show H 1 0 by simp [H]) (show ¬ H 1 1 by simp [H])
  refine ⟨⟨fun b _ => .inr fun _ _ _ _ _ => rfl, fun b _ => .inr fun _ _ _ _ _ => rfl⟩, ⟨Set.mem_univ _, fun b _ hd => ?_⟩, fun h => ?_⟩
  · obtain ⟨-, P, hP, hPb, hP1⟩ := hd
    simp only [odTests, List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl
    · exact hP1 (hS _ _)
    · exact hP1 (hF _)
    · exact hP1 r1
    · exact hP1 (hQ _ _ hPb)
  · have r0 : RightsTest tri (0 : Fin 3) := fun _ b b' _ _ _ =>
      iff_of_true (show H 0 b by simp [H]) (show H 0 b' by simp [H])
    refine h.2 0 (Set.mem_univ _) ⟨fun P hP k => ?_, AlikeReading.RightsTestR tri id, by simp [odTests], r0, n1⟩
    simp only [odTests, List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl
    · exact hS _ _
    · exact hF _
    · exact r0
    · exact hQ _ _ k

end Lex.BareOrderBridge

#print axioms Lex.BareOrderBridge.sufferingTest_iff
#print axioms Lex.BareOrderBridge.order_eq_tied
#print axioms Lex.BareOrderBridge.tied_of_uniform
#print axioms Lex.BareOrderBridge.left_eq
#print axioms Lex.BareOrderBridge.orderG_eq
#print axioms Lex.BareOrderBridge.orderG_eq_of_old
#print axioms Lex.BareOrderBridge.orderG_eq_of_uniform
#print axioms Lex.BareOrderBridge.sick_sureOrAlike
#print axioms Lex.BareOrderBridge.sick_not_old
#print axioms Lex.BareOrderBridge.rights_needed
#print axioms Lex.BareOrderBridge.noNature_of_sep
