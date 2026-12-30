import Lex.DisclosureBar

open Filter

namespace Lex.BareDisclosure

open Contract WithheldPower DisclosureBar

variable {W : World} {C : Contract W} {lB lD : C.Law} {a d : W.Being} {x : W.Liberty} {O : Finset W.Being}
  {compt : C.State → W.Being → Prop} {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ} {t : ℝ}

theorem change_eq (hne : a ≠ d) (ha : a ∉ O) (hd : d ∉ O) {l l' : C.Law}
    (he : ∀ c, c ≠ a → c ≠ d → c ∉ O → ∀ s, C.welfare l' s c = C.welfare l s c) :
    ∀ᶠ T in atTop, GroupLift.change C T l l' =
      ∑ c ∈ O, C.chance c * gain C l l' c + C.chance a * gain C l l' a + C.chance d * gain C l l' d := by
  classical
  filter_upwards [eventually_ge_atTop (W.gen a), eventually_ge_atTop (W.gen d),
    (Filter.eventually_all_finset O).2 fun c _ => eventually_ge_atTop (W.gen c)] with T hTa hTd hO
  have hsub : insert a (insert d O) ⊆ W.upto T := by
    intro c hc
    rcases Finset.mem_insert.1 hc with rfl | hc
    · exact W.mem_upto.2 hTa
    rcases Finset.mem_insert.1 hc with rfl | hc
    · exact W.mem_upto.2 hTd
    · exact W.mem_upto.2 (hO c hc)
  have e : GroupLift.change C T l l' = ∑ c ∈ W.upto T, C.chance c * gain C l l' c := by
    unfold GroupLift.change gain Contract.expWelfare
    rw [Contract.value_by_being, Contract.value_by_being, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun c _ => by simp only [id]; ring
  rw [e, ← Finset.sum_subset hsub fun c _ hc => ?_, Finset.sum_insert, Finset.sum_insert hd]
  · ring
  · simp [hne, ha]
  · simp only [Finset.mem_insert, not_or] at hc
    have : gain C l l' c = 0 := by
      unfold gain Contract.expWelfare
      simp only [he c hc.1 hc.2.1 hc.2.2, sub_self]
    rw [this, mul_zero]

theorem passes_iff (hx : ¬ C.free lB a x) (honly : ∀ c y, ¬ C.free lB c y → c = a ∧ y = x) (hne : a ≠ d)
    (ha : a ∉ O) (hd : d ∉ O) (he : ∀ l ∈ C.feasible, ExactLift C lB a x l →
      ∀ c, c ≠ a → c ≠ d → c ∉ O → ∀ s, C.welfare l s c = C.welfare lB s c) :
    FreedomTest C compt lB ↔ ∀ l ∈ C.feasible, ExactLift C lB a x l →
      ∑ c ∈ O, C.chance c * gain C lB l c + C.chance a * holderValue C compt lB l a < C.chance d * -gain C lB l d := by
  have key : ∀ l ∈ C.feasible, ExactLift C lB a x l →
      ((∀ᶠ T in atTop, GroupLift.change C T lB l + C.chance a * GroupLift.aside C compt lB l a < 0) ↔
        ∑ c ∈ O, C.chance c * gain C lB l c + C.chance a * holderValue C compt lB l a < C.chance d * -gain C lB l d) := by
    intro l hl hel
    have hc := change_eq hne ha hd (he l hl hel)
    rw [holderValue_eq]
    constructor
    · intro H
      obtain ⟨T, h1, h2⟩ := (H.and hc).exists
      rw [h2] at h1; nlinarith
    · intro H
      filter_upwards [hc] with T h2
      rw [h2]; nlinarith
  rw [GroupLift.freedomTest_iff]
  constructor
  · exact fun H l hl hel => (key l hl hel).1 (H a x hx l hl hel)
  · intro H b y hy l hl hel
    obtain ⟨rfl, rfl⟩ := honly b y hy
    exact (key l hl hel).2 (H l hl hel)

theorem verdict_of_fails (hfree : ∀ c y, C.free lD c y) (hR : RightsTestR C A lB ↔ RightsTestR C A lD)
    (hF : ¬ FreedomTest C compt lB) :
    lD ∈ OrderOfDecision C A {lB, lD} compt t ∧
      (lB ∈ OrderOfDecision C A {lB, lD} compt t ↔
        (SparesMore C A lB lD ∧ ¬ PrefersP C (A (C.welfare lD)) (A (C.welfare lB))) ∨
          (Floor C t lB ∧ ¬ Floor C t lD)) := by
  have hFD : FreedomTest C compt lD := freedomTest_of_free C hfree
  refine ⟨mem_od_pair_four'.2 (Or.inl (Or.inr (Or.inl ⟨hFD, hF⟩))), ?_⟩
  have hD : ¬ SufferingTest C A {lB, lD} lD ↔
      SparesMore C A lB lD ∧ ¬ PrefersP C (A (C.welfare lD)) (A (C.welfare lB)) := by
    rw [Set.pair_comm lB lD, suffering_pair, Classical.not_imp]; rfl
  rw [mem_od_pair_four, ← hD]
  constructor
  · rintro ((h1 | h1 | h1 | h1) | h1)
    · exact Or.inl h1.2
    · exact absurd h1.1 hF
    · exact absurd (hR.1 h1.1) h1.2
    · exact Or.inr h1
    · exact absurd (h1.2.1 hFD) hF
  · rintro (h1 | h1)
    · refine Or.inl (Or.inl ⟨?_, h1⟩)
      rw [suffering_pair]
      exact fun h' => absurd h' (hD.1 h1).1.not_symm
    · exact Or.inl (Or.inr (Or.inr (Or.inr h1)))

theorem verdict_of_passes (hx : ¬ C.free lB a x) (hfree : ∀ c y, C.free lD c y)
    (hR : RightsTestR C A lB ↔ RightsTestR C A lD) (hF : FreedomTest C compt lB) (hs : Split C A lB lD) :
    (OrderOfDecision C A {lB, lD} compt t = {lB} ↔
      (SparesMore C A lB lD ∧ (Floor C t lD → Floor C t lB)) ∨
        (¬ SparesMore C A lB lD ∧ ¬ SparesMore C A lD lB ∧ Floor C t lB ∧ ¬ Floor C t lD)) ∧
    (OrderOfDecision C A {lB, lD} compt t = {lD} ↔
      (SparesMore C A lD lB ∧ (Floor C t lB → Floor C t lD)) ∨
        (¬ SparesMore C A lB lD ∧ ¬ SparesMore C A lD lB ∧ Floor C t lD ∧ ¬ Floor C t lB)) ∧
    (OrderOfDecision C A {lB, lD} compt t = {lB, lD} ↔
      (SparesMore C A lB lD ∧ Floor C t lD ∧ ¬ Floor C t lB) ∨ (SparesMore C A lD lB ∧ Floor C t lB ∧ ¬ Floor C t lD) ∨
        (¬ SparesMore C A lB lD ∧ ¬ SparesMore C A lD lB ∧ (Floor C t lB ↔ Floor C t lD))) :=
  verdict (fun e => hx (by rw [e]; exact hfree a x)) (iff_of_true hF (freedomTest_of_free C hfree)) hR hs

open DisclosureBar.Example Lex.Checks.TwoOffices

variable {B H g v : ℝ}

theorem model_iff {compt : (cD B H g v).State → world.Being → Prop} (hc : ∀ s, compt s (0 : Fin 5)) :
    (∀ l ∈ (cD B H g v).feasible, ExactLift (cD B H g v) false (0 : Fin 5) () l →
      ∑ c ∈ ({(2 : Fin 5)} : Finset (Fin 5)), (cD B H g v).chance c * gain (cD B H g v) false l c +
        (cD B H g v).chance (0 : Fin 5) * holderValue (cD B H g v) compt false l (0 : Fin 5) <
          (cD B H g v).chance (1 : Fin 5) * -gain (cD B H g v) false l (1 : Fin 5)) ↔ 3 * (max g 0 + v) < H := by
  rw [← DisclosureBar.Example.passes_iff (B := B) hc]
  have b0 := bar (B := B) (H := H) (g := g) (v := v)
  refine (passes_iff b0.barred b0.only b0.ne b0.discloser b0.subject fun l _ hl => ?_).symm
  have : l = true := by
    cases l
    · exact absurd hl.frees b0.barred
    · rfl
  subst this; exact b0.elsewhere

example {compt : (cD 0 1 0 1).State → world.Being → Prop} (hc : ∀ s, compt s (0 : Fin 5)) (t : ℝ) :
    false ∈ OrderOfDecision (cD 0 1 0 1) id {false, true} compt t :=
  (verdict_of_fails (t := t) bar.free_all (bar.rights_tieR tied) fun h => by
    have := (DisclosureBar.Example.passes_iff hc).1 h; norm_num at this).2.2
    (Or.inl ⟨spares one_pos, not_all_prefer one_pos le_rfl zero_le_one⟩)

end Lex.BareDisclosure
