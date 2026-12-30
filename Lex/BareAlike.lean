import Lex.AlikeAtLaw
import Lex.SettledFamilies
import Lex.SmallTable

namespace Lex.BareAlike

open Finset Filter Contract

variable {W : World} {C : Contract W}

theorem same_answer_iff {l l' : C.Law} :
    (∀ alike : W.Being → W.Being → Prop, EqualRightsAmong C alike l ↔ EqualRightsAmong C alike l') ↔
      ∀ b b', (∀ r, W.capable b r → W.capable b' r → (C.holds l b r ↔ C.holds l b' r)) ↔
        ∀ r, W.capable b r → W.capable b' r → (C.holds l' b r ↔ C.holds l' b' r) := by
  have pair : ∀ (k : C.Law) (b b' : W.Being), EqualRightsAmong C (fun x y => x = b ∧ y = b') k ↔
      ∀ r, W.capable b r → W.capable b' r → (C.holds k b r ↔ C.holds k b' r) := fun k b b' =>
    ⟨fun h r hb hb' => h r b b' hb hb' ⟨rfl, rfl⟩, fun h r x y hx hy hxy => by
      obtain ⟨rfl, rfl⟩ := hxy; exact h r hx hy⟩
  constructor
  · intro H b b'
    rw [← pair, ← pair]; exact H _
  · intro H alike
    exact ⟨fun h r b b' hb hb' ha => (H b b').1 (fun q hq hq' => h q b b' hq hq' ha) r hb hb',
      fun h r b b' hb hb' ha => (H b b').2 (fun q hq hq' => h q b b' hq hq' ha) r hb hb'⟩

theorem same_answer {l l' : C.Law} (h : ∀ b r, W.capable b r → (C.holds l b r ↔ C.holds l' b r))
    (alike : W.Being → W.Being → Prop) : EqualRightsAmong C alike l ↔ EqualRightsAmong C alike l' :=
  same_answer_iff.2 (fun b b' => forall_congr' fun r => forall_congr' fun hb => forall_congr' fun hb' => by
    rw [h b r hb, h b' r hb']) alike

theorem tie_pair_same {I : Institutions C} {t : ℝ} {l l' : C.Law} (hJ : {k | C.Justified k} = {l, l'})
    (h0 : VeiledProtects C l ↔ VeiledProtects C l')
    (h1 : WeighedFreedomStrict C I.competent I.lift l ↔ WeighedFreedomStrict C I.competent I.lift l')
    (h2 : CheckedC C I.holder I.toControl l ↔ CheckedC C I.holder I.toControl l')
    (h3 : ∀ b r, W.capable b r → (C.holds l b r ↔ C.holds l' b r))
    (h4 : Floor C t l ↔ Floor C t l') : C.Cascade I t = {l, l'} :=
  SettledFamilies.tie_pair hJ h0 h1 h2 (same_answer h3 _) h4

theorem cascade_eq_of_same {I : Institutions C} {t : ℝ}
    (h0 : ∀ l l', C.Justified l → C.Justified l' → (VeiledProtects C l ↔ VeiledProtects C l'))
    (h1 : ∀ l l', C.Justified l → C.Justified l' →
      (WeighedFreedomStrict C I.competent I.lift l ↔ WeighedFreedomStrict C I.competent I.lift l'))
    (h2 : ∀ l l', C.Justified l → C.Justified l' →
      (CheckedC C I.holder I.toControl l ↔ CheckedC C I.holder I.toControl l'))
    (h3 : ∀ l l', C.Justified l → C.Justified l' → ∀ b r, W.capable b r → (C.holds l b r ↔ C.holds l' b r))
    (h4 : ∀ l l', C.Justified l → C.Justified l' → (Floor C t l ↔ Floor C t l')) :
    C.Cascade I t = {l | C.Justified l} :=
  SettledFamilies.cascade_eq_of_alike h0 h1 h2 (fun l l' hl hl' => same_answer (h3 l l' hl hl') _) h4

theorem mem_cascade_same {I : Institutions C} {t : ℝ} {l l' : C.Law} (hJ : C.Justified l ↔ C.Justified l')
    (h0 : VeiledProtects C l ↔ VeiledProtects C l')
    (h1 : WeighedFreedomStrict C I.competent I.lift l ↔ WeighedFreedomStrict C I.competent I.lift l')
    (h2 : CheckedC C I.holder I.toControl l ↔ CheckedC C I.holder I.toControl l')
    (h3 : ∀ b r, W.capable b r → (C.holds l b r ↔ C.holds l' b r))
    (h4 : Floor C t l ↔ Floor C t l') : l ∈ C.Cascade I t ↔ l' ∈ C.Cascade I t :=
  SettledFamilies.mem_cascade_congr hJ h0 h1 h2 (same_answer h3 _) h4

theorem all_kept {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ} {S : Set C.Law}
    {compt : C.State → W.Being → Prop} {t : ℝ}
    (hs : ∀ a ∈ S, ∀ b ∈ S, (SufferingTest C A S a ↔ SufferingTest C A S b))
    (hf : ∀ a ∈ S, ∀ b ∈ S, (FreedomTest C compt a ↔ FreedomTest C compt b))
    (hr : ∀ a ∈ S, ∀ r x y, W.capable x r → W.capable y r → (C.holds a x r ↔ C.holds a y r))
    (hfl : ∀ a ∈ S, ∀ b ∈ S, (Floor C t a ↔ Floor C t b)) : OrderOfDecision C A S compt t = S := by
  refine Set.Subset.antisymm (fun a ha => ha.1) fun a ha => ⟨ha, fun b hb hd => ?_⟩
  have pass : ∀ l ∈ S, RightsTestR C A l := fun l hl => AlikeReading.rightsTestR_of_same_holds (hr l hl)
  obtain ⟨-, P, hP, h1, h2⟩ := hd
  simp only [odTests, List.mem_cons, List.mem_nil_iff, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl
  · exact h2 ((hs a ha b hb).2 h1)
  · exact h2 ((hf a ha b hb).2 h1)
  · exact h2 (pass a ha)
  · exact h2 ((hfl a ha b hb).2 h1)

open Classical in
theorem alikeAt_symm {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ} {l : C.Law} {x y : W.Being}
    (h : AlikeAt C A l x y) : AlikeAt C A l y x := by
  obtain ⟨h1, h2, k, hk, hm⟩ := h
  refine ⟨h1.symm, fun r => (h2 r).symm, k, hk, ?_⟩
  unfold AlikeReading.CounterpartO at hm ⊢
  rwa [Equiv.swap_comm]

theorem rightsTest_iff {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ} {l : C.Law} : RightsTestR C A l ↔
    ∀ r x y, W.capable x r → W.capable y r → C.holds l x r → ¬ C.holds l y r → ¬ AlikeAt C A l x y := by
  constructor
  · exact fun h r x y hx hy h1 h2 hal => h2 ((h r x y hx hy hal).1 h1)
  · refine fun h r x y hx hy hal => ⟨fun h1 => ?_, fun h1 => ?_⟩
    · by_contra h2; exact h r x y hx hy h1 h2 hal
    · by_contra h2; exact h r y x hy hx h1 h2 (alikeAt_symm hal)

open Classical in

theorem rightsTest_iff_grounds {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ} {l : C.Law} :
    RightsTestR C A l ↔ ∀ r x y, W.capable x r → W.capable y r → C.holds l x r → ¬ C.holds l y r →
      C.chance x ≠ C.chance y ∨ (∃ q, ¬ (W.capable x q ↔ W.capable y q)) ∨ ∀ k ∈ C.feasible,
        ¬ AlikeReading.CounterpartO (fun l s c => (AlikeReading.obsE C l s c, AlikeReading.obsJ C A l s c)) x y l k := by
  rw [rightsTest_iff]
  refine forall_congr' fun r => forall_congr' fun x => forall_congr' fun y => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun _ => ?_
  constructor
  · intro h
    by_contra hn
    push Not at hn
    obtain ⟨h1, h2, k, hk, hm⟩ := hn
    exact h ⟨h1, h2, k, hk, hm⟩
  · rintro (h | ⟨q, h⟩ | h) ⟨h1, h2, k, hk, hm⟩
    exacts [h h1, h (h2 q), h k hk hm]

open Classical in

theorem unlike_of_fares {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ} {l : C.Law} {x y : W.Being}
    (h : ∀ k ∈ C.feasible, C.expWelfare k y ≠ C.expWelfare l x) : ¬ AlikeAt C A l x y := by
  rintro ⟨-, -, k, hk, m, hm⟩
  refine h k hk ?_
  have := m.sum_eq (f := fun s => C.welfare l s x) (g := fun s => C.welfare k s y) fun s s' p => by
    have := congrArg (·.1.1.1) (hm.obs s s' p y)
    simpa only [AlikeReading.obsE, Equiv.swap_apply_right] using this
  exact this

theorem parts_idle_iff {l : C.Law} : (∀ alike : W.Being → W.Being → Prop, (∀ x y, alike x y → C.chance x = C.chance y ∧
      ∀ q, W.capable x q ↔ W.capable y q) → EqualRightsAmong C alike l) ↔
    ∀ r x y, W.capable x r → W.capable y r → C.chance x = C.chance y → (∀ q, W.capable x q ↔ W.capable y q) →
      (C.holds l x r ↔ C.holds l y r) :=
  ⟨fun h r x y hx hy hc hq => h (fun x y => C.chance x = C.chance y ∧ ∀ q, W.capable x q ↔ W.capable y q)
    (fun _ _ => id) r x y hx hy ⟨hc, hq⟩, fun h _ ha r x y hx hy hal => h r x y hx hy (ha x y hal).1 (ha x y hal).2⟩

theorem wider_fails {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ} {l : C.Law} {alike : W.Being → W.Being → Prop}
    (h : ∀ x y, AlikeAt C A l x y → alike x y) (hf : ¬ RightsTestR C A l) : ¬ EqualRightsAmong C alike l :=
  fun hp => hf fun r x y hx hy hal => hp r x y hx hy (h x y hal)

open Classical in

theorem share_rejects {l h : C.Law} {b b' : W.Being} (hc : C.chance b = C.chance b') (hh : h ∈ C.feasible)
    (τ : C.State ≃ C.State) (hτ : ∀ s, C.prob (τ s) = C.prob s)
    (hs : ∀ s c, (C.welfare l s c + C.welfare l (τ s) (Equiv.swap b b' c)) / 2 ≤ C.welfare h s c)
    (hne : ∃ s c, C.welfare l s c ≠ C.welfare l (τ s) (Equiv.swap b b' c)) : ¬ C.Justified l := by
  intro hj
  refine hj.2 h hh ?_
  have hv : ∀ T, max (W.gen b) (W.gen b') ≤ T → ∀ φ : ℝ → ℝ,
      valueP C T φ (fun s c => C.welfare l (τ s) (Equiv.swap b b' c)) = valueP C T φ (C.welfare l) := fun T hT φ => by
    unfold valueP
    refine Finset.sum_equiv τ (fun s => iff_of_true (C.mem_states _) (C.mem_states _)) fun s _ => ?_
    refine Finset.sum_equiv (Equiv.swap b b') (fun c => EqualRights.swap_mem_upto (le_of_max_le_left hT)
      (le_of_max_le_right hT) c) fun c _ => ?_
    rw [hτ, EqualRights.chance_swap hc]
  have hsup : SuperiorP C (fun s c => (C.welfare l s c + C.welfare l (τ s) (Equiv.swap b b' c)) / 2) (C.welfare l) :=
    AlikeAtLaw.superiorP_mean hv (fun _ _ => rfl) hne
  have mono : ∀ T φ, Chooser φ → valueP C T φ (fun s c =>
      (C.welfare l s c + C.welfare l (τ s) (Equiv.swap b b' c)) / 2) ≤ valueP C T φ (C.welfare h) := fun T φ hφ => by
    unfold valueP
    exact Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun c _ =>
      mul_le_mul_of_nonneg_left (hφ.1 (hs s c)) (weight_pos s c).le
  obtain ⟨h1, φ, hφ, h2⟩ := hsup
  exact ⟨h1.mono fun T hT ψ hψ => (hT ψ hψ).trans (mono T ψ hψ), φ, hφ, h2.mono fun T hT => hT.trans_le (mono T φ hφ)⟩

open Classical in

theorem unequal_rejected {l h : C.Law} {b b' : W.Being} (hc : C.chance b = C.chance b') (hh : h ∈ C.feasible)
    (τ : C.State ≃ C.State) (hτ : ∀ s, C.prob (τ s) = C.prob s)
    (hs : ∀ s c, (C.welfare l s c + C.welfare l (τ s) (Equiv.swap b b' c)) / 2 ≤ C.welfare h s c)
    (hne : C.expWelfare l b ≠ C.expWelfare l b') : ¬ C.Justified l := by
  refine share_rejects hc hh τ hτ hs ?_
  by_contra hall
  push Not at hall
  refine hne ?_
  unfold Contract.expWelfare
  refine Finset.sum_equiv τ (fun s => iff_of_true (C.mem_states _) (C.mem_states _)) fun s _ => ?_
  rw [hτ, hall s b, Equiv.swap_apply_left]

open Classical in

theorem rights_equal {alike : W.Being → W.Being → Prop} (hsym : ∀ x y, alike x y → alike y x) {l : C.Law}
    (hj : C.Justified l)
    (hp : ∀ r b b', W.capable b r → W.capable b' r → alike b b' → C.holds l b r → ¬ C.holds l b' r →
      (∃ l' ∈ C.feasible, C.ParetoBetter l' l) ∨ (C.chance b = C.chance b' ∧ C.expWelfare l b ≠ C.expWelfare l b' ∧
        ∃ h ∈ C.feasible, ∃ τ : C.State ≃ C.State, (∀ s, C.prob (τ s) = C.prob s) ∧
          ∀ s c, (C.welfare l s c + C.welfare l (τ s) (Equiv.swap b b' c)) / 2 ≤ C.welfare h s c)) :
    EqualRightsAmong C alike l := by
  have one : ∀ r b b', W.capable b r → W.capable b' r → alike b b' → C.holds l b r → C.holds l b' r := by
    intro r b b' hb hb' ha h1
    by_contra h2
    rcases hp r b b' hb hb' ha h1 h2 with ⟨l', hl', hP⟩ | ⟨hc, hne, h, hh, τ, hτ, hs⟩
    · exact hj.2 l' hl' (superior_of_paretoBetter hP)
    · exact unequal_rejected hc hh τ hτ hs hne hj
  exact fun r b b' hb hb' ha => ⟨one r b b' hb hb' ha, one r b' b hb' hb (hsym b b' ha)⟩

open Classical in

theorem rights_of_premiseAmong {alike : W.Being → W.Being → Prop} (hp : EqualRights.PremiseAmong C alike) {l : C.Law}
    (hl : l ∈ C.feasible) (r : W.Right) (b b' : W.Being) (hb : W.capable b r) (hb' : W.capable b' r) (ha : alike b b')
    (h1 : C.holds l b r) (h2 : ¬ C.holds l b' r) :
    (∃ l' ∈ C.feasible, C.ParetoBetter l' l) ∨ (C.chance b = C.chance b' ∧ C.expWelfare l b ≠ C.expWelfare l b' ∧
      ∃ h ∈ C.feasible, ∃ τ : C.State ≃ C.State, (∀ s, C.prob (τ s) = C.prob s) ∧
        ∀ s c, (C.welfare l s c + C.welfare l (τ s) (Equiv.swap b b' c)) / 2 ≤ C.welfare h s c) := by
  rcases hp.each r with hn | hf
  · obtain ⟨l', hl', h3, h4, s, h5⟩ := hn.grant l hl b' hb' h2
    refine Or.inl ⟨l', hl', fun s c => ?_, s, b', h5⟩
    by_cases hc : c = b'
    · rw [hc]; exact h4 s
    · exact h3 s c hc
  · obtain ⟨hi, hd⟩ := hf b b' hb hb' ha
    obtain ⟨m, -, ⟨τ, hτ, hw⟩, h, hh, hs⟩ := hi.mirror l hl
    refine Or.inr ⟨hi.chance_eq, hd l hl (by tauto), h, hh, τ.symm, fun s => ?_, fun s c => ?_⟩
    · have := hτ (τ.symm s); rw [Equiv.apply_symm_apply] at this; exact this.symm
    · have := hw (τ.symm s) (Equiv.swap b b' c)
      rw [Equiv.apply_symm_apply, show Equiv.swap b b' (Equiv.swap b b' c) = c from Equiv.swap_apply_self b b' c] at this
      rw [hs s c, this]

section Numbers

open SmallTable

def pay (l : Fin 3) (_ : Fin 3) (b : Fin 5) : ℝ :=
  if l = 0 then (if b = 2 then 5 else if b = 3 then 1 else 3) else if l = 1 then 3 else (if b = 2 ∨ b = 3 then 0 else 3)

example : ¬ (mk pay).Justified 0 ∧ ¬ EqualRights.Interchangeable (mk pay) (2 : Fin 5) (3 : Fin 5) := by
  classical
  constructor
  · refine unequal_rejected (h := (1 : Fin 3)) (b := (2 : Fin 5)) (b' := (3 : Fin 5)) rfl trivial (Equiv.refl _)
      (fun _ => rfl) (fun s c => ?_) ?_
    · rw [@Equiv.swap_apply_def _ (fun a b => Classical.propDecidable (a = b))]
      split_ifs with h1 h2
      · show (pay 0 s c + pay 0 s (3 : Fin 5)) / 2 ≤ pay 1 s c
        rw [h1]; norm_num [pay]
      · show (pay 0 s c + pay 0 s (2 : Fin 5)) / 2 ≤ pay 1 s c
        rw [h2]; norm_num [pay]
      · show (pay 0 s c + pay 0 s c) / 2 ≤ pay 1 s c
        have h1 : ¬ c = (2 : Fin 5) := h1
        have h2 : ¬ c = (3 : Fin 5) := h2
        simp [pay, h1, h2]
    · show ∑ s : Fin 3, (1 : ℝ) * pay 0 s 2 ≠ ∑ s : Fin 3, (1 : ℝ) * pay 0 s 3
      simp [pay]
  · intro h
    obtain ⟨m, -, ⟨τ, -, hw⟩, -⟩ := h.mirror (0 : Fin 3) trivial
    have h2 := hw (0 : Fin 3) (2 : Fin 5)
    have h3 := hw (0 : Fin 3) (3 : Fin 5)
    rw [@Equiv.swap_apply_left _ (fun a b => Classical.propDecidable (a = b))] at h2
    rw [@Equiv.swap_apply_right _ (fun a b => Classical.propDecidable (a = b))] at h3
    have h2 : pay m (τ 0) 3 = pay 0 0 2 := h2
    have h3 : pay m (τ 0) 2 = pay 0 0 3 := h3
    revert h2 h3
    change Fin 3 at m
    fin_cases m <;> simp [pay]

end Numbers

end Lex.BareAlike
