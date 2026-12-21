import Lex.Organs

namespace Lex.PermitOD

open Contract MinCascade

variable {W : World}

theorem sufferingTest_of_welfare_neg (C : Contract W) (hw : ∀ l s b, C.welfare l s b = -C.suffering l s b)
    {S : Set C.Law} {l : C.Law} (hS : ∀ l' ∈ S, ¬ C.Superior l' l) : SufferingTest C id S l := by
  intro l' hl' hsup
  have e : ∀ k, negS C k = C.welfare k := fun k => funext fun s => funext fun b => by simp [negS, hw]
  simp only [id, e] at hsup
  exact absurd hsup (hS l' hl')

theorem undom_of_const {α : Type*} (Ps : List (α → Prop)) {S : Set α}
    (hc : ∀ P ∈ Ps, ∀ a ∈ S, ∀ b ∈ S, (P a ↔ P b)) : undom Ps S = S := by
  ext a
  exact ⟨fun h => h.1, fun h => ⟨h, fun b hb ⟨_, P, hP, hPb, hPa⟩ => hPa ((hc P hP a h b hb).2 hPb)⟩⟩

theorem orderOfDecision_subset (C : Contract W) (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ)
    (S : Set C.Law) (compt : C.State → W.Being → Prop) (t : ℝ) :
    OrderOfDecision C A S compt t ⊆ S := fun _ h => h.1

theorem orderOfDecision_eq_of_tie (C : Contract W) (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ)
    (S : Set C.Law) (compt : C.State → W.Being → Prop) (t : ℝ)
    (h : ∀ P ∈ odTests C A S compt t, ∀ a ∈ S, ∀ b ∈ S, (P a ↔ P b)) :
    OrderOfDecision C A S compt t = S :=
  undom_of_const _ h

theorem orderOfDecision_eq_of_twins (C : Contract W) (A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ)
    (S : Set C.Law) (compt : C.State → W.Being → Prop) (t : ℝ)
    (hfree : ∀ l b x, C.free l b x) (hholds : ∀ l b r, C.holds l b r)
    (hw : ∀ l ∈ S, ∀ l' ∈ S, C.welfare l = C.welfare l') (hs : ∀ l ∈ S, ∀ l' ∈ S, negS C l = negS C l') :
    OrderOfDecision C A S compt t = S := by
  refine orderOfDecision_eq_of_tie C A S compt t fun P hP a ha b hb => ?_
  simp only [odTests, List.mem_cons, List.mem_nil_iff, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl
  · unfold SufferingTest ExcusedV
    rw [hs a ha b hb, hw a ha b hb]
  · exact iff_of_true (freedomTest_of_free C fun _ _ => hfree _ _ _)
      (freedomTest_of_free C fun _ _ => hfree _ _ _)
  · exact iff_of_true (fun _ _ _ _ _ _ => iff_of_true (hholds _ _ _) (hholds _ _ _))
      (fun _ _ _ _ _ _ => iff_of_true (hholds _ _ _) (hholds _ _ _))
  · unfold Floor
    rw [hw a ha b hb]

theorem not_freedomTest_of_exactLift (C : Contract W) {compt : C.State → W.Being → Prop} {a b : C.Law}
    {p : W.Being} {x : W.Liberty} (hx : ¬ C.free a p x) (hl : ExactLift C a p x b) (hf : b ∈ C.feasible)
    (hw : ¬ ∀ᶠ T in Filter.atTop, valueP C T id (judged C compt a b p) < C.value T id a) :
    ¬ FreedomTest C compt a :=
  fun h => hw (h p x hx b hf hl)

theorem value_le_valueP_judged (C : Contract W) (compt : C.State → W.Being → Prop) (a b : C.Law) (p : W.Being)
    (T : ℕ) : C.value T id b ≤ valueP C T id (judged C compt a b p) := by
  unfold Contract.value valueP
  refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun c _ => ?_
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (C.prob_pos s).le (C.chance_pos c).le)
  simp only [id, judged]
  split_ifs
  · exact le_max_left _ _
  · exact le_rfl

theorem freedomTest_fails_of_exactLift (C : Contract W) {compt : C.State → W.Being → Prop} {a b : C.Law}
    {p : W.Being} {x : W.Liberty} (hx : ¬ C.free a p x) (hl : ExactLift C a p x b) (hf : b ∈ C.feasible)
    (hu : ∀ᶠ T in Filter.atTop, C.value T id a ≤ C.value T id b) : ¬ FreedomTest C compt a := by
  intro h
  obtain ⟨T, h1, h2⟩ := ((h p x hx b hf hl).and hu).exists
  have h3 := value_le_valueP_judged C compt a b p T
  linarith

theorem welfare_eq_of_exactLift (C : Contract W) (hP : ProvisionsComplete C) {a b : C.Law} {p : W.Being}
    {x : W.Liberty} (hl : ExactLift C a p x b) (hb : b ∈ C.feasible) :
    ∀ l' ∈ C.feasible, ExactLift C a p x l' → C.welfare l' = C.welfare b :=
  fun _l' hl' he => ExactLift.welfare_eq C hP hl' hb he hl

theorem freedomTest_of_lift_welfare (C : Contract W) {compt : C.State → W.Being → Prop} {a b : C.Law}
    (hl : ∀ p x, ¬ C.free a p x → ∀ l' ∈ C.feasible, ExactLift C a p x l' → C.welfare l' = C.welfare b)
    (hh : ∀ p x, ¬ C.free a p x → ∀ s, C.welfare a s p ≤ C.welfare b s p)
    (hu : ∀ᶠ T in Filter.atTop, C.value T id b < C.value T id a) : FreedomTest C compt a := by
  intro p x hx l' hl' he
  rw [judged_congr C (compt := compt) (l := a) (b := p) (hl p x hx l' hl' he)]
  have e : judged C compt a b p = C.welfare b := by
    funext s c
    unfold judged
    split_ifs with h
    · rw [h.1]; exact max_eq_left (hh p x hx s)
    · rfl
  rw [e]
  exact hu

theorem freedomTest_of_exactLift (C : Contract W) (hP : ProvisionsComplete C) {compt : C.State → W.Being → Prop}
    {a b : C.Law} {p : W.Being} {x : W.Liberty} (hcur : ∀ q y, ¬ C.free a q y → q = p ∧ y = x)
    (hl : ExactLift C a p x b) (hb : b ∈ C.feasible) (hh : ∀ s, C.welfare a s p ≤ C.welfare b s p)
    (hu : ∀ᶠ T in Filter.atTop, C.value T id b < C.value T id a) : FreedomTest C compt a := by
  refine freedomTest_of_lift_welfare C (b := b) (fun q y hy => ?_) (fun q y hy => ?_) hu
  · obtain ⟨rfl, rfl⟩ := hcur q y hy; exact welfare_eq_of_exactLift C hP hl hb
  · obtain ⟨rfl, rfl⟩ := hcur q y hy; exact hh

theorem freedomTest_iff_of_exactLift (C : Contract W) (hP : ProvisionsComplete C) {compt : C.State → W.Being → Prop}
    {a b : C.Law} {p : W.Being} {x : W.Liberty} (hx : ¬ C.free a p x)
    (hcur : ∀ q y, ¬ C.free a q y → q = p ∧ y = x) (hl : ExactLift C a p x b) (hb : b ∈ C.feasible) :
    FreedomTest C compt a ↔ ∀ᶠ T in Filter.atTop, valueP C T id (judged C compt a b p) < C.value T id a := by
  refine ⟨fun h => h p x hx b hb hl, fun h q y hy l' hl' he => ?_⟩
  obtain ⟨rfl, rfl⟩ := hcur q y hy
  rwa [judged_congr C (compt := compt) (l := a) (b := q) (welfare_eq_of_exactLift C hP hl hb l' hl' he)]

theorem freedomTest_of_no_lift (C : Contract W) {compt : C.State → W.Being → Prop} {a : C.Law}
    (h : ∀ p x, ¬ C.free a p x → ∀ l' ∈ C.feasible, ¬ ExactLift C a p x l') : FreedomTest C compt a :=
  fun p x hx l' hl' he => absurd he (h p x hx l' hl')

open Organs Organs.Models

theorem delC_J : {l | delC.Justified l} = ({0, 1} : Set (Fin 3)) := by
  ext l
  fin_cases l
  · simpa using deleg_statute_justified
  · simpa using deleg_bounded_justified
  · simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun h => absurd h deleg_open_not_justified, fun h => by rcases h with h | h <;> exact absurd h (by decide)⟩

theorem floor_statute (t : ℝ) : Floor delC t 0 ↔ t ≤ -1 := by
  constructor
  · intro h
    have := h (0 : Fin 3) (0 : Fin 3)
    simpa [delσ, idl] using this
  · intro h s b
    show t ≤ -delσ 0 s b
    fin_cases s <;> simp [delσ, idl] <;> norm_num <;> linarith

theorem floor_bounded (t : ℝ) : Floor delC t 1 ↔ t ≤ -2 := by
  constructor
  · intro h
    have := h (0 : Fin 3) (0 : Fin 3)
    simpa [delσ, idl] using this
  · intro h s b
    show t ≤ -delσ 1 s b
    fin_cases s <;> simp [delσ, idl] <;> linarith

theorem delC_first_three (compt : delC.State → (Worlds.humans 3).Being → Prop)
    {l : Fin 3}
    (hl : l ∈ ({0, 1} : Set (Fin 3))) :
    SufferingTest delC id ({0, 1} : Set (Fin 3)) l ∧ FreedomTest delC compt l ∧ RightsTest delC l := by
  have hj : delC.Justified l := by rw [← delC_J] at hl; exact hl
  refine ⟨sufferingTest_of_welfare_neg delC (fun _ _ _ => rfl) fun l' hl' => hj.2 l' (Set.mem_univ _),
    freedomTest_of_free delC (fun _ _ => trivial), fun _ _ _ _ _ _ => Iff.rfl⟩

theorem delC_order_low (compt : delC.State → (Worlds.humans 3).Being → Prop)
    {t : ℝ} (ht : t ≤ -2) :
    OrderOfDecision delC id {k | delC.Justified k} compt t = ({0, 1} : Set (Fin 3)) := by
  have hall : ∀ l ∈ ({0, 1} : Set (Fin 3)), ∀ P ∈ odTests delC id ({0, 1} : Set (Fin 3)) compt t, P l := by
    intro l hl P hP
    obtain ⟨h1, h2, h3⟩ := delC_first_three compt hl
    simp only [odTests, List.mem_cons, List.mem_nil_iff, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3
    · rcases hl with rfl | rfl
      · exact (floor_statute t).2 (by linarith)
      · exact (floor_bounded t).2 ht
  unfold OrderOfDecision
  rw [delC_J]
  exact undom_of_const _ fun P hP a ha b hb => ⟨fun _ => hall b hb P hP, fun _ => hall a ha P hP⟩

theorem delC_order_high (compt : delC.State → (Worlds.humans 3).Being → Prop)
    {t : ℝ} (ht : -1 < t) :
    OrderOfDecision delC id {k | delC.Justified k} compt t = ({0, 1} : Set (Fin 3)) := by
  have hf : ∀ l ∈ ({0, 1} : Set (Fin 3)), ¬ Floor delC t l := by
    intro l hl
    rcases hl with rfl | rfl
    · rw [floor_statute]; linarith
    · rw [floor_bounded]; linarith
  unfold OrderOfDecision
  rw [delC_J]
  refine undom_of_const _ fun P hP a ha b hb => ?_
  obtain ⟨a1, a2, a3⟩ := delC_first_three compt ha
  obtain ⟨b1, b2, b3⟩ := delC_first_three compt hb
  simp only [odTests, List.mem_cons, List.mem_nil_iff, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl
  · exact iff_of_true a1 b1
  · exact iff_of_true a2 b2
  · exact iff_of_true a3 b3
  · exact iff_of_false (hf a ha) (hf b hb)

theorem delC_order_band (compt : delC.State → (Worlds.humans 3).Being → Prop)
    {t : ℝ} (h1 : -2 < t)
    (h2 : t ≤ -1) :
    OrderOfDecision delC id {k | delC.Justified k} compt t = ({0} : Set (Fin 3)) := by
  have m0 : (0 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := by simp
  have m1 : (1 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := by simp
  obtain ⟨a1, a2, a3⟩ := delC_first_three compt m0
  have a4 : Floor delC t 0 := (floor_statute t).2 h2
  have b4 : ¬ Floor delC t 1 := by rw [floor_bounded]; linarith
  have pass0 : ∀ P ∈ odTests delC id ({0, 1} : Set (Fin 3)) compt t, P 0 := by
    intro P hP
    simp only [odTests, List.mem_cons, List.mem_nil_iff, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl
    · exact a1
    · exact a2
    · exact a3
    · exact a4
  unfold OrderOfDecision
  rw [delC_J]
  ext l
  simp only [undom, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hl, hnd⟩
    rcases hl with rfl | hl
    · rfl
    · rw [Set.mem_singleton_iff] at hl
      subst hl
      exact absurd ⟨fun P hP _ => pass0 P hP, Floor delC t, by simp [odTests], a4, b4⟩ (hnd 0 m0)
  · rintro rfl
    exact ⟨m0, fun b _ ⟨_, P, hP, _, hn⟩ => hn (pass0 P hP)⟩

end Lex.PermitOD
