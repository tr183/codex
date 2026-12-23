import Lex.GroupLiftMarkets
import Lex.SmallTable
import Lex.CrossingLottery
import Lex.WithheldPower

namespace Lex.WiderBan

open Contract MinCascade Filter GroupLift

variable {W : World} {C : Contract W}

section Wider

variable {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ} {S : Set C.Law} {compt : C.State → W.Being → Prop}
  {t : ℝ} {lB l₁ : C.Law} {a : W.Being} {x : W.Liberty}

theorem suffering_iff (hw : C.welfare l₁ = C.welfare lB) (hs : C.suffering l₁ = C.suffering lB) :
    SufferingTest C A S lB ↔ SufferingTest C A S l₁ := by
  have hn : negS C l₁ = negS C lB := by unfold negS; rw [hs]
  unfold SufferingTest ExcusedV
  rw [hn, hw]

theorem same_tests (ha : ¬ C.free lB a x) (hl₁ : ExactLift C lB a x l₁) (hf₁ : l₁ ∈ C.feasible)
    (hw : C.welfare l₁ = C.welfare lB) (hs : C.suffering l₁ = C.suffering lB) (hF : ¬ FreedomTest C compt l₁)
    (hT : AlikeReading.TiedAlike C A l₁ lB) : ∀ P ∈ odTests C A S compt t, (P lB ↔ P l₁) := by
  intro P hP
  rcases (PairModels.mem_odTests C).1 hP with rfl | rfl | rfl | rfl
  · exact suffering_iff hw hs
  · exact iff_of_false (fails_of_idle_lift ha hl₁ hf₁ hw) hF
  · exact (AlikeReading.rightsTestR_congr hl₁.holds_eq hT).symm
  · unfold Floor; rw [hw]

theorem kept_iff_of_tests {l l' : C.Law} (hl : l ∈ S) (hl' : l' ∈ S)
    (h : ∀ P ∈ odTests C A S compt t, (P l ↔ P l')) :
    l ∈ OrderOfDecision C A S compt t ↔ l' ∈ OrderOfDecision C A S compt t := by
  have key : ∀ {k k' : C.Law}, (∀ P ∈ odTests C A S compt t, (P k ↔ P k')) → ∀ m,
      Dom (odTests C A S compt t) k m → Dom (odTests C A S compt t) k' m := by
    rintro k k' h m ⟨h1, P, hP, h2, h3⟩
    exact ⟨fun Q hQ hk => h1 Q hQ ((h Q hQ).2 hk), P, hP, h2, fun hk => h3 ((h P hP).2 hk)⟩
  constructor
  · exact fun ⟨_, hn⟩ => ⟨hl', fun m hm hd => hn m hm (key (fun P hP => (h P hP).symm) m hd)⟩
  · exact fun ⟨_, hn⟩ => ⟨hl, fun m hm hd => hn m hm (key h m hd)⟩

theorem kept_together (ha : ¬ C.free lB a x) (hl₁ : ExactLift C lB a x l₁) (hf₁ : l₁ ∈ C.feasible)
    (hw : C.welfare l₁ = C.welfare lB) (hs : C.suffering l₁ = C.suffering lB) (hB : lB ∈ S) (h₁ : l₁ ∈ S)
    (hF : ¬ FreedomTest C compt l₁) (hT : AlikeReading.TiedAlike C A l₁ lB) :
    lB ∈ OrderOfDecision C A S compt t ↔ l₁ ∈ OrderOfDecision C A S compt t :=
  kept_iff_of_tests hB h₁ (same_tests ha hl₁ hf₁ hw hs hF hT)

theorem wider_kept_iff (ha : ¬ C.free lB a x) (hl₁ : ExactLift C lB a x l₁) (hf₁ : l₁ ∈ C.feasible)
    (hw : C.welfare l₁ = C.welfare lB) (hs : C.suffering l₁ = C.suffering lB) (hB : lB ∈ S) (h₁ : l₁ ∈ S)
    (hT : AlikeReading.TiedAlike C A l₁ lB) :
    lB ∈ OrderOfDecision C A S compt t ↔
      l₁ ∈ OrderOfDecision C A S compt t ∧ ¬ FreedomTest C compt l₁ := by
  by_cases hF : FreedomTest C compt l₁
  · exact iff_of_false (MarketGaps.idle_bound_dropped ha hl₁ hf₁ h₁ hw hs hT hF) fun h => h.2 hF
  · rw [kept_together ha hl₁ hf₁ hw hs hB h₁ hF hT]
    exact ⟨fun h => ⟨h, hF⟩, fun h => h.1⟩

theorem justified_iff (hB : lB ∈ C.feasible) (hf₁ : l₁ ∈ C.feasible) (hw : C.welfare l₁ = C.welfare lB) :
    C.Justified lB ↔ C.Justified l₁ := by
  have hv : ∀ T φ, C.value T φ l₁ = C.value T φ lB := fun T φ => by unfold Contract.value; rw [hw]
  have hsup : ∀ l', C.Superior l' lB ↔ C.Superior l' l₁ := fun l' => by
    unfold Contract.Superior Contract.Prefers; simp only [hv]
  exact ⟨fun h => ⟨hf₁, fun l' hl' hs => h.2 l' hl' ((hsup l').2 hs)⟩,
    fun h => ⟨hB, fun l' hl' hs => h.2 l' hl' ((hsup l').1 hs)⟩⟩

theorem others_unchanged (ha : ¬ C.free lB a x) (hl₁ : ExactLift C lB a x l₁) (hf₁ : l₁ ∈ C.feasible)
    (hw : C.welfare l₁ = C.welfare lB) (hs : C.suffering l₁ = C.suffering lB) (h₁ : l₁ ∈ S)
    (hT : AlikeReading.TiedAlike C A l₁ lB) {l : C.Law} (hl : l ≠ lB) :
    l ∈ OrderOfDecision C A S compt t ↔ l ∈ OrderOfDecision C A (S \ {lB}) compt t := by
  have hne : l₁ ≠ lB := fun e => ha (by have := hl₁.frees; rwa [e] at this)
  have h₁' : l₁ ∈ S \ {lB} := ⟨h₁, hne⟩
  have hn : negS C l₁ = negS C lB := by unfold negS; rw [hs]

  have hS : ∀ k, SufferingTest C A S k ↔ SufferingTest C A (S \ {lB}) k := by
    intro k
    refine ⟨fun h l' hl' => h l' hl'.1, fun h l' hl' hsup => ?_⟩
    by_cases e : l' = lB
    · rw [e, ← hn] at hsup
      have := h l₁ h₁' hsup
      unfold ExcusedV at this ⊢
      rwa [e, ← hw]
    · exact h l' ⟨hl', e⟩ hsup
  have hd : ∀ k m, Dom (odTests C A S compt t) k m ↔ Dom (odTests C A (S \ {lB}) compt t) k m := by
    intro k m
    unfold Dom
    simp only [odTests, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq, exists_eq_or_imp,
      exists_eq_left, hS]

  have hup : ∀ k, Dom (odTests C A S compt t) k lB → Dom (odTests C A S compt t) k l₁ := by
    rintro k ⟨h1, P, hP, h2, h3⟩
    have hle : ∀ Q ∈ odTests C A S compt t, Q lB → Q l₁ := by
      intro Q hQ hq
      rcases (PairModels.mem_odTests C).1 hQ with rfl | rfl | rfl | rfl
      · exact (suffering_iff hw hs).1 hq
      · exact absurd hq (fails_of_idle_lift ha hl₁ hf₁ hw)
      · exact (AlikeReading.rightsTestR_congr hl₁.holds_eq hT).2 hq
      · intro s b; rw [hw]; exact hq s b
    exact ⟨fun Q hQ hk => hle Q hQ (h1 Q hQ hk), P, hP, hle P hP h2, h3⟩
  constructor
  · rintro ⟨hlS, h⟩
    exact ⟨⟨hlS, hl⟩, fun m hm hdm => h m hm.1 ((hd l m).2 hdm)⟩
  · rintro ⟨hlS, h⟩
    refine ⟨hlS.1, fun m hm hdm => ?_⟩
    by_cases e : m = lB
    · rw [e] at hdm
      exact h l₁ h₁' ((hd l l₁).1 (hup l hdm))
    · exact h m ⟨hm, e⟩ ((hd l m).1 hdm)

end Wider

section Several

variable {compt : C.State → W.Being → Prop} {t : ℝ} {lB lF : C.Law}

theorem several_passes_iff
    (hh : EachLift C lB fun b _ l' => ∀ s, C.welfare lB s b ≤ C.welfare l' s b) :
    FreedomTest C compt lB ↔ EachLift C lB fun _ _ l' => ∀ᶠ T in atTop, C.value T id l' < C.value T id lB :=
  freedomTest_iff_of_holder_gains fun b x hx l' hf hl s _ => hh b x hx l' hf hl s

theorem several_protect_util (hfree : ∀ b x, C.free lF b x) (hR : RightsTest C lB ↔ RightsTest C lF)
    (hS : SuperiorP C (negS C lB) (negS C lF)) (hu : ∀ᶠ T in atTop, C.value T id lF < C.value T id lB)
    (hh : EachLift C lB fun b _ l' => ∀ s, C.welfare lB s b ≤ C.welfare l' s b)
    (hone : EachLift C lB fun _ _ l' => ∀ᶠ T in atTop, C.value T id l' < C.value T id lB) :
    ((Floor C t lB ∨ ¬ Floor C t lF) → OrderOfDecision C id {lB, lF} compt t = {lB}) ∧
      (Floor C t lF → ¬ Floor C t lB → OrderOfDecision C id {lB, lF} compt t = {lB, lF}) :=
  (CrossingLottery.curb_freedom_passes ((several_passes_iff hh).2 hone) hfree hR).1 hS (not_prefersP_of_util hu)

theorem several_protect_conflict (hfree : ∀ b x, C.free lF b x) (hR : RightsTest C lB ↔ RightsTest C lF)
    (hS : SuperiorP C (negS C lB) (negS C lF)) (hs : ¬ PrefersP C (C.welfare lF) (C.welfare lB)) {l' : C.Law}
    {b : W.Being} {x : W.Liberty} (hx : ¬ C.free lB b x) (hl : ExactLift C lB b x l') (hf : l' ∈ C.feasible)
    (hu : ∃ᶠ T in atTop, 0 ≤ change C T lB l') : OrderOfDecision C id {lB, lF} compt t = {lB, lF} :=
  (CrossingLottery.curb_freedom_fails (fails_of_lift hx hl hf hu) hfree hR).1 hS hs

end Several

namespace ActExample

open Lex.Checks.TwoOffices (world)
open GroupLift.Example (freeE)
open SmallTable (mk rights negS_eq negS_zero lift_zero lift_one provisions free_all not_free_zero not_free_one)

noncomputable def w (l : Bool × Bool) (_ : Fin 3) (b : Fin 5) : ℝ :=
  if l.1 = true ∧ l.2 = true then (if b = 0 then 3 else if b = 1 then 3 else if b = 2 then 0 else 1) else 1

noncomputable abbrev cA : Contract world := mk w freeE

theorem same : cA.welfare (true, false) = cA.welfare (false, false) := by
  funext s b; show w (true, false) s b = w (false, false) s b; simp [w]

theorem w_nonneg (l : Bool × Bool) (s : Fin 3) (b : Fin 5) : 0 ≤ w l s b := by unfold w; split_ifs <;> norm_num

theorem no_suffering (l : Bool × Bool) : negS cA l = fun _ _ => 0 := negS_zero (w_nonneg l)

theorem narrow_fails (compt : cA.State → world.Being → Prop) : ¬ FreedomTest cA compt (true, false) := by
  refine fails_of_lift (not_free_one true) (lift_one true) (Set.mem_univ _) (Eventually.of_forall fun T => ?_).frequently
  unfold change
  rw [SmallTable.value_eq, SmallTable.value_eq]
  simp [w, Fin.sum_univ_five]; norm_num

theorem verdict (compt : cA.State → world.Being → Prop) (t : ℝ)
    (A : (cA.State → world.Being → ℝ) → cA.State → world.Being → ℝ) :
    (∀ P ∈ odTests cA A Set.univ compt t, (P (false, false) ↔ P (true, false))) ∧
      ((false, false) ∈ OrderOfDecision cA A Set.univ compt t ↔ (true, false) ∈ OrderOfDecision cA A Set.univ compt t) ∧
      (t ≤ 0 → (true, false) ∉ OrderOfDecision cA id Set.univ compt t ∧
        (true, true) ∈ OrderOfDecision cA id Set.univ compt t) := by
  have hs : cA.suffering (true, false) = cA.suffering (false, false) := by
    funext s b
    show max (-(w (true, false) s b)) 0 = max (-(w (false, false) s b)) 0
    simp [w]
  refine ⟨same_tests (not_free_zero false) (lift_zero false) (Set.mem_univ _) same hs (narrow_fails compt)
      (AlikeReading.TiedAlike.of_uniform fun _ _ _ _ _ => Iff.rfl),
    kept_together (not_free_zero false) (lift_zero false) (Set.mem_univ _) same hs (Set.mem_univ _) (Set.mem_univ _)
      (narrow_fails compt) (AlikeReading.TiedAlike.of_uniform fun _ _ _ _ _ => Iff.rfl), fun ht => ?_⟩
  have hS : ∀ l, SufferingTest cA id Set.univ l := fun l =>
    OrderOnSplits.sufferingTest_of_negS_eq cA id fun l' _ => by rw [no_suffering, no_suffering]
  rw [od_menu (lF := (true, true)) (Set.mem_univ _) free_all (hS _) (rights _)
    fun s b => ht.trans (w_nonneg (true, true) s b)]
  exact ⟨fun h => narrow_fails compt h.2.2.1, Set.mem_univ _, hS _, freedomTest_of_free cA free_all, rights _,
    fun s b => ht.trans (w_nonneg (true, true) s b)⟩

end ActExample

namespace StrikeExample

open Lex.Checks.TwoOffices (world)
open GroupLift.Example (freeE)
open SmallTable (mk rights negS_eq lift_zero lift_one provisions free_all not_free_zero not_free_one curtailed)

noncomputable def w (h : ℝ) (l : Bool × Bool) (_ : Fin 3) (b : Fin 5) : ℝ :=
  if b = 0 then (if l.1 then 1 else 0) else if b = 1 then (if l.2 then 1 else 0)
  else if b = 2 then (if l.1 && l.2 then -5 else if l.1 || l.2 then -h else 0) else 0

noncomputable abbrev cS (h : ℝ) : Contract world := mk (w h) freeE

abbrev ban : Bool × Bool := (false, false)

abbrev strike : Bool × Bool := (true, true)

theorem totals (h : ℝ) (T : ℕ) : (cS h).value T id ban = 0 ∧ (cS h).value T id (true, false) = 3 * (1 - h) ∧
    (cS h).value T id (false, true) = 3 * (1 - h) ∧ (cS h).value T id strike = -9 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [SmallTable.value_eq] <;> simp [w, Fin.sum_univ_five] <;> ring

theorem spares (h : ℝ) : SuperiorP (cS h) (negS (cS h) ban) (negS (cS h) strike) := by
  have e : negS (cS h) ban = fun _ _ => 0 := SmallTable.negS_zero fun s b => by simp [w]
  rw [e, negS_eq]
  exact superiorP_of_le (fun s b => min_le_right _ _) ⟨(0 : Fin 3), (2 : Fin 5), by simp [w]⟩

theorem floor_of (h t : ℝ) : Floor (cS h) t strike → Floor (cS h) t ban := by
  intro hf s b
  have h1 : t ≤ w h strike 0 2 := hf (0 : Fin 3) (2 : Fin 5)
  show t ≤ w h ban s b
  simp [w] at h1 ⊢; linarith

theorem kept_alone {h : ℝ} (hh : 1 < h) (compt : (cS h).State → world.Being → Prop) (t : ℝ) :
    OrderOfDecision (cS h) id {ban, strike} compt t = {ban} := by
  have key : ∀ b x, ¬ (cS h).free ban b x → ∀ l' ∈ (cS h).feasible, ExactLift (cS h) ban b x l' →
      (cS h).welfare l' = w h (true, false) ∧ b = (0 : Fin 5) ∨
        (cS h).welfare l' = w h (false, true) ∧ b = (1 : Fin 5) := by
    intro b x hx l' hf hl
    rcases curtailed hx with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact Or.inl ⟨ExactLift.welfare_eq _ provisions hf (Set.mem_univ _) hl (lift_zero false), rfl⟩
    · exact Or.inr ⟨ExactLift.welfare_eq _ provisions hf (Set.mem_univ _) hl (lift_one false), rfl⟩
  obtain ⟨t0, t1, t2, t3⟩ := (⟨fun T => (totals h T).1, fun T => (totals h T).2.1, fun T => (totals h T).2.2.1,
    fun T => (totals h T).2.2.2⟩ : (∀ T, _) ∧ (∀ T, _) ∧ (∀ T, _) ∧ ∀ T, _)
  refine (several_protect_util free_all (iff_of_true (rights _) (rights _)) (spares h)
    (Eventually.of_forall fun T => by rw [t0, t3]; norm_num) (fun b x hx l' hf hl s => ?_)
    fun b x hx l' hf hl => Eventually.of_forall fun T => ?_).1 ?_
  · rcases key b x hx l' hf hl with ⟨e, rfl⟩ | ⟨e, rfl⟩ <;> rw [e]
    · show w h ban s 0 ≤ w h (true, false) s 0; simp [w]
    · show w h ban s 1 ≤ w h (false, true) s 1; simp [w]
  · have hv : ∀ l'' : Bool × Bool, (cS h).welfare l' = w h l'' → (cS h).value T id l' = (cS h).value T id l'' :=
      fun l'' e => by unfold Contract.value; rw [e]
    rcases key b x hx l' hf hl with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [hv _ e, t0]
    · rw [t1]; linarith
    · rw [t2]; linarith
  · by_cases hf : Floor (cS h) t strike
    · exact Or.inl (floor_of h t hf)
    · exact Or.inr hf

theorem ban_fails {h : ℝ} (hh : h ≤ 1) (compt : (cS h).State → world.Being → Prop) :
    ¬ FreedomTest (cS h) compt ban ∧ ∀ T, (cS h).value T id strike < (cS h).value T id ban := by
  refine ⟨fails_of_lift (not_free_zero false) (lift_zero false) (Set.mem_univ _)
    (Eventually.of_forall fun T => ?_).frequently, fun T => ?_⟩
  · unfold change; rw [(totals h T).1, (totals h T).2.1]; linarith
  · rw [(totals h T).1, (totals h T).2.2.2]; norm_num

theorem both_kept {h : ℝ} (hh : h ≤ 1) (compt : (cS h).State → world.Being → Prop) (t : ℝ) :
    OrderOfDecision (cS h) id {ban, strike} compt t = {ban, strike} :=
  several_protect_conflict free_all (iff_of_true (rights _) (rights _)) (spares h)
    (not_prefersP_of_util (Eventually.of_forall fun T => (ban_fails hh compt).2 T)) (not_free_zero false)
    (lift_zero false) (Set.mem_univ _) (Eventually.of_forall fun T => by
      unfold change; rw [(totals h T).1, (totals h T).2.1]; linarith).frequently

end StrikeExample

end Lex.WiderBan
