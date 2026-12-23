import Lex.WithheldPower
import Lex.CrossingLottery
import Lex.GroupLift
import Lex.Clauses.Qual.Tax_4

open Filter

namespace Lex.DisclosureBar

open Contract WithheldPower

variable {W : World} {C : Contract W}

noncomputable def gain (C : Contract W) (l l' : C.Law) (b : W.Being) : ℝ := C.expWelfare l' b - C.expWelfare l b

theorem holderValue_eq (compt : C.State → W.Being → Prop) (l l' : C.Law) (b : W.Being) :
    holderValue C compt l l' b = gain C l l' b + GroupLift.aside C compt l l' b := by
  classical
  unfold holderValue gain GroupLift.aside Contract.expWelfare judged
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : compt s b
  · simp only [h, and_self, ite_true]
    rw [show max (C.welfare l' s b) (C.welfare l s b) =
      C.welfare l' s b + max (C.welfare l s b - C.welfare l' s b) 0 by
        rw [← max_add_add_left, add_zero, add_sub_cancel, max_comm]]
    ring
  · simp only [h, and_false, ite_false]; ring

structure PrivateBar (C : Contract W) (lB lD : C.Law) (a d : W.Being) (x : W.Liberty) (O : Finset W.Being) : Prop where
  provisions : ProvisionsComplete C
  barred : ¬ C.free lB a x
  only : ∀ c y, ¬ C.free lB c y → c = a ∧ y = x
  lift : ExactLift C lB a x lD
  feasible : lD ∈ C.feasible
  ne : a ≠ d
  discloser : a ∉ O
  subject : d ∉ O
  elsewhere : ∀ c, c ≠ a → c ≠ d → c ∉ O → ∀ s, C.welfare lD s c = C.welfare lB s c

namespace PrivateBar

variable {lB lD : C.Law} {a d : W.Being} {x : W.Liberty} {O : Finset W.Being} {compt : C.State → W.Being → Prop}
  {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ} {t : ℝ}

theorem free_all (h : PrivateBar C lB lD a d x O) (c : W.Being) (y : W.Liberty) : C.free lD c y := by
  by_cases e : c = a ∧ y = x
  · rw [e.1, e.2]; exact h.lift.frees
  · refine (h.lift.free_else c y e).2 ?_
    by_contra hn; exact e (h.only c y hn)

theorem rights_tie (h : PrivateBar C lB lD a d x O) (hT : AlikeReading.TiedAlike C id lD lB) :
    RightsTest C lB ↔ RightsTest C lD :=
  (PairModels.rights_iff_of_same h.lift.holds_eq hT).symm

theorem rights_tieR (h : PrivateBar C lB lD a d x O) (hT : AlikeReading.TiedAlike C A lD lB) :
    RightsTestR C A lB ↔ RightsTestR C A lD :=
  (AlikeReading.rightsTestR_congr h.lift.holds_eq hT).symm

theorem change_eq (h : PrivateBar C lB lD a d x O) : ∀ᶠ T in atTop, GroupLift.change C T lB lD =
    ∑ c ∈ O, C.chance c * gain C lB lD c + C.chance a * gain C lB lD a + C.chance d * gain C lB lD d := by
  classical
  filter_upwards [eventually_ge_atTop (W.gen a), eventually_ge_atTop (W.gen d),
    (Filter.eventually_all_finset O).2 fun c _ => eventually_ge_atTop (W.gen c)] with T ha hd hO
  have hsub : insert a (insert d O) ⊆ W.upto T := by
    intro c hc
    rcases Finset.mem_insert.1 hc with rfl | hc
    · exact W.mem_upto.2 ha
    rcases Finset.mem_insert.1 hc with rfl | hc
    · exact W.mem_upto.2 hd
    · exact W.mem_upto.2 (hO c hc)
  have e : GroupLift.change C T lB lD = ∑ c ∈ W.upto T, C.chance c * gain C lB lD c := by
    unfold GroupLift.change gain Contract.expWelfare
    rw [Contract.value_by_being, Contract.value_by_being, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun c _ => by simp only [id]; ring
  rw [e, ← Finset.sum_subset hsub fun c _ hc => ?_, Finset.sum_insert, Finset.sum_insert h.subject]
  · ring
  · simp [h.ne, h.discloser]
  · simp only [Finset.mem_insert, not_or] at hc
    have : gain C lB lD c = 0 := by
      unfold gain Contract.expWelfare
      simp only [h.elsewhere c hc.1 hc.2.1 hc.2.2, sub_self]
    rw [this, mul_zero]

theorem passes_iff (h : PrivateBar C lB lD a d x O) : FreedomTest C compt lB ↔
    ∑ c ∈ O, C.chance c * gain C lB lD c + C.chance a * holderValue C compt lB lD a <
      C.chance d * -gain C lB lD d := by
  have key : FreedomTest C compt lB ↔ ∀ᶠ T in atTop,
      GroupLift.change C T lB lD + C.chance a * GroupLift.aside C compt lB lD a < 0 := by
    rw [GroupLift.freedomTest_iff]
    constructor
    · exact fun H => H a x h.barred lD h.feasible h.lift
    · intro H b y hy l' hf hl
      obtain ⟨rfl, rfl⟩ := h.only b y hy
      have hw := ExactLift.welfare_eq C h.provisions hf h.feasible hl h.lift
      have e : ∀ T, GroupLift.change C T lB l' = GroupLift.change C T lB lD := fun T => by
        unfold GroupLift.change Contract.value; rw [hw]
      have e' : GroupLift.aside C compt lB l' b = GroupLift.aside C compt lB lD b := by
        unfold GroupLift.aside; rw [hw]
      simpa only [e, e'] using H
  rw [key, holderValue_eq]
  constructor
  · intro H
    obtain ⟨T, h1, h2⟩ := (H.and h.change_eq).exists
    rw [h2] at h1; nlinarith
  · intro H
    filter_upwards [h.change_eq] with T h2
    rw [h2]; nlinarith

theorem passes_iff_of_gains (h : PrivateBar C lB lD a d x O)
    (hg : ∀ s, compt s a → C.welfare lB s a ≤ C.welfare lD s a) : FreedomTest C compt lB ↔
      ∑ c ∈ O, C.chance c * gain C lB lD c + C.chance a * gain C lB lD a < C.chance d * -gain C lB lD d := by
  rw [h.passes_iff, holderValue_eq]
  have : GroupLift.aside C compt lB lD a = 0 := by
    classical
    unfold GroupLift.aside
    refine Finset.sum_eq_zero fun s _ => ?_
    split_ifs with hc
    · rw [max_eq_right (sub_nonpos.2 (hg s hc)), mul_zero]
    · rw [mul_zero]
  rw [this, add_zero]

theorem passes_iff_of_chance (h : PrivateBar C lB lD a d x O) (ha : C.chance a = C.chance d)
    (hO : ∀ c ∈ O, C.chance c = C.chance d) : FreedomTest C compt lB ↔
      ∑ c ∈ O, gain C lB lD c + holderValue C compt lB lD a < C.expWelfare lB d - C.expWelfare lD d := by
  rw [h.passes_iff, Finset.sum_congr rfl fun c hc => by rw [hO c hc], ← Finset.mul_sum, ha, ← mul_add,
    mul_lt_mul_iff_right₀ (C.chance_pos d)]
  unfold gain; rw [neg_sub]

theorem verdict_of_fails (h : PrivateBar C lB lD a d x O) (hT : AlikeReading.TiedAlike C A lD lB)
    (hF : ¬ FreedomTest C compt lB) :
    lD ∈ OrderOfDecision C A {lB, lD} compt t ∧
      (lB ∈ OrderOfDecision C A {lB, lD} compt t ↔
        (SparesMore C A lB lD ∧ ¬ PrefersP C (A (C.welfare lD)) (A (C.welfare lB))) ∨
          (Floor C t lB ∧ ¬ Floor C t lD)) := by
  have hFD : FreedomTest C compt lD := freedomTest_of_free C h.free_all
  have hR := h.rights_tieR hT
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

theorem split_of_passes (h : PrivateBar C lB lD a d x O) (hF : FreedomTest C compt lB)
    (hr : ¬ SuperiorP C (C.welfare lB) (C.welfare lD)) : Split C id lB lD := by
  have hu : ∀ᶠ T in atTop, C.value T id lD < C.value T id lB := by
    have hn := GroupLift.aside_nonneg (C := C) (compt := compt) lB lD a
    filter_upwards [GroupLift.freedomTest_iff.1 hF a x h.barred lD h.feasible h.lift] with T hT
    unfold GroupLift.change at hT
    nlinarith [mul_nonneg (C.chance_pos a).le hn]
  refine ⟨fun hp => hr ⟨hp, id, chooser_id, hu⟩, not_prefersP_of_util hu⟩

theorem verdict_of_passes (h : PrivateBar C lB lD a d x O) (hT : AlikeReading.TiedAlike C A lD lB)
    (hF : FreedomTest C compt lB) (hs : Split C A lB lD) :
    (OrderOfDecision C A {lB, lD} compt t = {lB} ↔
      (SparesMore C A lB lD ∧ (Floor C t lD → Floor C t lB)) ∨
        (¬ SparesMore C A lB lD ∧ ¬ SparesMore C A lD lB ∧ Floor C t lB ∧ ¬ Floor C t lD)) ∧
    (OrderOfDecision C A {lB, lD} compt t = {lD} ↔
      (SparesMore C A lD lB ∧ (Floor C t lB → Floor C t lD)) ∨
        (¬ SparesMore C A lB lD ∧ ¬ SparesMore C A lD lB ∧ Floor C t lD ∧ ¬ Floor C t lB)) ∧
    (OrderOfDecision C A {lB, lD} compt t = {lB, lD} ↔
      (SparesMore C A lB lD ∧ Floor C t lD ∧ ¬ Floor C t lB) ∨ (SparesMore C A lD lB ∧ Floor C t lB ∧ ¬ Floor C t lD) ∨
        (¬ SparesMore C A lB lD ∧ ¬ SparesMore C A lD lB ∧ (Floor C t lB ↔ Floor C t lD))) :=
  verdict (fun e => h.barred (by rw [e]; exact h.lift.frees))
    (iff_of_true hF (freedomTest_of_free C h.free_all)) (h.rights_tieR hT) hs

end PrivateBar

theorem office_verdict {prov : C.Law → SettledReadings.Provision W} {lN lP : C.Law}
    {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ} {compt : C.State → W.Being → Prop} {t : ℝ} (hne : lN ≠ lP)
    (hRead : K56Liberty.ForbidReading C fun l => (prov l).forbids) (hN : ∀ b x, ¬ (prov lN).forbids b x)
    (hP : ∀ b x, ¬ (prov lP).forbids b x) (hh : ∀ b r, C.holds lN b r ↔ C.holds lP b r)
    (hT : AlikeReading.TiedAlike C A lN lP) (hs : Split C A lN lP) :
    (FreedomTest C compt lN ∧ FreedomTest C compt lP) ∧
    (OrderOfDecision C A {lN, lP} compt t = {lN} ↔
      (SparesMore C A lN lP ∧ (Floor C t lP → Floor C t lN)) ∨
        (¬ SparesMore C A lN lP ∧ ¬ SparesMore C A lP lN ∧ Floor C t lN ∧ ¬ Floor C t lP)) ∧
    (OrderOfDecision C A {lN, lP} compt t = {lP} ↔
      (SparesMore C A lP lN ∧ (Floor C t lN → Floor C t lP)) ∨
        (¬ SparesMore C A lN lP ∧ ¬ SparesMore C A lP lN ∧ Floor C t lP ∧ ¬ Floor C t lN)) ∧
    (OrderOfDecision C A {lN, lP} compt t = {lN, lP} ↔
      (SparesMore C A lN lP ∧ Floor C t lP ∧ ¬ Floor C t lN) ∨ (SparesMore C A lP lN ∧ Floor C t lN ∧ ¬ Floor C t lP) ∨
        (¬ SparesMore C A lN lP ∧ ¬ SparesMore C A lP lN ∧ (Floor C t lN ↔ Floor C t lP))) := by
  have h1 : FreedomTest C compt lN :=
    freedomTest_of_free C (SettledReadings.curtails_nothing_of prov hRead hN)
  have h2 : FreedomTest C compt lP :=
    freedomTest_of_free C (SettledReadings.curtails_nothing_of prov hRead hP)
  exact ⟨⟨h1, h2⟩, verdict hne (iff_of_true h1 h2) (AlikeReading.rightsTestR_congr hh hT) hs⟩

section Tax

open Clauses.Qual.Tax (X41_4)

variable {lP lS : C.Law} {A : (C.State → W.Being → ℝ) → C.State → W.Being → ℝ} {compt : C.State → W.Being → Prop}
  {t : ℝ}

theorem tax_secrecy_iff (hne : lS ≠ lP) (hF : FreedomTest C compt lS ↔ FreedomTest C compt lP)
    (hR : RightsTestR C A lS ↔ RightsTestR C A lP) (hs : Split C A lS lP) :
    (∀ l, X41_4 lS l ↔ l ∈ OrderOfDecision C A {lS, lP} compt t) ↔
      (SparesMore C A lS lP ∧ (Floor C t lP → Floor C t lS)) ∨
        (¬ SparesMore C A lS lP ∧ ¬ SparesMore C A lP lS ∧ Floor C t lS ∧ ¬ Floor C t lP) := by
  rw [← (verdict (A := A) (compt := compt) (t := t) hne hF hR hs).1]
  constructor
  · intro h; ext l; exact (h l).symm
  · intro h l; rw [h]; exact Iff.rfl

theorem publication_alone_iff (hne : lS ≠ lP) (hF : FreedomTest C compt lS ↔ FreedomTest C compt lP)
    (hR : RightsTestR C A lS ↔ RightsTestR C A lP) (hs : Split C A lS lP) :
    OrderOfDecision C A {lS, lP} compt t = {lP} ↔
      (SparesMore C A lP lS ∧ (Floor C t lS → Floor C t lP)) ∨
        (¬ SparesMore C A lS lP ∧ ¬ SparesMore C A lP lS ∧ Floor C t lP ∧ ¬ Floor C t lS) :=
  (verdict hne hF hR hs).2.1

theorem tax_both_iff (hne : lS ≠ lP) (hF : FreedomTest C compt lS ↔ FreedomTest C compt lP)
    (hR : RightsTestR C A lS ↔ RightsTestR C A lP) (hs : Split C A lS lP) :
    OrderOfDecision C A {lS, lP} compt t = {lS, lP} ↔
      (SparesMore C A lS lP ∧ Floor C t lP ∧ ¬ Floor C t lS) ∨ (SparesMore C A lP lS ∧ Floor C t lS ∧ ¬ Floor C t lP) ∨
        (¬ SparesMore C A lS lP ∧ ¬ SparesMore C A lP lS ∧ (Floor C t lS ↔ Floor C t lP)) :=
  (verdict hne hF hR hs).2.2

end Tax

namespace Example

open Lex.Checks.TwoOffices (world)
open SmallTable (mk valueP_eq rights negS_eq negS_zero)

noncomputable def w (B H g v : ℝ) (l : Bool) (s : Fin 3) (b : Fin 5) : ℝ :=
  if b = 0 then (if l then g else 0) else if b = 1 then (if l = true ∧ s = 0 then B - H else B)
  else if b = 2 then (if l then v else 0) else 0

noncomputable abbrev cD (B H g v : ℝ) : Contract world := mk (w B H g v) fun l b => b = 0 → l = true

variable {B H g v : ℝ}

theorem bar : PrivateBar (cD B H g v) false true (0 : Fin 5) (1 : Fin 5) () {(2 : Fin 5)} where
  provisions := by
    rintro a - a' - h
    have h0 : ((0 : Fin 5) = 0 → a = true) ↔ ((0 : Fin 5) = 0 → a' = true) := h.free_eq (0 : Fin 5) ()
    cases a <;> cases a' <;> simp_all
  barred := fun h => absurd (h rfl) (by decide)
  only := fun c y h => ⟨by by_contra hc; exact h fun e => absurd e hc, rfl⟩
  lift := ⟨fun _ => rfl, fun c z hn => by
      have hc : c ≠ 0 := fun e => hn ⟨e, rfl⟩
      exact iff_of_true (fun e => absurd e hc) fun e => absurd e hc,
    fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ => rfl, fun _ => rfl, fun _ => Iff.rfl⟩
  feasible := Set.mem_univ _
  ne := by decide
  discloser := by decide
  subject := by decide
  elsewhere := by
    intro c h0 h1 h2 s
    have h0' : c ≠ (0 : Fin 5) := h0
    have h1' : c ≠ (1 : Fin 5) := h1
    have h2' : c ≠ (2 : Fin 5) := fun e => h2 (by rw [e]; exact Finset.mem_singleton_self _)
    show w B H g v true s c = w B H g v false s c
    simp [w, h0', h1', h2']

theorem expWelfare_eq (l : Bool) (b : Fin 5) :
    (cD B H g v).expWelfare l b = ∑ s : Fin 3, w B H g v l s b :=
  Finset.sum_congr rfl fun _ _ => one_mul _

theorem passes_iff {compt : (cD B H g v).State → world.Being → Prop} (hc : ∀ s, compt s (0 : Fin 5)) :
    FreedomTest (cD B H g v) compt false ↔ 3 * (max g 0 + v) < H := by
  rw [bar.passes_iff_of_chance rfl fun _ _ => rfl, holderValue_eq]
  have ha : GroupLift.aside (cD B H g v) compt false true (0 : Fin 5) = 3 * max (-g) 0 := by
    classical
    unfold GroupLift.aside
    have e : ∀ s : Fin 3, (1 : ℝ) * (if compt s (0 : Fin 5) then
        max (w B H g v false s 0 - w B H g v true s 0) 0 else 0) = max (-g) 0 := fun s => by
      rw [ite_eq_left (hc s)]; simp [w]
    show ∑ s : Fin 3, (1 : ℝ) * (if compt s (0 : Fin 5) then
        max (w B H g v false s 0 - w B H g v true s 0) 0 else 0) = _
    rw [Finset.sum_congr rfl fun s _ => e s]; simp
  rw [ha, Finset.sum_singleton]
  unfold gain
  rw [expWelfare_eq, expWelfare_eq, expWelfare_eq, expWelfare_eq, expWelfare_eq, expWelfare_eq]
  simp [w, Fin.sum_univ_three]
  have h1 : max g 0 = g + max (-g) 0 := by rw [← max_add_add_left]; simp [max_comm]
  rw [h1]
  constructor <;> intro h <;> linarith

theorem spares (hH : 0 < H) : SparesMore (cD 0 H g v) id false true := by
  have e : negS (cD 0 H g v) false = fun _ _ => 0 := negS_zero fun s b => by
    unfold w; split_ifs <;> simp_all
  show SuperiorP (cD 0 H g v) (negS (cD 0 H g v) false) (negS (cD 0 H g v) true)
  rw [e, negS_eq]
  exact superiorP_of_le (fun s b => min_le_right _ _) ⟨(0 : Fin 3), (1 : Fin 5), by simp [w, hH]⟩

theorem tied : AlikeReading.TiedAlike (cD B H g v) id true false :=
  AlikeReading.TiedAlike.of_uniform fun _ _ _ _ _ => Iff.rfl

theorem not_all_prefer (hH : 0 < H) (hg : 0 ≤ g) (hv : 0 ≤ v) :
    ¬ PrefersP (cD 0 H g v) ((cD 0 H g v).welfare true) ((cD 0 H g v).welfare false) := by
  intro h
  obtain ⟨T, hT⟩ := h.exists
  have h1 := hT _ (chooser_min 0)
  change valueP (cD 0 H g v) T _ (w 0 H g v false) ≤ valueP (cD 0 H g v) T _ (w 0 H g v true) at h1
  rw [valueP_eq, valueP_eq] at h1
  simp [w, Fin.sum_univ_five, Fin.sum_univ_three, hg, hv, hH.le] at h1
  linarith

theorem verdict_both (hH : 0 < H) (hg : 0 ≤ g) (hv : 0 ≤ v) {compt : (cD 0 H g v).State → world.Being → Prop}
    (hc : ∀ s, compt s (0 : Fin 5)) (h : H ≤ 3 * (g + v)) (t : ℝ) :
    OrderOfDecision (cD 0 H g v) id {false, true} compt t = {false, true} := by
  have hF : ¬ FreedomTest (cD 0 H g v) compt false := fun h' => by
    have := (passes_iff hc).1 h'; rw [max_eq_left hg] at this; linarith
  have hv' := bar.verdict_of_fails (A := id) (t := t) tied hF
  exact (od_pair_eq Bool.false_ne_true).2.2.2 ⟨hv'.2.2 (Or.inl ⟨spares hH, not_all_prefer hH hg hv⟩), hv'.1⟩

theorem verdict_bar {compt : (cD 2 (7 / 2) 0 1).State → world.Being → Prop} (hc : ∀ s, compt s (0 : Fin 5)) (t : ℝ) :
    ¬ SuperiorP (cD 2 (7 / 2) 0 1) ((cD 2 (7 / 2) 0 1).welfare false) ((cD 2 (7 / 2) 0 1).welfare true) ∧
      OrderOfDecision (cD 2 (7 / 2) 0 1) id {false, true} compt t = {false} := by
  have hF : FreedomTest (cD 2 (7 / 2) 0 1) compt false := (passes_iff hc).2 (by norm_num)
  have hr : ¬ SuperiorP (cD 2 (7 / 2) 0 1) ((cD 2 (7 / 2) 0 1).welfare false)
      ((cD 2 (7 / 2) 0 1).welfare true) := by
    intro h
    obtain ⟨T, hT⟩ := h.1.exists
    have h1 := hT _ (chooser_min 1)
    change valueP (cD 2 (7 / 2) 0 1) T _ (w 2 (7 / 2) 0 1 true) ≤
      valueP (cD 2 (7 / 2) 0 1) T _ (w 2 (7 / 2) 0 1 false) at h1
    rw [valueP_eq, valueP_eq] at h1
    simp [w, Fin.sum_univ_five, Fin.sum_univ_three] at h1
    norm_num at h1
  have hsp : SparesMore (cD 2 (7 / 2) 0 1) id false true := by
    have e : negS (cD 2 (7 / 2) 0 1) false = fun _ _ => 0 := negS_zero fun s b => by
      unfold w; split_ifs <;> simp_all
    show SuperiorP (cD 2 (7 / 2) 0 1) (negS (cD 2 (7 / 2) 0 1) false) (negS (cD 2 (7 / 2) 0 1) true)
    rw [e, negS_eq]
    exact superiorP_of_le (fun s b => min_le_right _ _) ⟨(0 : Fin 3), (1 : Fin 5), by simp [w]; norm_num⟩
  refine ⟨hr, (bar.verdict_of_passes tied hF (bar.split_of_passes hF hr)).1.2 (Or.inl ⟨hsp, fun h s b => ?_⟩)⟩
  have h1 : t ≤ w 2 (7 / 2) 0 1 true 0 1 := h (0 : Fin 3) (1 : Fin 5)
  have h2 : t ≤ 0 := by simp [w] at h1; linarith
  refine h2.trans ?_
  show 0 ≤ w 2 (7 / 2) 0 1 false s b
  unfold w; split_ifs <;> simp_all

theorem verdict_high (hH : 0 ≤ H) (hB : H ≤ B) (hg : 0 ≤ g) (hv : 0 ≤ v) (h : H ≤ 3 * (g + v))
    {compt : (cD B H g v).State → world.Being → Prop} (hc : ∀ s, compt s (0 : Fin 5)) (t : ℝ) :
    OrderOfDecision (cD B H g v) id {false, true} compt t = {true} := by
  have hw : ∀ l s b, 0 ≤ w B H g v l s b := by
    intro l s b; unfold w; split_ifs <;> linarith
  have hF : ¬ FreedomTest (cD B H g v) compt false := fun h' => by
    have := (passes_iff hc).1 h'; rw [max_eq_left hg] at this; linarith
  have hv' := bar.verdict_of_fails (A := id) (t := t) tied hF
  have e : ∀ l, negS (cD B H g v) l = fun _ _ => 0 := fun l => negS_zero (hw l)
  refine (od_pair_eq Bool.false_ne_true).2.1.2 ⟨hv'.1, fun hk => ?_⟩
  rcases hv'.2.1 hk with h1 | h1
  · have h2 := h1.1
    unfold SparesMore at h2
    rw [e, e] at h2
    exact ConstRangesPairs.superiorP_irrefl _ h2
  · refine h1.2 fun s b => ?_
    have h3 : t ≤ w B H g v false 0 3 := h1.1 (0 : Fin 3) (3 : Fin 5)
    have h4 : t ≤ 0 := by simpa [w] using h3
    exact h4.trans (hw true s b)

noncomputable def wT (l : Bool) (_ : Fin 3) (b : Fin 5) : ℝ :=
  if l then 0 else if b = 1 then -1 else if b = 0 then 0 else 1

noncomputable abbrev cT : Contract world := mk wT

theorem tax (compt : cT.State → world.Being → Prop) (t : ℝ) (l : Bool) :
    Clauses.Qual.Tax.X41_4 (C := cT) true l ↔ l ∈ OrderOfDecision cT id {true, false} compt t := by
  have hf : ∀ l, FreedomTest cT compt l := fun l => freedomTest_of_free cT fun _ _ => trivial
  have hs : Split cT id true false := by
    constructor
    · refine not_prefersP_of_util (Eventually.of_forall fun T => ?_)
      show valueP cT T id (wT true) < valueP cT T id (wT false)
      rw [valueP_eq, valueP_eq]
      simp [wT, Fin.sum_univ_five]
    · intro h
      obtain ⟨T, hT⟩ := h.exists
      have h1 := hT _ (chooser_min 0)
      change valueP cT T _ (wT true) ≤ valueP cT T _ (wT false) at h1
      rw [valueP_eq, valueP_eq] at h1
      simp [wT, Fin.sum_univ_five] at h1; norm_num at h1
  have hsp : SparesMore cT id true false := by
    show SuperiorP cT (negS cT true) (negS cT false)
    rw [negS_eq, negS_eq]
    refine superiorP_of_le (fun s b => ?_) ⟨(0 : Fin 3), (1 : Fin 5), ?_⟩
    · simp only [wT, ite_true, min_self]; exact min_le_right _ _
    · simp [wT]
  refine (tax_secrecy_iff (by decide) (iff_of_true (hf _) (hf _)) (iff_of_true (rights _) (rights _)) hs).2
    (Or.inl ⟨hsp, fun h s b => ?_⟩) l
  have h1 : t ≤ wT false 0 1 := h (0 : Fin 3) (1 : Fin 5)
  show t ≤ wT true s b
  simp [wT] at h1 ⊢; linarith

end Example

end Lex.DisclosureBar
