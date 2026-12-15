import Lex.ArchIILoose

open Filter

namespace Lex.K56Liberty

open Contract Suffering StepOrder MinCascade

section Core

variable {W : World} {C : Contract W}

theorem damages_leave_free {x y : W.Being} {v p : ℝ} {cost : C.State → ℝ} {z : W.Liberty} {lS lD : C.Law}
    (h : Contracts.Surrender C x y v p cost z lS lD) : C.free lD y z ∧ ¬ C.free lS y z :=
  ⟨h.frees, h.curtails⟩

end Core

theorem priced_use_free (g k h : ℝ) (hk : 0 < k) :
    (∀ s, s.2 = 0 → Freedom.Small.softW g k h .soft s 0 < Freedom.Small.softW g k h .nothing s 0) ∧
      (∀ b x, (Freedom.Small.softM g k h).free .soft b x) ∧ ¬ (Freedom.Small.softM g k h).free .ban 0 () := by
  refine ⟨fun s hs => ?_, fun b x => ?_, fun h' => h' rfl⟩
  · rw [show Freedom.Small.softW g k h .soft s 0 = 5 + g - k by simp [Freedom.Small.softW, hs],
      show Freedom.Small.softW g k h .nothing s 0 = 5 + g by simp [Freedom.Small.softW, hs]]
    linarith
  · show Freedom.Small.softFree .soft b x
    trivial

section Reading

variable {W : World} (C : Contract W)

def ForbidReading (forbids : C.Law → W.Being → W.Liberty → Prop) : Prop :=
  ∀ l b x, C.free l b x ↔ ¬ forbids l b x

def ForbidsNothing (forbids : C.Law → W.Being → W.Liberty → Prop) (l : C.Law) : Prop :=
  ∀ b x, ¬ forbids l b x

variable {C}

theorem free_of_forbidsNothing {forbids : C.Law → W.Being → W.Liberty → Prop} (hR : ForbidReading C forbids)
    {l : C.Law} (hl : ForbidsNothing C forbids l) : ∀ b x, C.free l b x :=
  fun b x => (hR l b x).2 (hl b x)

theorem step2_of_forbidsNothing {forbids : C.Law → W.Being → W.Liberty → Prop} (hR : ForbidReading C forbids)
    {l : C.Law} (hl : ForbidsNothing C forbids l) (compt : C.State → W.Being → Prop)
    (lift : C.Law → W.Being → W.Liberty → C.Law) : WeighedFreedomStrict C compt lift l :=
  weighedFreedomStrict_of_free (free_of_forbidsNothing hR hl)

theorem step2_const_of_forbidsNothing {forbids : C.Law → W.Being → W.Liberty → Prop} (hR : ForbidReading C forbids)
    {S : Set C.Law} (hS : ∀ l ∈ S, ForbidsNothing C forbids l) (compt : C.State → W.Being → Prop)
    (lift : C.Law → W.Being → W.Liberty → C.Law) :
    ∀ a ∈ S, ∀ b ∈ S, (WeighedFreedomStrict C compt lift a ↔ WeighedFreedomStrict C compt lift b) :=
  fun a ha b hb => iff_of_true (step2_of_forbidsNothing hR (hS a ha) compt lift)
    (step2_of_forbidsNothing hR (hS b hb) compt lift)

end Reading

theorem undom_pair_of_top {α : Type*} (Ps : List (α → Prop)) {a b : α} (hb : ∀ P ∈ Ps, P b) {P : α → Prop}
    (hP : P ∈ Ps) (ha : ¬ P a) : undom Ps {b, a} = {b} := by
  have hdom : Dom Ps a b := ⟨fun Q hQ _ => hb Q hQ, P, hP, hb P hP, ha⟩
  ext l
  constructor
  · rintro ⟨hl, hnd⟩
    rcases Set.mem_insert_iff.1 hl with rfl | hl
    · exact Set.mem_singleton _
    · rw [Set.mem_singleton_iff.1 hl] at hnd
      exact absurd hdom (hnd b (Set.mem_insert _ _))
  · intro hl
    rw [Set.mem_singleton_iff.1 hl]
    exact ⟨Set.mem_insert _ _, fun y _ ⟨_, Q, hQ, _, hna⟩ => hna (hb Q hQ)⟩

theorem undom_singleton {α : Type*} (Ps : List (α → Prop)) (b : α) : undom Ps {b} = {b} := by
  ext l
  constructor
  · exact fun h => h.1
  · intro hl
    rw [Set.mem_singleton_iff.1 hl]
    refine ⟨Set.mem_singleton _, fun y hy ⟨_, Q, _, hQy, hQb⟩ => ?_⟩
    rw [Set.mem_singleton_iff.1 hy] at hQy
    exact hQb hQy

namespace K56

open Step1DefaultsA.Prot ArchIILoose.K56

variable {d c : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c)

noncomputable abbrev socF (fr : Bool → (world (spec .human d c hd hc).kind).Being →
    (world (spec .human d c hd hc).kind).Liberty → Prop) : Contract (world (spec .human d c hd hc).kind) :=
  { contract (spec .human d c hd hc) with free := fr }

noncomputable abbrev tests (fr : Bool → (world (spec .human d c hd hc).kind).Being →
    (world (spec .human d c hd hc).kind).Liberty → Prop)
    (compt : (socF hd hc fr).State → (world (spec .human d c hd hc).kind).Being → Prop)
    (lift : Bool → (world (spec .human d c hd hc).kind).Being → (world (spec .human d c hd hc).kind).Liberty → Bool) :
    List (Bool → Prop) :=
  [VeiledProtects (socF hd hc fr), WeighedFreedomStrict (socF hd hc fr) compt lift, Floor (socF hd hc fr) 0]

variable {fr : Bool → (world (spec .human d c hd hc).kind).Being → (world (spec .human d c hd hc).kind).Liberty → Prop}
  {compt : (socF hd hc fr).State → (world (spec .human d c hd hc).kind).Being → Prop}
  {lift : Bool → (world (spec .human d c hd hc).kind).Being → (world (spec .human d c hd hc).kind).Liberty → Bool}

theorem prot_passes_all (htrue : ∀ b x, fr true b x) : ∀ P ∈ tests hd hc fr compt lift, P true := by
  intro P hP
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl
  · exact veiled_true .human hd hc
  · exact weighedFreedomStrict_of_free htrue
  · exact prot_floor hd hc

theorem k56_strict_dominates (hd' : 0 < d) (htrue : ∀ b x, fr true b x) :
    undom (tests hd hc fr compt lift) {true, false} = {true} :=
  undom_pair_of_top _ (prot_passes_all hd hc htrue) (List.mem_cons_self ..) (not_veiled_false .human hd hc hd')

theorem J_socF (hd' : 0 < d) (hcd : c < d) : J (socF hd hc fr) = {true} ∨ J (socF hd hc fr) = {true, false} := by
  rcases le_or_gt (2 * c) d with h2 | h2
  · refine Or.inl ?_
    ext l
    cases l
    · simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Bool.false_eq_true, iff_false]
      exact negl_not_justified hd hc hd' h2
    · simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, iff_true]
      exact justified_true .human hd hc hcd
  · refine Or.inr ?_
    ext l
    cases l
    · simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Bool.false_eq_true, or_true, iff_true]
      exact justified_false .human hd hc (by rw [wt_human]; linarith)
    · simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, true_or, iff_true]
      exact justified_true .human hd hc hcd

theorem k56_verdict (hd' : 0 < d) (hcd : c < d) (htrue : ∀ b x, fr true b x) :
    undom (tests hd hc fr compt lift) (J (socF hd hc fr)) = {true} := by
  rcases J_socF hd hc (fr := fr) hd' hcd with h | h <;> rw [h]
  · exact undom_singleton _ _
  · exact k56_strict_dominates hd hc hd' htrue

theorem k56_band_needs_curtailment (hd' : 0 < d)
    (hband : undom (tests hd hc fr compt lift) {true, false} = {true, false}) : ∃ b x, ¬ fr true b x := by
  by_contra hno
  push_neg at hno
  have h := (k56_strict_dominates hd hc (compt := compt) (lift := lift) hd' hno).symm.trans hband
  have hf : false ∈ ({true} : Set Bool) := by
    rw [h]
    exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
  exact Bool.false_ne_true (Set.mem_singleton_iff.1 hf)

theorem k56_5_strict_stands {forbids : Bool → (world (spec .human d c hd hc).kind).Being →
      (world (spec .human d c hd hc).kind).Liberty → Prop}
    (hR : ForbidReading (socF hd hc fr) forbids) (hstrict : ForbidsNothing (socF hd hc fr) forbids true)
    (hd' : 0 < d) (hcd : c < d) :
    undom (tests hd hc fr compt lift) (J (socF hd hc fr)) = {true} :=
  k56_verdict hd hc hd' hcd (free_of_forbidsNothing hR hstrict)

theorem k56_1_veil_standard_stands {forbids : Bool → (world (spec .human d c hd hc).kind).Being →
      (world (spec .human d c hd hc).kind).Liberty → Prop}
    (hR : ForbidReading (socF hd hc fr) forbids) (hboth : ∀ l, ForbidsNothing (socF hd hc fr) forbids l)
    (hd' : 0 < d) (hcd : c < d) :
    (∀ a ∈ ({true, false} : Set Bool), ∀ b ∈ ({true, false} : Set Bool),
        (WeighedFreedomStrict (socF hd hc fr) compt lift a ↔ WeighedFreedomStrict (socF hd hc fr) compt lift b)) ∧
      undom (tests hd hc fr compt lift) (J (socF hd hc fr)) = {true} :=
  ⟨step2_const_of_forbidsNothing hR (fun l _ => hboth l) compt lift,
    k56_verdict hd hc hd' hcd (free_of_forbidsNothing hR (hboth true))⟩

theorem soc0_forbidReading : ForbidReading (socF hd hc fun _ _ _ => True) fun _ _ _ => False :=
  fun _ _ _ => iff_of_true trivial not_false

end K56

end Lex.K56Liberty
