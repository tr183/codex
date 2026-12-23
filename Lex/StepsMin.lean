import Lex.MinCascadeModels
import Lex.Step1Goods
import Lex.ProcedureContractCore

open Filter

namespace Lex.StepsMin

open Contract Suffering StepOrder MinCascade

section Generic

variable {α : Type*}

theorem not_dom_self (Ps : List (α → Prop)) (a : α) : ¬ Dom Ps a a :=
  fun ⟨_, _, _, h1, h2⟩ => h2 h1

theorem not_dom_of_test {Ps : List (α → Prop)} {P : α → Prop} (hP : P ∈ Ps) {a b : α} (ha : P a) (hb : ¬ P b) :
    ¬ Dom Ps a b :=
  fun hd => hb (hd.1 P hP ha)

theorem not_dom_of_all {Ps : List (α → Prop)} {a b : α} (h : ∀ P ∈ Ps, P b → P a) : ¬ Dom Ps a b :=
  fun ⟨_, P, hP, hb, ha⟩ => ha (h P hP hb)

theorem undom_erase_const (Ps Qs : List (α → Prop)) (P : α → Prop) {S : Set α}
    (hc : ∀ a ∈ S, ∀ b ∈ S, (P a ↔ P b)) : undom (Ps ++ P :: Qs) S = undom (Ps ++ Qs) S := by
  rw [undom_congr (Qs := P :: (Ps ++ Qs)) (fun R => by simp only [List.mem_append, List.mem_cons]; tauto) S]
  exact undom_cons_const P _ hc

open Classical in

theorem undom_drop_const (Ps : List (α → Prop)) (S : Set α) :
    undom Ps S = undom (Ps.filter fun P => ¬ ∀ a ∈ S, ∀ b ∈ S, (P a ↔ P b)) S := by
  suffices h : ∀ Qs : List (α → Prop),
      undom (Qs ++ Ps) S = undom (Qs ++ Ps.filter fun P => ¬ ∀ a ∈ S, ∀ b ∈ S, (P a ↔ P b)) S by
    simpa using h []
  induction Ps with
  | nil => intro Qs; simp
  | cons P Ps ih =>
    intro Qs
    by_cases hc : ∀ a ∈ S, ∀ b ∈ S, (P a ↔ P b)
    · rw [undom_erase_const Qs Ps P hc, ih Qs, List.filter_cons_of_neg (by simpa using hc)]
    · rw [List.filter_cons_of_pos (by simpa using hc),
        show Qs ++ P :: Ps = (Qs ++ [P]) ++ Ps by simp, ih (Qs ++ [P])]
      simp

end Generic

variable {W : World} (C : Contract W)

def rights (l : C.Law) : Prop := EqualRightsAmong C (AlikeV C) l

def tests5 (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law)
    (holder : C.Office → W.Being) (K : Control C) (t : ℝ) : List (C.Law → Prop) :=
  [VeiledProtects C, FreedomTest C compt, CheckedWorth C holder K, rights C, Floor C t]

def tests4 (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law) (t : ℝ) :
    List (C.Law → Prop) :=
  [VeiledProtects C, FreedomTest C compt, rights C, Floor C t]

def orderAsStated (rules : List (Set C.Law)) (compt : C.State → W.Being → Prop)
    (lift : C.Law → W.Being → W.Liberty → C.Law) (holder : C.Office → W.Being) (K : Control C) (t : ℝ) :
    Set C.Law :=
  undom (tests5 C compt lift holder K t) {l | JustifiedRules C rules l}

def orderMin (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law) (t : ℝ) :
    Set C.Law :=
  undom (tests4 C compt lift t) (J C)

theorem first_superfluous : {l | JustifiedRules C [] l} = J C :=
  Set.ext fun _ => justifiedRules_nil

theorem orderAsStated_eq_orderMin (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law)
    (holder : C.Office → W.Being) (K : Control C) (t : ℝ) :
    orderAsStated C [] compt lift holder K t = orderMin C compt lift t := by
  unfold orderAsStated orderMin tests5 tests4
  rw [first_superfluous]
  exact undom_erase_const [VeiledProtects C, FreedomTest C compt] [rights C, Floor C t]
    (CheckedWorth C holder K) fun a ha b hb => iff_of_true (justified_checkedWorth ha) (justified_checkedWorth hb)

theorem step4_superfluous_of_premise (hp : EqualRights.PremiseAmong C (AlikeV C))
    (compt : C.State → W.Being → Prop) (lift : C.Law → W.Being → W.Liberty → C.Law) (t : ℝ) :
    orderMin C compt lift t = undom [VeiledProtects C, FreedomTest C compt, Floor C t] (J C) := by
  unfold orderMin tests4
  exact undom_erase_const [VeiledProtects C, FreedomTest C compt] [Floor C t] (rights C)
    fun a ha b hb => iff_of_true (EqualRights.equalRightsAmong ha hp) (EqualRights.equalRightsAmong hb hp)

theorem step6_removes_nothing {Prof : Type*} (p0 : Prof) (compt : C.State → W.Being → Prop)
    (lift : C.Law → W.Being → W.Liberty → C.Law) (t : ℝ) {l : C.Law} (hl : l ∈ orderMin C compt lift t) :
    ∃ P : Prof → C.Law, P p0 = l ∧
      ProcedureContract.Unrejected (ProcedureContract.Lift C.Superior fun Q : Prof → C.Law => Q p0)
        ((fun Q : Prof → C.Law => Q p0) ⁻¹' C.feasible) P :=
  ⟨fun _ => l, rfl, (Contract.procedure_collapse C p0 _).2 hl.1⟩

variable {C}

theorem veiledProtects_of_const_suffering {l : C.Law} (h : ∀ l' ∈ C.feasible, C.suffering l' = C.suffering l) :
    VeiledProtects C l :=
  veiledProtects_of_not fun l' hl' hs => by
    have e : negS C l' = negS C l := by unfold negS; rw [h l' hl']
    have hs' : SuperiorP C (negS C l') (negS C l) := hs
    rw [e] at hs'
    obtain ⟨-, φ, -, hlt⟩ := hs'
    obtain ⟨T, hT⟩ := hlt.exists
    exact lt_irrefl _ hT

theorem rights_of_holds {l : C.Law} (h : ∀ b r, C.holds l b r) : rights C l :=
  fun r b b' _ _ _ => iff_of_true (h b r) (h b' r)

theorem floor_iff_of_welfare_eq {l l' : C.Law} (h : C.welfare l = C.welfare l') (t : ℝ) :
    Floor C t l ↔ Floor C t l' := by
  unfold Floor
  rw [h]

def VLottery (C : Contract W) (l : C.Law) : Prop := ∀ l' ∈ C.feasible, ¬ VSuperior C l' l

namespace Ind

open EqualRights.Worlds

local notation "IC" => Indivisible.C

theorem su (l : Indivisible.Law) : VeiledProtects IC l :=
  veiledProtects_of_const_suffering fun _ _ => rfl

theorem tf (compt : (IC).State → (world Indivisible.cap).Being → Prop)
    (lift : (IC).Law → (world Indivisible.cap).Being → (world Indivisible.cap).Liberty → (IC).Law) (l : Indivisible.Law) :
    FreedomTest IC compt l :=
  freedomTest_of_free _ fun _ _ => trivial

theorem floor_iff (t : ℝ) (l : Indivisible.Law) : Floor IC t l ↔ t ≤ 0 := by
  constructor
  · intro h
    have h2 := h 0 2
    have e : (IC).welfare l 0 2 = 0 := by
      show Indivisible.w l 0 2 - 0 = 0
      cases l <;> simp [Indivisible.w]
    rw [e] at h2
    exact h2
  · intro ht s b
    show t ≤ Indivisible.w l s b - 0
    linarith [Indivisible.w0 l s b]

theorem rights_lot : rights IC .lot := fun _ _ _ hb hb' _ => iff_of_true hb.2 hb'.2

theorem rights_n : rights IC .n := fun _ _ _ _ _ _ => ⟨fun h => False.elim h, fun h => False.elim h⟩

open Classical in

noncomputable def swap01 : SwapOf IC 0 1 where
  act := Equiv.mk (fun l => match l with | .u => .u' | .u' => .u | l => l)
    (fun l => match l with | .u => .u' | .u' => .u | l => l)
    (fun l => by cases l <;> rfl) (fun l => by cases l <;> rfl)
  τ := Equiv.swap 0 1
  prob_τ _ := rfl
  capable_σ _ := by simp [Indivisible.cap]
  feasible_act _ := by simp
  welfare_act l s c := by
    show Indivisible.w _ _ c - 0 = Indivisible.w l s _ - 0
    cases l <;> fin_cases s <;> fin_cases c <;> simp [Indivisible.w, Equiv.swap_apply_def]
  suffering_act _ _ _ := rfl
  holds_act l c r := by
    show Indivisible.H _ c r ↔ Indivisible.H l _ r
    cases l <;> fin_cases c <;> simp [Indivisible.H, Equiv.swap_apply_def]
  power_act _ _ _ _ := rfl

theorem alikeV01 : AlikeV IC 0 1 := alikeV_of_swapOf (by show chanceW 0 = chanceW 1; simp [chanceW]) swap01

theorem not_rights_u : ¬ rights IC .u := by
  intro h
  have := h 0 0 1 ⟨rfl, Or.inl rfl⟩ ⟨rfl, Or.inr rfl⟩ alikeV01
  change ((0 : Fin 4) = 0 ↔ (1 : Fin 4) = 0) at this
  simp at this

theorem not_justified_n : ¬ (IC).Justified .n := fun h =>
  h.2 .u (Set.mem_univ _) (Contract.superior_of_paretoBetter
    ⟨fun s b => by
      show Indivisible.w .n s b - 0 ≤ Indivisible.w .u s b - 0
      rw [show Indivisible.w .n s b = 0 from rfl]
      linarith [Indivisible.w0 .u s b],
     0, 0, by
      show Indivisible.w .n 0 0 - 0 < Indivisible.w .u 0 0 - 0
      simp [Indivisible.w]⟩)

theorem second_needed (compt : (IC).State → (world Indivisible.cap).Being → Prop)
    (lift : (IC).Law → (world Indivisible.cap).Being → (world Indivisible.cap).Liberty → (IC).Law) (t : ℝ) :
    Indivisible.Law.n ∈ undom (tests4 IC compt lift t) (IC).feasible ∧
      Indivisible.Law.n ∉ orderMin IC compt lift t := by
  refine ⟨⟨Set.mem_univ _, fun b _ => not_dom_of_all fun P hP hPb => ?_⟩, fun h => not_justified_n h.1⟩
  simp only [tests4, List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl
  · exact su _
  · exact tf compt lift _
  · exact rights_n
  · exact (floor_iff t _).2 ((floor_iff t b).1 hPb)

theorem step4_needed (compt : (IC).State → (world Indivisible.cap).Being → Prop)
    (lift : (IC).Law → (world Indivisible.cap).Being → (world Indivisible.cap).Liberty → (IC).Law) (t : ℝ) :
    Indivisible.Law.u ∈ undom [VeiledProtects IC, FreedomTest IC compt, Floor IC t] (J IC) ∧
      Indivisible.Law.u ∉ orderMin IC compt lift t := by
  refine ⟨⟨Indivisible.justified_u, fun b _ => not_dom_of_all fun P hP hPb => ?_⟩, fun h => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl
    · exact su _
    · exact tf compt lift _
    · exact (floor_iff t _).2 ((floor_iff t b).1 hPb)
  · refine h.2 .lot Indivisible.justified_lot ⟨fun P hP hPu => ?_, rights IC,
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), rights_lot, not_rights_u⟩
    simp only [tests4, List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl
    · exact su _
    · exact tf compt lift _
    · exact rights_lot
    · exact (floor_iff t _).2 ((floor_iff t _).1 hPu)

end Ind

namespace W4S

open StepOrder.W4

theorem rights_all (l : Bool) : rights soc l := rights_of_holds fun _ _ => trivial

theorem floor_all (l : Bool) : Floor soc (-4) l := by
  intro s b
  change (-4 : ℝ) ≤ (contract spec).welfare l s b
  rcases b with i | x
  · rw [welfare_inl]; norm_num
  · rw [welfare_inr]
    fin_cases x <;> cases l <;> fin_cases s <;> norm_num

theorem step1_needed :
    true ∈ orderMin soc inst.competent inst.lift (-4) ∧
      true ∉ undom [WeighedFreedomStrict soc inst.competent inst.lift, rights soc, Floor soc (-4)] (J soc) := by
  refine ⟨⟨justified_all true, fun b _ => ?_⟩, fun h => ?_⟩
  · cases b
    · exact not_dom_of_test (List.mem_cons_self ..) conf_passes_veiled fines_fail_veiled
    · exact not_dom_self _ _
  · refine h.2 false (justified_all false) ⟨fun P hP _ => ?_, _, List.mem_cons_self .., fines_pass_weighing,
      conf_fails_weighing⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl
    · exact fines_pass_weighing
    · exact rights_all false
    · exact floor_all false

theorem fines_fail_text : ¬ Step1Goods.ProtectsOr soc false := by
  intro h
  refine fines_fail_veiled ((Step1Goods.protectsOr_iff_veiled_of_strict fun l' _ hs => ?_).1 h)
  cases l'
  · exact absurd hs (vSuperior_irrefl (C := contract spec) _)
  · refine ⟨fun x => min x (-1), chooser_min _, Eventually.of_forall fun T => ?_⟩
    change (contract spec).value T (fun x => min x (-1)) false < (contract spec).value T (fun x => min x (-1)) true
    rw [Suffering.value_eq, Suffering.value_eq]
    norm_num [Suffering.val, Fin.sum_univ_two]

theorem step1_needed_text :
    true ∈ undom [Step1Goods.ProtectsOr soc, WeighedFreedomStrict soc inst.competent inst.lift, rights soc,
      Floor soc (-4)] (J soc) := by
  refine ⟨justified_all true, fun b _ => ?_⟩
  cases b
  · exact not_dom_of_test (List.mem_cons_self ..) (Step1Goods.protectsOr_of_veiled conf_passes_veiled)
      fines_fail_text
  · exact not_dom_self _ _

end W4S

namespace T2

open MinCascadeModels.Twin2

theorem su_all (l : Bool) : VeiledProtects soc l :=
  veiledProtects_of_const_suffering fun _ _ => by funext s b; rcases b with i | x <;> rfl

theorem rights_all (l : Bool) : rights soc l := rights_of_holds fun _ _ => trivial

theorem floor_iff (t : ℝ) : Floor soc t true ↔ Floor soc t false := floor_iff_of_welfare_eq welfare_eq t

theorem weak_true : WeighedFreedom soc inst.competent inst.lift true := by
  intro b x _ _
  have hj : judged soc inst.competent true (inst.lift true b x) b = soc.welfare true := by
    funext s c
    simp only [judged]
    split_ifs <;> simp
  rw [hj]
  exact Eventually.of_forall fun _ => le_rfl

theorem step2_needed (t : ℝ) :
    true ∉ orderMin soc inst.competent inst.lift t ∧
      true ∈ undom [VeiledProtects soc, rights soc, Floor soc t] (J soc) := by
  refine ⟨fun h => ?_, ⟨justified_all true, fun b _ => not_dom_of_all fun P hP hPb => ?_⟩⟩
  · refine h.2 false (justified_all false) ⟨fun P hP hPt => ?_, _,
      List.mem_cons_of_mem _ (List.mem_cons_self ..), false_passes_test, true_fails_test⟩
    simp only [tests4, List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl
    · exact su_all false
    · exact false_passes_test
    · exact rights_all false
    · exact (floor_iff t).1 hPt
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl
    · exact su_all true
    · exact rights_all true
    · cases b
      · exact (floor_iff t).2 hPb
      · exact hPb

theorem tie_clause_needed (t : ℝ) :
    true ∈ undom [VeiledProtects soc, WeighedFreedom soc inst.competent inst.lift, rights soc, Floor soc t]
      (J soc) := by
  refine ⟨justified_all true, fun b _ => not_dom_of_all fun P hP hPb => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl
  · exact su_all true
  · exact weak_true
  · exact rights_all true
  · cases b
    · exact (floor_iff t).2 hPb
    · exact hPb

end T2

namespace T1

open MinCascadeModels.Twin1

theorem tf_all (compt : (contract spec).State → (world spec.kind).Being → Prop)
    (lift : (contract spec).Law → (world spec.kind).Being → (world spec.kind).Liberty → (contract spec).Law)
    (l : Bool) : FreedomTest (contract spec) compt l :=
  freedomTest_of_free _ fun _ _ => trivial

theorem rights_all (l : Bool) : rights (contract spec) l := rights_of_holds fun _ _ => trivial

theorem floor_iff (t : ℝ) : Floor (contract spec) t false ↔ Floor (contract spec) t true :=
  floor_iff_of_welfare_eq welfare_eq.symm t

theorem protectsOr_false : Step1Goods.ProtectsOr (contract spec) false := by
  intro l' _ _
  refine Or.inr (Eventually.of_forall fun T φ _ => ?_)
  cases l'
  · exact le_rfl
  · exact (value_eq_of_welfare_eq welfare_eq T φ).le

theorem preference_excuse_needed (compt : (contract spec).State → (world spec.kind).Being → Prop)
    (lift : (contract spec).Law → (world spec.kind).Being → (world spec.kind).Liberty → (contract spec).Law)
    (t : ℝ) :
    false ∈ undom [Step1Goods.ProtectsOr (contract spec), FreedomTest (contract spec) compt,
      rights (contract spec), Floor (contract spec) t] (J (contract spec)) ∧
      false ∉ orderMin (contract spec) compt lift t := by
  refine ⟨⟨justified_all false, fun b _ => not_dom_of_all fun P hP hPb => ?_⟩, fun h => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl
    · exact protectsOr_false
    · exact tf_all compt lift false
    · exact rights_all false
    · cases b
      · exact hPb
      · exact (floor_iff t).2 hPb
  · refine h.2 true (justified_all true) ⟨fun P hP hPf => ?_, _, List.mem_cons_self .., true_passes, false_fails⟩
    simp only [tests4, List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl
    · exact true_passes
    · exact tf_all compt lift true
    · exact rights_all true
    · exact (floor_iff t).1 hPf

noncomputable abbrev csoc : Contract (world spec.kind) :=
  { contract spec with
    consents := fun l _ b => l = false ∧ b = .inr 0
    consents_party := fun _ _ _ h => by rw [h.2]; simp [kindX] }

theorem justified_c (l : Bool) : csoc.Justified l := justified_all l

theorem false_passes_c : VeiledProtects csoc false := by
  intro l' _ _ s b hlt
  refine ⟨rfl, ?_⟩
  rcases b with i | x
  · exact absurd hlt (by
      change ¬ extX spec.suffering l' s (.inl i) < extX spec.suffering false s (.inl i)
      simp)
  · fin_cases x
    · rfl
    · exact absurd hlt (by
        change ¬ extX spec.suffering l' s (.inr 1) < extX spec.suffering false s (.inr 1)
        simp only [extX_inr]
        cases l' <;> norm_num)

theorem true_passes_c : VeiledProtects csoc true :=
  veiledProtects_of_not fun l' _ hs => by
    cases l'
    · exact (vSuperior_asymm (C := contract spec) vSup) hs
    · exact vSuperior_irrefl (C := contract spec) _ hs

theorem false_fails_lottery : ¬ VLottery csoc false := fun h => h true (Set.mem_univ _) vSup

theorem true_lottery : VLottery csoc true := fun l' _ hs => by
  cases l'
  · exact vSuperior_asymm (C := contract spec) vSup hs
  · exact vSuperior_irrefl (C := contract spec) _ hs

theorem floor_iff_c (t : ℝ) : Floor csoc t false ↔ Floor csoc t true := floor_iff t

theorem consent_clause_needed (compt : csoc.State → (world spec.kind).Being → Prop)
    (lift : csoc.Law → (world spec.kind).Being → (world spec.kind).Liberty → csoc.Law) (t : ℝ) :
    false ∈ orderMin csoc compt lift t ∧
      false ∉ undom [VLottery csoc, FreedomTest csoc compt, rights csoc, Floor csoc t] (J csoc) := by
  have tf : ∀ l, FreedomTest csoc compt l := fun _ => freedomTest_of_free _ fun _ _ => trivial
  have rr : ∀ l, rights csoc l := fun _ => rights_of_holds fun _ _ => trivial
  refine ⟨⟨justified_c false, fun b _ => not_dom_of_all fun P hP hPb => ?_⟩, fun h => ?_⟩
  · simp only [tests4, List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl
    · exact false_passes_c
    · exact tf false
    · exact rr false
    · cases b
      · exact hPb
      · exact (floor_iff_c t).2 hPb
  · refine h.2 true (justified_c true) ⟨fun P hP hPf => ?_, _, List.mem_cons_self .., true_lottery,
      false_fails_lottery⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl
    · exact true_lottery
    · exact tf true
    · exact rr true
    · exact (floor_iff_c t).1 hPf

end T1

namespace FWS

open MinCascadeModels.FW

theorem rights_all (l : Bool) : rights soc l := rights_of_holds fun _ _ => trivial

theorem floor_needed :
    true ∈ orderMin soc inst.competent inst.lift 0 ∧
      true ∉ undom [VeiledProtects soc, WeighedFreedomStrict soc inst.competent inst.lift, rights soc] (J soc) := by
  refine ⟨⟨justified_all true, fun b _ => ?_⟩, fun h => ?_⟩
  · cases b
    · exact not_dom_of_test (P := Floor soc 0)
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
        curt_floor free_not_floor
    · exact not_dom_self _ _
  · refine h.2 false (justified_all false) ⟨fun P hP _ => ?_, _,
      List.mem_cons_of_mem _ (List.mem_cons_self ..), free_passes2, curt_fails2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl
    · exact passes1 false
    · exact free_passes2
    · exact rights_all false

end FWS

end Lex.StepsMin

#print axioms Lex.StepsMin.undom_erase_const
#print axioms Lex.StepsMin.undom_drop_const
#print axioms Lex.StepsMin.first_superfluous
#print axioms Lex.StepsMin.orderAsStated_eq_orderMin
#print axioms Lex.StepsMin.step4_superfluous_of_premise
#print axioms Lex.StepsMin.step6_removes_nothing
#print axioms Lex.StepsMin.Ind.second_needed
#print axioms Lex.StepsMin.Ind.step4_needed
#print axioms Lex.StepsMin.W4S.step1_needed
#print axioms Lex.StepsMin.W4S.step1_needed_text
#print axioms Lex.StepsMin.T2.step2_needed
#print axioms Lex.StepsMin.T2.tie_clause_needed
#print axioms Lex.StepsMin.T1.preference_excuse_needed
#print axioms Lex.StepsMin.T1.consent_clause_needed
#print axioms Lex.StepsMin.FWS.floor_needed
