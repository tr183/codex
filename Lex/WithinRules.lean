import Lex.Joint

namespace Lex.WithinRules

open Contract

variable {W : World}

def restrict (C : Contract W) (S : Set C.Law) : Contract W :=
  { C with
    feasible := {l | l ∈ C.feasible ∧ l ∈ S}
    inForce := fun l m => C.inForce l m ∧ C.without l m ∈ S
    without_feasible := fun l m hl hm => ⟨C.without_feasible l m hl.1 hm.1, hm.2⟩ }

variable {C : Contract W} {S : Set C.Law}

theorem mem_feasible_restrict {l : C.Law} : l ∈ (restrict C S).feasible ↔ l ∈ C.feasible ∧ l ∈ S := Iff.rfl

theorem superior_restrict {l l' : C.Law} : (restrict C S).Superior l l' ↔ C.Superior l l' := Iff.rfl

theorem justified_restrict_iff {l : C.Law} : (restrict C S).Justified l ↔ C.JustifiedWithin S l :=
  ⟨fun h => ⟨h.1.1, h.1.2, fun l' hl' hS => h.2 l' ⟨hl', hS⟩⟩,
    fun h => ⟨⟨h.1, h.2.1⟩, fun l' hl' => h.2.2 l' hl'.1 hl'.2⟩⟩

theorem justifiedRules_iff_restrict {rules : List (Set C.Law)} {l : C.Law} :
    JustifiedRules C rules l ↔ (restrict C (ruleBase C rules)).Justified l :=
  justified_restrict_iff.symm

structure LiftsWithin (I : Institutions C) (S : Set C.Law) : Prop where
  exact : ∀ l b x, ¬ C.free l b x → I.lift l b x ∈ (restrict C S).feasible →
    (restrict C S).ExactLift l b x (I.lift l b x)
  feasible_of_exact : ∀ l b x, l ∈ (restrict C S).feasible → ¬ C.free l b x → ∀ l' ∈ (restrict C S).feasible,
    (restrict C S).ExactLift l b x l' → I.lift l b x ∈ (restrict C S).feasible

theorem liftsWithin_univ (I : Institutions C) : LiftsWithin I Set.univ where
  exact l b x hx hf := by
    have e := I.exact l b x hx hf.1
    exact ⟨e.frees, e.free_else, e.holds_eq, e.checks_eq, e.needs_eq, e.assigned_eq,
      fun m => and_congr (e.inForce_eq m) Iff.rfl⟩
  feasible_of_exact l b x hl hx l' hl' e := ⟨I.feasible_of_exact l b x hl.1 hx l' hl'.1
    ⟨e.frees, e.free_else, e.holds_eq, e.checks_eq, e.needs_eq, e.assigned_eq, fun m =>
      ⟨fun h => ((e.inForce_eq m).1 ⟨h, trivial⟩).1, fun h => ((e.inForce_eq m).2 ⟨h, trivial⟩).1⟩⟩, trivial⟩

theorem LiftsWithin.of_iff (I : Institutions C)
    (hS : ∀ l b x, ¬ C.free l b x → (I.lift l b x ∈ S ↔ l ∈ S))
    (hw : ∀ l b x m, ¬ C.free l b x → (C.without (I.lift l b x) m ∈ S ↔ C.without l m ∈ S))
    (hf : ∀ l b x, l ∈ C.feasible → I.lift l b x ∈ C.feasible) : LiftsWithin I S where
  exact l b x hx h := by
    have e := I.exact l b x hx h.1
    exact ⟨e.frees, e.free_else, e.holds_eq, e.checks_eq, e.needs_eq, e.assigned_eq,
      fun m => and_congr (e.inForce_eq m) (hw l b x m hx)⟩
  feasible_of_exact l b x hl hx _ _ _ := ⟨hf l b x hl.1, (hS l b x hx).2 hl.2⟩

def instR (I : Institutions C) (S : Set C.Law) (hL : LiftsWithin I S) : Institutions (restrict C S) where
  lift := I.lift
  isLift := ⟨I.isLift.frees, I.isLift.keeps⟩
  exact := hL.exact
  feasible_of_exact := hL.feasible_of_exact
  competent := I.competent
  holder := I.holder
  holder_actor := I.holder_actor
  move := I.move
  move_assigned := I.move_assigned
  can := I.can
  seat := I.seat
  Ann := I.Ann
  ann := I.ann
  owner := I.owner
  owner_member := I.owner_member

theorem justified_principlesV3_within (I : Institutions C) {l : C.Law} (h : C.JustifiedWithin S l)
    (hL : LiftsWithin I S) (hp : Derived.PremisesV3 (restrict C S) (instR I S hL) l) :
    PrinciplesV3 (restrict C S) (instR I S hL) l :=
  Derived.justified_principlesV3 _ (justified_restrict_iff.2 h) hp

theorem orderL_principlesV3 {I : Institutions C} {t : ℝ} {rules : List (Set C.Law)} {l : C.Law}
    (h : l ∈ OrderL C I t rules)
    (hL : LiftsWithin I (ruleBase C rules))
    (hp : Derived.PremisesV3 (restrict C (ruleBase C rules)) (instR I (ruleBase C rules) hL) l) :
    PrinciplesV3 (restrict C (ruleBase C rules)) (instR I (ruleBase C rules) hL) l :=
  justified_principlesV3_within I (orderL_subset I t rules h) hL hp

theorem measuresMatter_restrict (hp : Proportionality.MeasuresMatter C) :
    Proportionality.MeasuresMatter (restrict C S) :=
  ⟨fun l m hm => hp.not_idle l m hm.1⟩

theorem decisive_restrict {r : W.Right} {b b' : W.Being} (h : EqualRights.Decisive C r b b') :
    EqualRights.Decisive (restrict C S) r b b' :=
  fun l hl => h l hl.1

theorem triageAt_restrict {l : C.Law} (h : Suffering.TriageAt C l) : Suffering.TriageAt (restrict C S) l :=
  ⟨fun l' hl' => h.goods_fixed l' ⟨hl'.1.1, hl'.2⟩, h.stateless, fun l' hl' => h.stateless_sparing l' ⟨hl'.1.1, hl'.2⟩,
    h.one_victim, fun l' hl' => h.one_victim_sparing l' ⟨hl'.1.1, hl'.2⟩,
    fun l' hl' => h.victims_equal l' ⟨hl'.1.1, hl'.2⟩, fun l' hl' => h.suffering_first l' ⟨hl'.1.1, hl'.2⟩⟩

theorem sovereign_restrict {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law}
    (h : Freedom.Sovereign C compt lift) : Freedom.Sovereign (restrict C S) compt lift :=
  ⟨fun l b x s hl hx hf hs => h.never_worse l b x s hl.1 hx hf.1 hs⟩

theorem oneEarthGen_restrict (h : Environment.OneEarthGen C) : Environment.OneEarthGen (restrict C S) :=
  ⟨h.on_earth, h.gen_surjective, h.weight_eq, h.nonempty⟩

theorem mattersEnough_restrict {e0 t a c ρ : ℝ} (h : Environment.MattersEnough C e0 t a c ρ) :
    Environment.MattersEnough (restrict C S) e0 t a c ρ :=
  ⟨⟨h.tangents.a_nonneg, h.tangents.good_le, h.tangents.regen_le⟩, h.margin⟩

theorem presentEnv_restrict {e0 : ℝ} (h : PresentEnv C e0) : PresentEnv (restrict C S) e0 :=
  ⟨h.present⟩

theorem reassign_restrict {move : C.Law → C.Task → C.Level → C.Law} {can : C.Level → C.Task → Prop}
    (hR : Subsidiarity.Reassign C move can) (hS : ∀ l ∈ C.feasible, l ∈ S → ∀ t j, can j t → move l t j ∈ S) :
    Subsidiarity.Reassign (restrict C S) move can :=
  ⟨fun l hl t j hj => ⟨hR.feasible l hl.1 t j hj, hS l hl.1 hl.2 t j hj⟩, hR.assigned, hR.self, hR.twice⟩

theorem equalRightsAmong_within {alike : W.Being → W.Being → Prop} {l : C.Law} (h : C.JustifiedWithin S l)
    (hp : EqualRights.PremiseAmong (restrict C S) alike) : C.EqualRightsAmong alike l :=
  EqualRights.equalRightsAmong (C := restrict C S) (justified_restrict_iff.2 h) hp

theorem proportionate_within {l : C.Law} {m : C.Measure} (h : C.JustifiedWithin S l)
    (hp : Proportionality.MeasuresMatter C) (hm : C.inForce l m) (hmS : C.without l m ∈ S) :
    Suitable C l m ∧ (¬ ∃ l'' ∈ C.feasible, l'' ∈ S ∧ C.ParetoBetter l'' l) ∧ NotRejected C l m := by
  obtain ⟨h1, h2, h3⟩ := Proportionality.proportionateV_of_justified (C := restrict C S)
    (justified_restrict_iff.2 h) (measuresMatter_restrict hp) m ⟨hm, hmS⟩
  exact ⟨h1, fun ⟨l'', hf, hS, hpb⟩ => h2 ⟨l'', ⟨hf, hS⟩, hpb⟩, h3⟩

theorem checked_within {holder : C.Office → W.Being} {K : Control C} {l : C.Law} (h : C.JustifiedWithin S l)
    (hp : Checks.CheckPremiseC C holder K)
    (hrep : ∀ l', l' ∈ C.feasible → Checks.Remedy C holder l l' → l' ∈ S) :
    (∀ o, ∃ o', ¬ K.Same (holder o') (holder o) ∧ C.checks l o' o) ∧
    (∀ a, C.coercive a → ∃ o o', ¬ K.Same (holder o) (holder o') ∧ o ∈ C.needs l a ∧ o' ∈ C.needs l a) ∧
    (∀ d, ¬ ∃ l' ∈ C.feasible, l' ∈ S ∧ C.LessConcentrated d l' l ∧ C.Superior l' l) ∧
    (∀ d (H : Finset (W.Being ⊕ W.Entity)),
      ¬ ∃ l' ∈ C.feasible, l' ∈ S ∧ LessConcentratedC C K H d l' l ∧ C.Superior l' l) := by
  refine ⟨fun o => ?_, fun a ha => ?_, fun d ⟨l', hl', hS, _, hs⟩ => h.2.2 l' hl' hS hs,
    fun d H ⟨l', hl', hS, _, hs⟩ => h.2.2 l' hl' hS hs⟩
  · by_contra hn
    obtain ⟨l', hl', R, -, -, hw, hpr⟩ := hp.office l h.1 o hn
    exact h.2.2 l' hl' (hrep l' hl' R) (R.superior hpr hw)
  · by_contra hn
    obtain ⟨l', hl', R, -, -, hw, hpr⟩ := hp.act l h.1 a ha hn
    exact h.2.2 l' hl' (hrep l' hl' R) (R.superior hpr hw)

theorem subsidiaryCapable_within {move : C.Law → C.Task → C.Level → C.Law} {can : C.Level → C.Task → Prop}
    {l : C.Law} (h : C.JustifiedWithin S l) (hR : Subsidiarity.Reassign C move can)
    (hH : Subsidiarity.DevolutionC C move can)
    (hU : ∀ t, ¬ Capable C move can (C.assigned l t) t → ∃ l' ∈ C.feasible, l' ∈ S ∧ C.Superior l' l)
    (hmove : ∀ t j, can j t → move l t j ∈ S) : C.SubsidiaryCapable move can l := by
  intro t
  have h1 : Capable C move can (C.assigned l t) t := by
    by_contra hn
    obtain ⟨l', hl', hS, hs⟩ := hU t hn
    exact h.2.2 l' hl' hS hs
  refine ⟨h1, fun j hj hjc => ?_⟩
  obtain ⟨φ, hφ, hev⟩ := hH.gain l h.1 t j _ hj hjc h1.2.1
  have hsup : C.Superior (move l t j) (move l t (C.assigned l t)) := ⟨hjc.2.2 l h.1 _ hj h1.2.1, φ, hφ, hev⟩
  exact h.2.2 _ (hR.feasible l h.1 t j hjc.2.1) (hmove t j hjc.2.1)
    (superior_of_superior_of_prefers hsup (hR.prefers_self l t))

theorem protectsExAnte_within {l : C.Law} (h : C.JustifiedWithin S l) (hp : Suffering.TriageAt C l) :
    ∀ s b, ∀ l' ∈ C.feasible, l' ∈ S → C.suffering l' s b < C.suffering l s b →
      C.consents l s b ∨ C.expWelfare l' b ≤ C.expWelfare l b ∨
        ∃ b', expSuffering C l b' < expSuffering C l' b' ∧ expSuffering C l b ≤ expSuffering C l' b' :=
  fun s b l' hl' hS => Suffering.protectsExAnte_of_triageAt (C := restrict C S) (justified_restrict_iff.2 h)
    (triageAt_restrict hp) s b l' ⟨hl', hS⟩

theorem protectsExAnte_of_sparing_permitted {l : C.Law} (h : C.JustifiedWithin S l) (hp : Suffering.TriageAt C l)
    (hsp : ∀ l', Suffering.Spares C l' l → l' ∈ S) : ProtectsExAnte C l :=
  fun s b l' hl' hlt => protectsExAnte_within h hp s b l' hl' (hsp l' ⟨hl', s, b, hlt⟩) hlt

theorem efficient_within {l : C.Law} (h : C.JustifiedWithin S l) :
    ¬ ∃ l' ∈ C.feasible, l' ∈ S ∧ C.ParetoBetter l' l :=
  fun ⟨l', hl', hS, hpb⟩ => h.2.2 l' hl' hS (superior_of_paretoBetter hpb)

theorem efficient_of_better_permitted {l : C.Law} (h : C.JustifiedWithin S l)
    (hS : ∀ l' ∈ C.feasible, C.ParetoBetter l' l → l' ∈ S) : C.Efficient l :=
  fun ⟨l', hl', hpb⟩ => efficient_within h ⟨l', hl', hS l' hl' hpb, hpb⟩

theorem exAnteFreedom_within {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law}
    {l : C.Law} (h : C.JustifiedWithin S l) (hS : Freedom.Sovereign C compt lift) :
    ∀ b x, ¬ C.free l b x → lift l b x ∈ C.feasible → lift l b x ∈ S →
      ¬ SuperiorP C (judged C compt l (lift l b x) b) (C.welfare l) :=
  fun b x hx hf hfS => Freedom.exAnteFreedom_of_justified (C := restrict C S) (sovereign_restrict hS)
    (justified_restrict_iff.2 h) b x hx ⟨hf, hfS⟩

theorem exAnteFreedom_of_mem_paternalismRules {L : Liberties C}
    {bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop} {l : C.Law}
    (h : l ∈ PaternalismRules C L bySurrender irreversible) : C.ExAnteFreedom L.competent L.lift l :=
  fun b x hx hf hs => h.1 b x hx hf hs.1

theorem mem_first_of_ruleBase_cons {R : Set C.Law} {rules : List (Set C.Law)} {l : C.Law}
    (hl : l ∈ ruleBase C (R :: rules)) (hex : ∃ l' ∈ C.feasible, l' ∈ R) : l ∈ R := by
  have hl' : l ∈ rules.foldl (fun S R => filterOr C S (· ∈ R)) (filterOr C C.feasible (· ∈ R)) := hl
  exact filterOr_of_exists hex (foldl_rules_subset rules _ hl')

theorem justifiedRules_tRules_exAnteFreedom {L : Liberties C}
    {bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop} {permits kills : C.Law → Prop} {l : C.Law}
    (h : JustifiedRules C (TRulesV5 C L bySurrender irreversible permits kills) l)
    (hP : ∃ l' ∈ C.feasible, l' ∈ PaternalismRules C L bySurrender irreversible) :
    C.ExAnteFreedom L.competent L.lift l :=
  exAnteFreedom_of_mem_paternalismRules (mem_first_of_ruleBase_cons h.2.1 hP)

theorem orderL_tRules_exAnteFreedom {I : Institutions C} {t : ℝ}
    {bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop} {permits kills : C.Law → Prop} {l : C.Law}
    (h : l ∈ OrderL C I t (TRulesV5 C I.toLiberties bySurrender irreversible permits kills))
    (hP : ∃ l' ∈ C.feasible, l' ∈ PaternalismRules C I.toLiberties bySurrender irreversible) :
    C.ExAnteFreedom I.competent I.lift l :=
  justifiedRules_tRules_exAnteFreedom (orderL_subset I t _ h) hP

theorem protectsEnvForGood_within {l lS : C.Law} {e0 t a c ρ : ℝ} (h : C.JustifiedWithin S l)
    (hE : Environment.OneEarthGen C) (hP : PresentEnv C e0) (hM : Environment.MattersEnough C e0 t a c ρ)
    (hSf : lS ∈ C.feasible) (hSS : lS ∈ S) (hS : C.Floor t lS) : C.ProtectsEnvForGood l :=
  Environment.justified_protectsEnvForGood_gen (C := restrict C S) (oneEarthGen_restrict hE) hP.present
    (mattersEnough_restrict hM) ⟨hSf, hSS⟩ hS (justified_restrict_iff.2 h)

theorem ruleBase_append_subset (pre post : List (Set C.Law)) : ruleBase C (pre ++ post) ⊆ ruleBase C pre := by
  unfold ruleBase
  rw [List.foldl_append]
  exact foldl_rules_subset post _

theorem ruleBase_append_cons (pre post : List (Set C.Law)) (R : Set C.Law) :
    ruleBase C (pre ++ R :: post) =
      post.foldl (fun S R => filterOr C S (· ∈ R)) (filterOr C (ruleBase C pre) (· ∈ R)) := by
  unfold ruleBase
  rw [List.foldl_append, List.foldl_cons]

theorem rule_binds (pre post : List (Set C.Law)) (R : Set C.Law) (hex : ∃ l ∈ ruleBase C pre, l ∈ R) {l : C.Law}
    (hl : l ∈ ruleBase C (pre ++ R :: post)) : l ∈ R := by
  rw [ruleBase_append_cons] at hl
  exact filterOr_of_exists hex (foldl_rules_subset post _ hl)

theorem rule_set_aside (pre post : List (Set C.Law)) (R : Set C.Law) (hno : ¬ ∃ l ∈ ruleBase C pre, l ∈ R) :
    ruleBase C (pre ++ R :: post) = ruleBase C (pre ++ post) := by
  rw [ruleBase_append_cons, filterOr_eq_of_not hno]
  unfold ruleBase
  rw [List.foldl_append]

theorem set_aside_broken (pre post : List (Set C.Law)) (R : Set C.Law) (hno : ¬ ∃ l ∈ ruleBase C pre, l ∈ R)
    {l : C.Law} (hl : l ∈ ruleBase C (pre ++ R :: post)) : l ∉ R :=
  fun hR => hno ⟨l, ruleBase_append_subset pre _ hl, hR⟩

theorem mem_ruleBase_append_singleton_iff (rules : List (Set C.Law)) (R : Set C.Law) (l : C.Law) :
    l ∈ ruleBase C (rules ++ [R]) ↔ l ∈ ruleBase C rules ∧ (l ∈ R ∨ ¬ ∃ l' ∈ ruleBase C rules, l' ∈ R) := by
  rw [ruleBase_append]
  exact ⟨fun h => ⟨h.1, h.2.imp_right fun h' ⟨l', hl', hR⟩ => h' l' hl' hR⟩,
    fun h => ⟨h.1, h.2.imp_right fun h' l' hl' hR => h' ⟨l', hl', hR⟩⟩⟩

theorem mem_ruleBase_tRules_iff (L : Liberties C) (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop)
    (permits kills : C.Law → Prop) (l : C.Law) :
    l ∈ ruleBase C (TRulesV5 C L bySurrender irreversible permits kills) ↔
      l ∈ C.feasible ∧
      (l ∈ PaternalismRules C L bySurrender irreversible ∨
        ¬ ∃ l' ∈ C.feasible, l' ∈ PaternalismRules C L bySurrender irreversible) ∧
      (¬ permits l ∨ ¬ ∃ l' ∈ ruleBase C [PaternalismRules C L bySurrender irreversible], ¬ permits l') ∧
      (¬ kills l ∨ ¬ ∃ l' ∈ ruleBase C (TRulesV4 C L bySurrender irreversible permits), ¬ kills l') := by
  have e3 : TRulesV5 C L bySurrender irreversible permits kills =
      TRulesV4 C L bySurrender irreversible permits ++ [SacrificeRule C kills] := rfl
  have e2 : TRulesV4 C L bySurrender irreversible permits =
      [PaternalismRules C L bySurrender irreversible] ++ [TortureRule C permits] := rfl
  have e1 : [PaternalismRules C L bySurrender irreversible] =
      ([] : List (Set C.Law)) ++ [PaternalismRules C L bySurrender irreversible] := rfl
  rw [e3, mem_ruleBase_append_singleton_iff, e2, mem_ruleBase_append_singleton_iff, e1,
    mem_ruleBase_append_singleton_iff, ← e1]
  exact ⟨fun ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ => ⟨h0, h1, h2, h3⟩, fun ⟨h0, h1, h2, h3⟩ => ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩⟩

theorem orderL_tRules_binds {I : Institutions C} {t : ℝ}
    {bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop} {permits kills : C.Law → Prop} {l : C.Law}
    (h : l ∈ OrderL C I t (TRulesV5 C I.toLiberties bySurrender irreversible permits kills)) :
    ((∃ l' ∈ C.feasible, l' ∈ PaternalismRules C I.toLiberties bySurrender irreversible) →
        l ∈ PaternalismRules C I.toLiberties bySurrender irreversible) ∧
      ((∃ l' ∈ ruleBase C [PaternalismRules C I.toLiberties bySurrender irreversible], ¬ permits l') →
        ¬ permits l) ∧
      ((∃ l' ∈ ruleBase C (TRulesV4 C I.toLiberties bySurrender irreversible permits), ¬ kills l') → ¬ kills l) := by
  have hb : l ∈ ruleBase C (TRulesV5 C I.toLiberties bySurrender irreversible permits kills) :=
    (orderL_subset I t _ h).2.1
  rw [mem_ruleBase_tRules_iff] at hb
  obtain ⟨-, h1, h2, h3⟩ := hb
  exact ⟨fun hex => h1.resolve_right (not_not.2 hex), fun hex => h2.resolve_right (not_not.2 hex),
    fun hex => h3.resolve_right (not_not.2 hex)⟩

theorem tRules_all_bind (I : Institutions C) (t : ℝ) (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop)
    (permits kills : C.Law → Prop)
    (hex : ∃ l' ∈ C.feasible, l' ∈ PaternalismRules C I.toLiberties bySurrender irreversible ∧ ¬ permits l' ∧
      ¬ kills l') :
    ruleBase C (TRulesV5 C I.toLiberties bySurrender irreversible permits kills) =
        {l | l ∈ C.feasible ∧ l ∈ PaternalismRules C I.toLiberties bySurrender irreversible ∧ ¬ permits l ∧
          ¬ kills l} ∧
      ∀ l ∈ OrderL C I t (TRulesV5 C I.toLiberties bySurrender irreversible permits kills),
        l ∈ PaternalismRules C I.toLiberties bySurrender irreversible ∧ ¬ permits l ∧ ¬ kills l := by
  obtain ⟨l0, hl0, h1, h2, h3⟩ := hex
  refine ⟨?_, fun l hl => orderL_tRulesV5_mem hl ⟨l0, hl0, h1, h2, h3⟩⟩
  ext l
  rw [mem_ruleBase_tRules_iff]
  constructor
  · rintro ⟨h0, k1, k2, k3⟩
    have b1 : l ∈ PaternalismRules C I.toLiberties bySurrender irreversible :=
      k1.resolve_right (not_not.2 ⟨l0, hl0, h1⟩)
    have hl0b : l0 ∈ ruleBase C [PaternalismRules C I.toLiberties bySurrender irreversible] :=
      mem_ruleBase_of_all hl0 (by simpa using h1)
    have b2 : ¬ permits l := k2.resolve_right (not_not.2 ⟨l0, hl0b, h2⟩)
    have hl0b2 : l0 ∈ ruleBase C (TRulesV4 C I.toLiberties bySurrender irreversible permits) :=
      mem_ruleBase_of_all hl0 fun R hR => by
        simp only [TRulesV4, List.mem_cons, List.not_mem_nil, or_false] at hR
        rcases hR with rfl | rfl
        · exact h1
        · exact h2
    exact ⟨h0, b1, b2, k3.resolve_right (not_not.2 ⟨l0, hl0b2, h3⟩)⟩
  · rintro ⟨h0, b1, b2, b3⟩
    exact ⟨h0, Or.inl b1, Or.inl b2, Or.inl b3⟩

end Lex.WithinRules

namespace Lex.WithinRules.Counter

open Contract Joint.V3

def lW : LawV := ⟨false, true, false, 1, true, false⟩

def permitsW (l : LawV) : Prop := l ≠ lW

noncomputable abbrev rulesW : List (Set LawV) :=
  contractV.TRulesV5 instV.toLiberties (fun _ _ _ => False) (fun _ _ _ => False) permitsW (fun _ => False)

theorem lW_meets : ∀ R ∈ rulesW, lW ∈ R := by
  intro R hR
  simp only [rulesW, Contract.TRulesV5, List.mem_cons, List.not_mem_nil, or_false] at hR
  rcases hR with rfl | rfl | rfl
  · exact Contract.mem_paternalismRules_of_free instV.toLiberties fun _ _ => Or.inl rfl
  · exact fun h => h rfl
  · exact fun h => h

theorem ruleBaseW : ruleBase contractV rulesW = {lW} := by
  rw [ruleBase_eq_of_all ⟨lW, Set.mem_univ _, lW_meets⟩]
  ext l
  constructor
  · rintro ⟨-, hall⟩
    have h := hall (TortureRule contractV permitsW) (by simp [rulesW, Contract.TRulesV5])
    by_contra hne
    exact h hne
  · intro h
    rw [Set.mem_singleton_iff.1 h]
    exact ⟨Set.mem_univ _, lW_meets⟩

theorem lW_justifiedRules : JustifiedRules contractV rulesW lW := by
  have hm : lW ∈ ruleBase contractV rulesW := by rw [ruleBaseW]; exact Set.mem_singleton _
  show contractV.JustifiedWithin (ruleBase contractV rulesW) lW
  refine ⟨Set.mem_univ _, hm, fun l' _ hl' => ?_⟩
  rw [ruleBaseW, Set.mem_singleton_iff] at hl'
  subst hl'
  exact Contract.superior_irrefl (C := contractV) _

theorem lW_mem_orderL (t : ℝ) : lW ∈ contractV.OrderL instV t rulesW := by
  obtain ⟨l, hl⟩ := stepFloor_nonempty instV t (S := {l | JustifiedRules contractV rulesW l}) ⟨lW, lW_justifiedRules⟩
  have h1 : JustifiedRules contractV rulesW l := stepFloor_subset instV t _ hl
  have h2 : l ∈ ruleBase contractV rulesW := h1.2.1
  rw [ruleBaseW, Set.mem_singleton_iff] at h2
  subst h2
  exact hl

theorem star_paretoBetter_W : contractV.ParetoBetter lStar lW := by
  refine ⟨fun s b => ?_, 0, (0, false), ?_⟩
  · have h1 := sufV_nonneg lW s b
    have h0 : sufV lStar s b = 0 := suffering_star s b
    simp only [welfareV, h0]
    have h2 : envV false false b.1 ≤ envV true true b.1 := by
      rcases b with ⟨_ | _ | n, d⟩ <;> norm_num [envV, useV]
    simp only [lW, lStar] at h1 h2 ⊢
    linarith
  · norm_num [welfareV, sufV, penV, harmV, envV, useV, lW, lStar]

theorem principles_fail_within :
    EqualRights.PremiseAmong contractV (contractV.Alike lW) ∧ Proportionality.MeasuresMatter contractV ∧
      Checks.CheckPremiseC contractV instV.holder instV.toControl ∧
      Subsidiarity.Reassign contractV instV.move instV.can ∧ Subsidiarity.DevolutionC contractV instV.move instV.can ∧
      Subsidiarity.UnableC contractV instV.move instV.can ∧ Environment.OneEarthGen contractV ∧
      PresentEnv contractV 2 ∧ Environment.MattersEnough contractV 2 2 0 1 0 ∧
      (∃ lS ∈ contractV.feasible, contractV.Floor 2 lS) ∧
      (∃ l ∈ contractV.feasible, ∀ R ∈ rulesW, l ∈ R) ∧ lW ∈ contractV.OrderL instV 2 rulesW ∧
      ¬ contractV.Justified lW ∧
      ¬ contractV.EqualRightsAmong (contractV.Alike lW) lW ∧ ¬ contractV.ProportionateV lW ∧
      ¬ contractV.CheckedC instV.holder instV.toControl lW ∧
      ¬ contractV.SubsidiaryCapable instV.move instV.can lW ∧ ¬ contractV.Efficient lW ∧
      ¬ contractV.ProtectsEnvForGood lW ∧ contractV.ExAnteFreedom instV.competent instV.lift lW := by
  refine ⟨premiseAmong _, measuresMatter, checkPremiseC, reassign, devolution, unable, oneEarthGen, presentEnv,
    mattersEnough, ⟨lStar, Set.mem_univ _, floor_star⟩, ⟨lW, Set.mem_univ _, lW_meets⟩, lW_mem_orderL 2,
    fun h => h.2 lStar (Set.mem_univ _) (superior_of_paretoBetter star_paretoBetter_W), ?_, ?_, not_checkedC rfl,
    ?_, fun h => h ⟨lStar, Set.mem_univ _, star_paretoBetter_W⟩, not_forGood rfl,
    fun _ _ hx => absurd (Or.inl rfl) hx⟩
  · intro h
    have halike : contractV.Alike lW (0, false) (1, false) := ⟨rfl, fun _ _ => rfl⟩
    have h01 := (h () (0, false) (1, false) trivial trivial halike).2 (Or.inr (by decide))
    rcases h01 with h0 | h0
    · exact absurd h0 (by decide)
    · exact h0 rfl
  · intro h
    obtain ⟨-, hn, -⟩ := h () rfl
    exact hn ⟨lStar, Set.mem_univ _, star_paretoBetter_W⟩
  · intro h
    exact (h ()).2 0 (show (0 : Fin 2) < 1 by decide) (capable_all 0 ())

end Lex.WithinRules.Counter

namespace Lex.WithinRules.CounterP5

open Contract Suffering

noncomputable def libW7 : Liberties (contract w7) where
  lift l _ _ := l
  isLift := ⟨fun _ _ _ => trivial, fun _ _ _ _ _ _ => trivial⟩
  exact _ _ _ hx := absurd trivial hx
  feasible_of_exact _ _ _ _ hx := absurd trivial hx
  competent _ _ := True

noncomputable abbrev rules7 : List (Set Bool) :=
  (contract w7).TRulesV5 libW7 (fun _ _ _ => False) (fun _ _ _ => False) (fun l => l = false) (fun _ => False)

theorem true_meets : ∀ R ∈ rules7, true ∈ R := by
  intro R hR
  simp only [rules7, Contract.TRulesV5, List.mem_cons, List.not_mem_nil, or_false] at hR
  rcases hR with rfl | rfl | rfl
  · exact Contract.mem_paternalismRules_of_free libW7 fun _ _ => trivial
  · exact fun h => Bool.noConfusion h
  · exact fun h => h

theorem p5_fails_within :
    Suffering.TriageAt (contract w7) true ∧ (∃ l ∈ (contract w7).feasible, ∀ R ∈ rules7, l ∈ R) ∧
      JustifiedRules (contract w7) rules7 true ∧ ¬ ProtectsExAnte (contract w7) true := by
  have hb : ruleBase (contract w7) rules7 = {true} := by
    rw [ruleBase_eq_of_all ⟨true, Set.mem_univ _, true_meets⟩]
    ext l
    constructor
    · rintro ⟨-, hall⟩
      have h : l ∈ TortureRule (contract w7) (fun l => l = false) := hall _ (by simp [rules7, Contract.TRulesV5])
      cases l
      · exact absurd rfl h
      · rfl
    · intro h
      rw [Set.mem_singleton_iff.1 h]
      exact ⟨Set.mem_univ _, true_meets⟩
  refine ⟨w7_triage.triageAt (Set.mem_univ _), ⟨true, Set.mem_univ _, true_meets⟩,
    ⟨Set.mem_univ _, by rw [hb]; rfl, fun l' _ hl' => ?_⟩, ?_⟩
  · rw [hb, Set.mem_singleton_iff] at hl'
    rw [hl']
    exact superior_irrefl _
  · exact not_protectsExAnte w7 (l := true) (l' := false) (s := 0) (x := 0) (by norm_num [w7])
      (by norm_num [w7, Fin.sum_univ_two]) (fun y => by fin_cases y <;> norm_num [w7, Fin.sum_univ_two])

end Lex.WithinRules.CounterP5

namespace Lex.WithinRules.CounterRule

open Contract Model

noncomputable def ruleM : Set (Option Bool) := TortureRule contract (fun l => l ≠ some false)

theorem p2_p7_fail_within :
    Proportionality.MeasuresMatter contract ∧ Freedom.Sovereign contract inst.competent inst.lift ∧
      JustifiedRules contract [ruleM] false ∧ contract.inForce false () ∧
      ¬ Suitable contract false () ∧ ¬ NotRejected contract false () ∧
      ¬ contract.ExAnteFreedom inst.competent inst.lift false := by
  have hb : ruleBase contract [ruleM] = {(some false : Option Bool)} := by
    rw [ruleBase_eq_of_all ⟨some false, Set.mem_univ _, fun R hR => by
      rw [List.mem_singleton] at hR; subst hR; exact fun h => h rfl⟩]
    ext l
    constructor
    · rintro ⟨-, hall⟩
      have h : l ∈ ruleM := hall _ (List.mem_singleton_self _)
      exact not_not.1 h
    · intro h
      rw [Set.mem_singleton_iff.1 h]
      exact ⟨Set.mem_univ _, fun R hR => by
        rw [List.mem_singleton] at hR; subst hR; exact fun h => h rfl⟩
  refine ⟨⟨fun l m _ hidle => ?_⟩, ⟨fun l b x s _ _ _ _ => by
      show contract.welfare l s b ≤ contract.welfare (if l = some false then none else some true) s b
      split_ifs with hl
      · rw [hl]; exact none_paretoBetter_false.1 s b
      · exact le_true l s b⟩,
    ⟨Set.mem_univ _, by rw [hb]; rfl, fun l' _ hl' => ?_⟩, trivial, ?_, ?_, bad_law_v2.2.2.2.2.2.1⟩
  · rcases l with _ | _ | _
    · have h := hidle 0 (4 : B)
      have e : contract.without none m = some true := rfl
      rw [e, welfare_true, welfare_none_four] at h
      norm_num at h
    · have h := hidle 0 (3 : B)
      have e : contract.without (some false) m = some true := rfl
      rw [e, welfare_true, welfare_false_three] at h
      norm_num at h
    · have h := hidle 0 (3 : B)
      have e : contract.without (some true) m = some false := rfl
      rw [e, welfare_true, welfare_false_three] at h
      norm_num at h
  · rw [hb, Set.mem_singleton_iff] at hl'
    rw [hl']
    exact superior_irrefl _
  · rintro ⟨s, b, hlt⟩
    exact absurd hlt (not_lt.2 (le_true false s b))
  · exact fun h => h (superior_of_paretoBetter true_paretoBetter_false)

end Lex.WithinRules.CounterRule
