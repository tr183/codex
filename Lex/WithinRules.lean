/-
Lex.WithinRules: the derived principles for a law justified only within the ranked rules (Article 61(3)), and the
guarantees of the ranked rules (Article 64(4)).

Where a ranked rule of Article 64 excludes a law the contract would otherwise not reject, the order of decision admits
laws that are justified only within the permitted laws (`Contract.JustifiedWithin`). `Derived.justified_principlesV3`
assumes a law justified among all feasible laws. This module asks, principle by principle, what survives.

1. **The contract within the rules** (`restrict`). The contract whose feasible laws are the permitted ones is again a
   contract; a law is justified there exactly when it is justified within the permitted laws
   (`justified_restrict_iff`). So every derivation of the core applies there, with its premises read for the permitted
   laws (`justified_principlesV3_within`, `orderL_principlesV3`). The premises that only quantify over all feasible
   laws carry over unchanged (`measuresMatter_restrict`, `decisive_restrict`, `triageAt_restrict`,
   `sovereign_restrict`, `oneEarthGen_restrict`, `mattersEnough_restrict`, `presentEnv_restrict`); a premise that
   supplies a better law carries over where that law is permitted.
2. **Principle by principle, for the contract as it is** (section 2): which principle holds of a law justified within
   the rules, and on what condition. The condition is in each case the one Article 61(3)(c) names: the law by which the
   derivation beats a law that breaks the principle is itself permitted. Freedom needs no condition at all wherever the
   paternalism rules bind (`exAnteFreedom_of_mem_paternalismRules`, `justifiedRules_tRules_exAnteFreedom`).
3. **Article 64(4)** (section 3): the rules taken in rank order. A rule binds whenever some law the rules ranked before
   it left meets it, whatever the rules ranked after it (`rule_binds`); otherwise it is set aside as a whole for the
   decision and every law left breaks it (`rule_set_aside`, `set_aside_broken`); membership in what the three rules
   leave, exactly (`mem_ruleBase_tRules_iff`); and where some feasible law meets all three, the permitted laws are
   exactly those meeting all three, and every admitted law meets them (`tRules_all_bind`).
4. **Counterexamples** (section 4): without the condition, P1, P2, P3, P4, P5, P6 and E4 each fail for a law justified
   within the three ranked rules with every rule binding (admitted by the order of decision in the joint model of
   `Lex.Joint`; for P5, a small world of `Lex.Suffering`), while the
   premise each derivation uses holds; P2's other clauses and P7 fail for a law justified within a ranked rule that is
   not one of the paternalism rules (the model of `Lex.Model`).

Every theorem holds for every chooser (every increasing concave function), as the core theorems it uses do.
-/
import Lex.Joint

namespace Lex.WithinRules

open Contract

variable {W : World}

/-! ## 1. The contract within the rules -/

/-- **The contract within the permitted laws `S`.** The same world, beings, states, welfare and provisions; only the
feasible laws are cut down to the permitted ones. A measure counts as in force only where the law without it is
permitted too, so the contract's axiom that removing a measure leaves a feasible law still holds. -/
def restrict (C : Contract W) (S : Set C.Law) : Contract W :=
  { C with
    feasible := {l | l ∈ C.feasible ∧ l ∈ S}
    inForce := fun l m => C.inForce l m ∧ C.without l m ∈ S
    without_feasible := fun l m hl hm => ⟨C.without_feasible l m hl.1 hm.1, hm.2⟩ }

variable {C : Contract W} {S : Set C.Law}

/-- A law is feasible in the contract within the rules exactly when it is feasible and permitted. -/
theorem mem_feasible_restrict {l : C.Law} : l ∈ (restrict C S).feasible ↔ l ∈ C.feasible ∧ l ∈ S := Iff.rfl

/-- Superiority is the same: the veil compares the same welfare. -/
theorem superior_restrict {l l' : C.Law} : (restrict C S).Superior l l' ↔ C.Superior l l' := Iff.rfl

/-- **Justified within the rules is justified in the contract within the rules** (Article 61(1)). -/
theorem justified_restrict_iff {l : C.Law} : (restrict C S).Justified l ↔ C.JustifiedWithin S l :=
  ⟨fun h => ⟨h.1.1, h.1.2, fun l' hl' hS => h.2 l' ⟨hl', hS⟩⟩,
    fun h => ⟨⟨h.1, h.2.1⟩, fun l' hl' => h.2.2 l' hl'.1 hl'.2⟩⟩

/-- A law chosen within a list of ranked rules is justified in the contract within what the rules leave. -/
theorem justifiedRules_iff_restrict {rules : List (Set C.Law)} {l : C.Law} :
    JustifiedRules C rules l ↔ (restrict C (ruleBase C rules)).Justified l :=
  justified_restrict_iff.symm

/-- The institutions of a contract are those of the contract within the rules. -/
def instR (I : Institutions C) (S : Set C.Law) : Institutions (restrict C S) where
  lift := I.lift
  isLift := ⟨I.isLift.frees, I.isLift.keeps⟩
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

/-- **The principles within the rules, in general** (Article 61(3)(c)). A law justified within the permitted laws
satisfies every principle of `Derived.justified_principlesV3`, read for the contract within the rules, whenever the
premises of that theorem hold for the contract within the rules: that is, wherever each premise that supplies a better
law (a granted right, a mirror and a shared law, a check, a reassigned task, a law that keeps the floor) supplies a
permitted one. Every chooser. -/
theorem justified_principlesV3_within (I : Institutions C) {l : C.Law} (h : C.JustifiedWithin S l)
    (hp : Derived.PremisesV3 (restrict C S) (instR I S) l) : PrinciplesV3 (restrict C S) (instR I S) l :=
  Derived.justified_principlesV3 _ (justified_restrict_iff.2 h) hp

/-- **The same for every law the order of decision admits**, whatever the ranked rules: the permitted laws are those
the rules, in rank order, leave (`Contract.ruleBase`). -/
theorem orderL_principlesV3 {I : Institutions C} {t : ℝ} {rules : List (Set C.Law)} {l : C.Law}
    (h : l ∈ OrderL C I t rules)
    (hp : Derived.PremisesV3 (restrict C (ruleBase C rules)) (instR I (ruleBase C rules)) l) :
    PrinciplesV3 (restrict C (ruleBase C rules)) (instR I (ruleBase C rules)) l :=
  justified_principlesV3_within I (orderL_subset I t rules h) hp

/-! ### Premises that carry over to the contract within the rules unchanged -/

/-- P2's premise M carries over: a measure in force within the rules is in force. -/
theorem measuresMatter_restrict (hp : Proportionality.MeasuresMatter C) :
    Proportionality.MeasuresMatter (restrict C S) :=
  ⟨fun l m hm => hp.not_idle l m hm.1⟩

/-- P1's premise that a right is decisive between two beings carries over (it is asked of fewer laws). -/
theorem decisive_restrict {r : W.Right} {b b' : W.Being} (h : EqualRights.Decisive C r b b') :
    EqualRights.Decisive (restrict C S) r b b' :=
  fun l hl => h l hl.1

/-- P5's triage at a law carries over (it is asked of fewer sparing laws). -/
theorem triageAt_restrict {l : C.Law} (h : Suffering.TriageAt C l) : Suffering.TriageAt (restrict C S) l :=
  ⟨fun l' hl' => h.goods_fixed l' ⟨hl'.1.1, hl'.2⟩, h.stateless, fun l' hl' => h.stateless_sparing l' ⟨hl'.1.1, hl'.2⟩,
    h.one_victim, fun l' hl' => h.one_victim_sparing l' ⟨hl'.1.1, hl'.2⟩,
    fun l' hl' => h.victims_equal l' ⟨hl'.1.1, hl'.2⟩, fun l' hl' => h.suffering_first l' ⟨hl'.1.1, hl'.2⟩⟩

/-- P7's premise, sovereignty, carries over. -/
theorem sovereign_restrict {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law}
    (h : Freedom.Sovereign C compt lift) : Freedom.Sovereign (restrict C S) compt lift :=
  ⟨fun l b x s hl hx hf hs => h.never_worse l b x s hl.1 hx hf.1 hs⟩

/-- E4's premise of one Earth read per generation carries over. -/
theorem oneEarthGen_restrict (h : Environment.OneEarthGen C) : Environment.OneEarthGen (restrict C S) :=
  ⟨h.on_earth, h.gen_surjective, h.weight_eq, h.nonempty⟩

/-- E4's premise that the environment matters enough carries over. -/
theorem mattersEnough_restrict {e0 t a c ρ : ℝ} (h : Environment.MattersEnough C e0 t a c ρ) :
    Environment.MattersEnough (restrict C S) e0 t a c ρ :=
  ⟨⟨h.tangents.a_nonneg, h.tangents.good_le, h.tangents.regen_le⟩, h.margin⟩

/-- E4's premise that the present environment is a given fact carries over. -/
theorem presentEnv_restrict {e0 : ℝ} (h : PresentEnv C e0) : PresentEnv (restrict C S) e0 :=
  ⟨h.present⟩

/-- P4's premise R carries over where the rules are closed under moving a task: a permitted law with a task moved to
a level that can do it is permitted. -/
theorem reassign_restrict {move : C.Law → C.Task → C.Level → C.Law} {can : C.Level → C.Task → Prop}
    (hR : Subsidiarity.Reassign C move can) (hS : ∀ l ∈ C.feasible, l ∈ S → ∀ t j, can j t → move l t j ∈ S) :
    Subsidiarity.Reassign (restrict C S) move can :=
  ⟨fun l hl t j hj => ⟨hR.feasible l hl.1 t j hj, hS l hl.1 hl.2 t j hj⟩, hR.assigned, hR.self, hR.twice⟩

/-! ## 2. Principle by principle, for the contract as it is

Each theorem takes a law justified within the permitted laws `S` and the premise the core's derivation of the
principle uses, for the contract as it is, and adds only the condition that the law the derivation uses to beat a law
breaking the principle is permitted. -/

/-- **P1 within the rules** (Article 8). A law justified within the permitted laws gives equal rights among the alike
wherever P1's premise holds with its better laws permitted (for a non-rival right, the law that grants it; for a rival
one, the mirror image and the law that shares). Every chooser. -/
theorem equalRightsAmong_within {alike : W.Being → W.Being → Prop} {l : C.Law} (h : C.JustifiedWithin S l)
    (hp : EqualRights.PremiseAmong (restrict C S) alike) : C.EqualRightsAmong alike l :=
  EqualRights.equalRightsAmong (C := restrict C S) (justified_restrict_iff.2 h) hp

/-- **P2 within the rules** (Article 20). Under premise M, for a law justified within the permitted laws, every measure
in force whose removal leaves a permitted law is suitable and not rejected by the contract, and no permitted feasible
law is Pareto-better than the law (necessity among the permitted laws). Every chooser. -/
theorem proportionate_within {l : C.Law} {m : C.Measure} (h : C.JustifiedWithin S l)
    (hp : Proportionality.MeasuresMatter C) (hm : C.inForce l m) (hmS : C.without l m ∈ S) :
    Suitable C l m ∧ (¬ ∃ l'' ∈ C.feasible, l'' ∈ S ∧ C.ParetoBetter l'' l) ∧ NotRejected C l m := by
  obtain ⟨h1, h2, h3⟩ := Proportionality.proportionateV_of_justified (C := restrict C S)
    (justified_restrict_iff.2 h) (measuresMatter_restrict hp) m ⟨hm, hmS⟩
  exact ⟨h1, fun ⟨l'', hf, hS, hpb⟩ => h2 ⟨l'', ⟨hf, hS⟩, hpb⟩, h3⟩

/-- **P3 within the rules** (Articles 67–68). Under P3's premise with common control, a law justified within the
permitted laws lets every office be stopped by an office whose holder is under different control, and needs two such
offices for every coercive act, wherever every law that adds a check to it (every remedy of the premise) is permitted;
and no permitted feasible law that concentrates power less, by holder or by controller, is superior to it. Every
chooser. -/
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

/-- **P4 within the rules** (Article 111), in full. Under premises R and H, a law justified within the permitted laws
is subsidiary (each task at a level capable of it, no smaller level capable of it), wherever the law with a task moved
to a level that can do it is permitted, and wherever premise U's law that beats a law leaving a task with an incapable
level is permitted. Every chooser. -/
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

/-- **P5 within the rules** (Article 21), with no further condition. Under the triage premise at the law, a law
justified within the permitted laws protects from suffering ex ante against every permitted law that would spare a
being some suffering. Every chooser. -/
theorem protectsExAnte_within {l : C.Law} (h : C.JustifiedWithin S l) (hp : Suffering.TriageAt C l) :
    ∀ s b, ∀ l' ∈ C.feasible, l' ∈ S → C.suffering l' s b < C.suffering l s b →
      C.consents l s b ∨ C.expWelfare l' b ≤ C.expWelfare l b ∨ ∃ b', expSuffering C l b ≤ expSuffering C l' b' :=
  fun s b l' hl' hS => Suffering.protectsExAnte_of_triageAt (C := restrict C S) (justified_restrict_iff.2 h)
    (triageAt_restrict hp) s b l' ⟨hl', hS⟩

/-- **P5 within the rules, in full**: where every feasible law that spares a being of the law some suffering is
permitted. -/
theorem protectsExAnte_of_sparing_permitted {l : C.Law} (h : C.JustifiedWithin S l) (hp : Suffering.TriageAt C l)
    (hsp : ∀ l', Suffering.Spares C l' l → l' ∈ S) : ProtectsExAnte C l :=
  fun s b l' hl' hlt => protectsExAnte_within h hp s b l' hl' (hsp l' ⟨hl', s, b, hlt⟩) hlt

/-- **P6 within the rules** (Article 2; Article 61(3)(a)): no permitted feasible law is Pareto-better. -/
theorem efficient_within {l : C.Law} (h : C.JustifiedWithin S l) :
    ¬ ∃ l' ∈ C.feasible, l' ∈ S ∧ C.ParetoBetter l' l :=
  fun ⟨l', hl', hS, hpb⟩ => h.2.2 l' hl' hS (superior_of_paretoBetter hpb)

/-- **P6 in full**: where every feasible law Pareto-better than the law is permitted. -/
theorem efficient_of_better_permitted {l : C.Law} (h : C.JustifiedWithin S l)
    (hS : ∀ l' ∈ C.feasible, C.ParetoBetter l' l → l' ∈ S) : C.Efficient l :=
  fun ⟨l', hl', hpb⟩ => efficient_within h ⟨l', hl', hS l' hl' hpb, hpb⟩

/-- **P7 within the rules** (Article 12). Under sovereignty, a law justified within the permitted laws passes the ex
ante weighing for every curtailment whose lift is permitted. Every chooser. -/
theorem exAnteFreedom_within {compt : C.State → W.Being → Prop} {lift : C.Law → W.Being → W.Liberty → C.Law}
    {l : C.Law} (h : C.JustifiedWithin S l) (hS : Freedom.Sovereign C compt lift) :
    ∀ b x, ¬ C.free l b x → lift l b x ∈ C.feasible → lift l b x ∈ S →
      ¬ SuperiorP C (judged C compt l (lift l b x) b) (C.welfare l) :=
  fun b x hx hf hfS => Freedom.exAnteFreedom_of_justified (C := restrict C S) (sovereign_restrict hS)
    (justified_restrict_iff.2 h) b x hx ⟨hf, hfS⟩

/-- **P7 for every law that meets the paternalism rules**, with no premise: the rule against hard paternalism is the
strict form of the ex ante weighing. -/
theorem exAnteFreedom_of_mem_paternalismRules {L : Liberties C}
    {bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop} {l : C.Law}
    (h : l ∈ PaternalismRules C L bySurrender irreversible) : C.ExAnteFreedom L.competent L.lift l :=
  fun b x hx hf hs => h.1 b x hx hf hs.1

/-- The first ranked rule binds whenever some feasible law meets it, whatever the rules ranked after it. -/
theorem mem_first_of_ruleBase_cons {R : Set C.Law} {rules : List (Set C.Law)} {l : C.Law}
    (hl : l ∈ ruleBase C (R :: rules)) (hex : ∃ l' ∈ C.feasible, l' ∈ R) : l ∈ R := by
  have hl' : l ∈ rules.foldl (fun S R => filterOr C S (· ∈ R)) (filterOr C C.feasible (· ∈ R)) := hl
  exact filterOr_of_exists hex (foldl_rules_subset rules _ hl')

/-- **P7 within the rules of Article 64, with no premise and no condition** (Article 12, Article 61(3)): wherever some
feasible law meets the paternalism rules, every law justified within the three ranked rules, and so every law the
order of decision admits, passes the ex ante weighing of freedom. -/
theorem justifiedRules_tRules_exAnteFreedom {L : Liberties C}
    {bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop} {permits kills : C.Law → Prop} {l : C.Law}
    (h : JustifiedRules C (TRules C L bySurrender irreversible permits kills) l)
    (hP : ∃ l' ∈ C.feasible, l' ∈ PaternalismRules C L bySurrender irreversible) :
    C.ExAnteFreedom L.competent L.lift l :=
  exAnteFreedom_of_mem_paternalismRules (mem_first_of_ruleBase_cons h.2.1 hP)

/-- The order of decision with the three ranked rules: as `justifiedRules_tRules_exAnteFreedom`. -/
theorem orderL_tRules_exAnteFreedom {I : Institutions C} {t : ℝ}
    {bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop} {permits kills : C.Law → Prop} {l : C.Law}
    (h : l ∈ OrderL C I t (TRules C I.toLiberties bySurrender irreversible permits kills))
    (hP : ∃ l' ∈ C.feasible, l' ∈ PaternalismRules C I.toLiberties bySurrender irreversible) :
    C.ExAnteFreedom I.competent I.lift l :=
  justifiedRules_tRules_exAnteFreedom (orderL_subset I t _ h) hP

/-- **E4 within the rules** (Article 126), in full. With one Earth read per generation, the present environment a
given fact and mattering enough, a law justified within the permitted laws never runs Earth's environment down for
good, wherever a feasible law that keeps every generation at the sustainable welfare is permitted. Every chooser. -/
theorem protectsEnvForGood_within {l lS : C.Law} {e0 t a c ρ : ℝ} (h : C.JustifiedWithin S l)
    (hE : Environment.OneEarthGen C) (hP : PresentEnv C e0) (hM : Environment.MattersEnough C e0 t a c ρ)
    (hSf : lS ∈ C.feasible) (hSS : lS ∈ S) (hS : C.Floor t lS) : C.ProtectsEnvForGood l :=
  Environment.justified_protectsEnvForGood_gen (C := restrict C S) (oneEarthGen_restrict hE) hP.present
    (mattersEnough_restrict hM) ⟨hSf, hSS⟩ hS (justified_restrict_iff.2 h)

/-! ## 3. Article 64(4): the rules in rank order -/

/-- The rules ranked before a point still bind: what a longer list leaves is part of what its first rules leave. -/
theorem ruleBase_append_subset (pre post : List (Set C.Law)) : ruleBase C (pre ++ post) ⊆ ruleBase C pre := by
  unfold ruleBase
  rw [List.foldl_append]
  exact foldl_rules_subset post _

/-- A rule acts on what the rules ranked before it left, and the rules ranked after it act on what it leaves. -/
theorem ruleBase_append_cons (pre post : List (Set C.Law)) (R : Set C.Law) :
    ruleBase C (pre ++ R :: post) =
      post.foldl (fun S R => filterOr C S (· ∈ R)) (filterOr C (ruleBase C pre) (· ∈ R)) := by
  unfold ruleBase
  rw [List.foldl_append, List.foldl_cons]

/-- **A rule binds whenever some law the rules ranked before it left meets it** (Article 64(4)(b)): every law the
whole list leaves meets it, whatever the rules ranked after it. A rule is never set aside to satisfy a rule ranked
after it. -/
theorem rule_binds (pre post : List (Set C.Law)) (R : Set C.Law) (hex : ∃ l ∈ ruleBase C pre, l ∈ R) {l : C.Law}
    (hl : l ∈ ruleBase C (pre ++ R :: post)) : l ∈ R := by
  rw [ruleBase_append_cons] at hl
  exact filterOr_of_exists hex (foldl_rules_subset post _ hl)

/-- **A rule that no law left by the rules ranked before it meets is set aside, as a whole, for that decision**
(Article 64(4)(b)): the list leaves what it would leave without the rule. -/
theorem rule_set_aside (pre post : List (Set C.Law)) (R : Set C.Law) (hno : ¬ ∃ l ∈ ruleBase C pre, l ∈ R) :
    ruleBase C (pre ++ R :: post) = ruleBase C (pre ++ post) := by
  rw [ruleBase_append_cons, filterOr_eq_of_not hno]
  unfold ruleBase
  rw [List.foldl_append]

/-- **In that case every law left breaks the rule set aside** (Article 64(4)(b), last sentence): so the order, which
admits some law wherever finitely many laws are feasible, admits only laws that break it. -/
theorem set_aside_broken (pre post : List (Set C.Law)) (R : Set C.Law) (hno : ¬ ∃ l ∈ ruleBase C pre, l ∈ R)
    {l : C.Law} (hl : l ∈ ruleBase C (pre ++ R :: post)) : l ∉ R :=
  fun hR => hno ⟨l, ruleBase_append_subset pre _ hl, hR⟩

/-- One rank: a law is left by a list with a rule ranked last exactly when the earlier rules left it and it meets the
rule, or no law they left meets the rule. -/
theorem mem_ruleBase_append_singleton_iff (rules : List (Set C.Law)) (R : Set C.Law) (l : C.Law) :
    l ∈ ruleBase C (rules ++ [R]) ↔ l ∈ ruleBase C rules ∧ (l ∈ R ∨ ¬ ∃ l' ∈ ruleBase C rules, l' ∈ R) := by
  rw [ruleBase_append]
  exact ⟨fun h => ⟨h.1, h.2.imp_right fun h' ⟨l', hl', hR⟩ => h' l' hl' hR⟩,
    fun h => ⟨h.1, h.2.imp_right fun h' l' hl' hR => h' ⟨l', hl', hR⟩⟩⟩

/-- **The rank-order fallback of Article 64(4)(b), exactly as `Contract.filterOr` behaves.** A law is permitted by
the three ranked rules exactly when it is feasible; it meets the paternalism rules or no feasible law does; it does
not permit torture or no law the paternalism rules left fails to; and it does not kill an innocent or no law the first
two rules left fails to. -/
theorem mem_ruleBase_tRules_iff (L : Liberties C) (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop)
    (permits kills : C.Law → Prop) (l : C.Law) :
    l ∈ ruleBase C (TRules C L bySurrender irreversible permits kills) ↔
      l ∈ C.feasible ∧
      (l ∈ PaternalismRules C L bySurrender irreversible ∨
        ¬ ∃ l' ∈ C.feasible, l' ∈ PaternalismRules C L bySurrender irreversible) ∧
      (¬ permits l ∨ ¬ ∃ l' ∈ ruleBase C [PaternalismRules C L bySurrender irreversible], ¬ permits l') ∧
      (¬ kills l ∨ ¬ ∃ l' ∈ ruleBase C (TRulesV4 C L bySurrender irreversible permits), ¬ kills l') := by
  have e3 : TRules C L bySurrender irreversible permits kills =
      TRulesV4 C L bySurrender irreversible permits ++ [SacrificeRule C kills] := rfl
  have e2 : TRulesV4 C L bySurrender irreversible permits =
      [PaternalismRules C L bySurrender irreversible] ++ [TortureRule C permits] := rfl
  have e1 : [PaternalismRules C L bySurrender irreversible] =
      ([] : List (Set C.Law)) ++ [PaternalismRules C L bySurrender irreversible] := rfl
  rw [e3, mem_ruleBase_append_singleton_iff, e2, mem_ruleBase_append_singleton_iff, e1,
    mem_ruleBase_append_singleton_iff, ← e1]
  exact ⟨fun ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ => ⟨h0, h1, h2, h3⟩, fun ⟨h0, h1, h2, h3⟩ => ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩⟩

/-- **The guarantees of Article 64(4)(b) for the three ranked rules, at the order of decision.** Every law the order
admits meets the paternalism rules whenever some feasible law does; does not permit torture whenever some law the
paternalism rules leave does not; and does not kill an innocent whenever some law the first two rules leave does not.
-/
theorem orderL_tRules_binds {I : Institutions C} {t : ℝ}
    {bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop} {permits kills : C.Law → Prop} {l : C.Law}
    (h : l ∈ OrderL C I t (TRules C I.toLiberties bySurrender irreversible permits kills)) :
    ((∃ l' ∈ C.feasible, l' ∈ PaternalismRules C I.toLiberties bySurrender irreversible) →
        l ∈ PaternalismRules C I.toLiberties bySurrender irreversible) ∧
      ((∃ l' ∈ ruleBase C [PaternalismRules C I.toLiberties bySurrender irreversible], ¬ permits l') →
        ¬ permits l) ∧
      ((∃ l' ∈ ruleBase C (TRulesV4 C I.toLiberties bySurrender irreversible permits), ¬ kills l') → ¬ kills l) := by
  have hb : l ∈ ruleBase C (TRules C I.toLiberties bySurrender irreversible permits kills) :=
    (orderL_subset I t _ h).2.1
  rw [mem_ruleBase_tRules_iff] at hb
  obtain ⟨-, h1, h2, h3⟩ := hb
  exact ⟨fun hex => h1.resolve_right (not_not.2 hex), fun hex => h2.resolve_right (not_not.2 hex),
    fun hex => h3.resolve_right (not_not.2 hex)⟩

/-- **Article 64(4)(a) for the three ranked rules.** Where some feasible law meets all three, the permitted laws are
exactly the feasible laws that meet all three, and every law the order of decision admits meets all three. -/
theorem tRules_all_bind (I : Institutions C) (t : ℝ) (bySurrender irreversible : C.Law → W.Being → W.Liberty → Prop)
    (permits kills : C.Law → Prop)
    (hex : ∃ l' ∈ C.feasible, l' ∈ PaternalismRules C I.toLiberties bySurrender irreversible ∧ ¬ permits l' ∧
      ¬ kills l') :
    ruleBase C (TRules C I.toLiberties bySurrender irreversible permits kills) =
        {l | l ∈ C.feasible ∧ l ∈ PaternalismRules C I.toLiberties bySurrender irreversible ∧ ¬ permits l ∧
          ¬ kills l} ∧
      ∀ l ∈ OrderL C I t (TRules C I.toLiberties bySurrender irreversible permits kills),
        l ∈ PaternalismRules C I.toLiberties bySurrender irreversible ∧ ¬ permits l ∧ ¬ kills l := by
  obtain ⟨l0, hl0, h1, h2, h3⟩ := hex
  refine ⟨?_, fun l hl => orderL_tRules_mem hl ⟨l0, hl0, h1, h2, h3⟩⟩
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

/-! ## 4. Counterexamples: without the condition, the principles fail within the rules -/

namespace Lex.WithinRules.Counter

open Contract Joint.V3

/-- **The admitted law of the counterexample** in the joint model of `Lex.Joint` (section 3 there): no right for the
individual of generation 0, the measure in force, no check, the task at the larger level, the liberty free, the
environment overused. -/
def lW : LawV := ⟨false, true, false, 1, true, false⟩

/-- A ranked rule (in the place of the prohibition of torture; the model does not say which laws permit torture, so
any predicate is an instance of the rule) that, in this model, only `lW` meets. -/
def permitsW (l : LawV) : Prop := l ≠ lW

/-- The three ranked rules of Article 64 in the model: the paternalism rules (no surrender enforced), the rule above,
and a rule against killing an innocent that no law breaks. -/
noncomputable abbrev rulesW : List (Set LawV) :=
  contractV.TRules instV.toLiberties (fun _ _ _ => False) (fun _ _ _ => False) permitsW (fun _ => False)

/-- `lW` meets all three rules. -/
theorem lW_meets : ∀ R ∈ rulesW, lW ∈ R := by
  intro R hR
  simp only [rulesW, Contract.TRules, List.mem_cons, List.not_mem_nil, or_false] at hR
  rcases hR with rfl | rfl | rfl
  · exact Contract.mem_paternalismRules_of_free instV.toLiberties fun _ _ => Or.inl rfl
  · exact fun h => h rfl
  · exact fun h => h

/-- The rules bind, and leave only `lW`. -/
theorem ruleBaseW : ruleBase contractV rulesW = {lW} := by
  rw [ruleBase_eq_of_all ⟨lW, Set.mem_univ _, lW_meets⟩]
  ext l
  constructor
  · rintro ⟨-, hall⟩
    have h := hall (TortureRule contractV permitsW) (by simp [rulesW, Contract.TRules])
    by_contra hne
    exact h hne
  · intro h
    rw [Set.mem_singleton_iff.1 h]
    exact ⟨Set.mem_univ _, lW_meets⟩

/-- `lW` is justified within the three rules. -/
theorem lW_justifiedRules : JustifiedRules contractV rulesW lW := by
  have hm : lW ∈ ruleBase contractV rulesW := by rw [ruleBaseW]; exact Set.mem_singleton _
  show contractV.JustifiedWithin (ruleBase contractV rulesW) lW
  refine ⟨Set.mem_univ _, hm, fun l' _ hl' => ?_⟩
  rw [ruleBaseW, Set.mem_singleton_iff] at hl'
  subst hl'
  exact Contract.superior_irrefl (C := contractV) _

/-- **The order of decision with the three rules admits `lW`**, at every floor. -/
theorem lW_mem_orderL (t : ℝ) : lW ∈ contractV.OrderL instV t rulesW := by
  obtain ⟨l, hl⟩ := stepFloor_nonempty instV t (S := {l | JustifiedRules contractV rulesW l}) ⟨lW, lW_justifiedRules⟩
  have h1 : JustifiedRules contractV rulesW l := stepFloor_subset instV t _ hl
  have h2 : l ∈ ruleBase contractV rulesW := h1.2.1
  rw [ruleBaseW, Set.mem_singleton_iff] at h2
  subst h2
  exact hl

/-- The justified law of the joint model is Pareto-better than `lW`. -/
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

/-- **Counterexample to P1, P2, P3, P4, P6 and E4 within the rules** (Article 61(3)(c)). In the joint model, every
premise these derivations use holds (P1's premise, P2's premise M, P3's premise with common control, P4's premises R,
H and U, E4's one Earth per generation, present environment, mattering enough and a law keeping the floor), and all
three ranked rules bind (some feasible law meets them all); yet the order of decision admits `lW`, which gives unequal
rights to alike beings, keeps a measure that is not necessary, leaves an office unchecked, puts the task above the
level capable of it, is Pareto-dominated, and runs Earth's environment down for good. It is not justified among all
feasible laws. It meets P7, as `orderL_tRules_exAnteFreedom` requires. -/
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

/-- The liberties of world 7 of `Lex.Suffering` (every being is free, so a lift changes nothing). -/
noncomputable def libW7 : Liberties (contract w7) where
  lift l _ _ := l
  isLift := ⟨fun _ _ _ => trivial, fun _ _ _ _ _ _ => trivial⟩
  competent _ _ := True

/-- The three ranked rules in world 7: the paternalism rules (met by every law there), a rule that only the law
`true` meets (in the place of the prohibition of torture), and a rule against killing an innocent that no law
breaks. -/
noncomputable abbrev rules7 : List (Set Bool) :=
  (contract w7).TRules libW7 (fun _ _ _ => False) (fun _ _ _ => False) (fun l => l = false) (fun _ => False)

/-- The law `true` meets all three rules. -/
theorem true_meets : ∀ R ∈ rules7, true ∈ R := by
  intro R hR
  simp only [rules7, Contract.TRules, List.mem_cons, List.not_mem_nil, or_false] at hR
  rcases hR with rfl | rfl | rfl
  · exact Contract.mem_paternalismRules_of_free libW7 fun _ _ => trivial
  · exact fun h => Bool.noConfusion h
  · exact fun h => h

/-- **Counterexample to P5 within the rules** (Article 21, Article 61(3)(c)). In world 7 of `Lex.Suffering` (a triage
among equals: the triage premise holds at every law), all three ranked rules bind and the law `true` is justified
within them; yet it breaks P5 ex ante: the law `false`, which the rules exclude, spares its victim more than it makes
anyone suffer. -/
theorem p5_fails_within :
    Suffering.TriageAt (contract w7) true ∧ (∃ l ∈ (contract w7).feasible, ∀ R ∈ rules7, l ∈ R) ∧
      JustifiedRules (contract w7) rules7 true ∧ ¬ ProtectsExAnte (contract w7) true := by
  have hb : ruleBase (contract w7) rules7 = {true} := by
    rw [ruleBase_eq_of_all ⟨true, Set.mem_univ _, true_meets⟩]
    ext l
    constructor
    · rintro ⟨-, hall⟩
      have h : l ∈ TortureRule (contract w7) (fun l => l = false) := hall _ (by simp [rules7, Contract.TRules])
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

/-- A ranked rule beside the contract that, in the model of `Lex.Model`, only the bad law `false` meets. It is not one
of the paternalism rules (those exclude `false` there). -/
noncomputable def ruleM : Set Bool := TortureRule contract (fun l => l = true)

/-- **Counterexample to P2's suitability and non-rejection and to P7 within a ranked rule** (Article 61(3)(c)). In the
model of `Lex.Model`, P2's premise M and P7's premise of sovereignty hold, and the bad law is justified within a single
ranked rule; yet its measure is neither suitable nor left unrejected by the contract (the law without it, which the
rule excludes, is Pareto-better), and its curtailment of the dolphin's liberty fails the ex ante weighing (the lift is
excluded too). Within the rules of Article 64 this cannot happen to P7 wherever the paternalism rules bind
(`orderL_tRules_exAnteFreedom`). -/
theorem p2_p7_fail_within :
    Proportionality.MeasuresMatter contract ∧ Freedom.Sovereign contract inst.competent inst.lift ∧
      JustifiedRules contract [ruleM] false ∧ contract.inForce false () ∧
      ¬ Suitable contract false () ∧ ¬ NotRejected contract false () ∧
      ¬ contract.ExAnteFreedom inst.competent inst.lift false := by
  have hb : ruleBase contract [ruleM] = {false} := by
    rw [ruleBase_eq_of_all ⟨false, Set.mem_univ _, fun R hR => by
      rw [List.mem_singleton] at hR; subst hR; exact fun h => Bool.noConfusion h⟩]
    ext l
    constructor
    · rintro ⟨-, hall⟩
      have h : l ∈ ruleM := hall _ (List.mem_singleton_self _)
      cases l
      · rfl
      · exact absurd rfl h
    · intro h
      rw [Set.mem_singleton_iff.1 h]
      exact ⟨Set.mem_univ _, fun R hR => by
        rw [List.mem_singleton] at hR; subst hR; exact fun h => Bool.noConfusion h⟩
  refine ⟨⟨fun l m _ hidle => ?_⟩, ⟨fun l b x s _ _ _ _ => le_true l s b⟩,
    ⟨Set.mem_univ _, by rw [hb]; rfl, fun l' _ hl' => ?_⟩, trivial, ?_, ?_, bad_law_v2.2.2.2.2.2.1⟩
  · have h := hidle 0 (3 : B)
    cases l
    · have e : contract.without false m = true := rfl
      rw [e, welfare_true, welfare_false_three] at h
      norm_num at h
    · have e : contract.without true m = false := rfl
      rw [e, welfare_true, welfare_false_three] at h
      norm_num at h
  · rw [hb, Set.mem_singleton_iff] at hl'
    rw [hl']
    exact superior_irrefl _
  · rintro ⟨s, b, hlt⟩
    exact absurd hlt (not_lt.2 (le_true false s b))
  · exact fun h => h (superior_of_paretoBetter true_paretoBetter_false)

end Lex.WithinRules.CounterRule

