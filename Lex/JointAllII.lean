/-
Lex.JointAllII: one society for the core, the humans-only premises, bounded transfers for every finite group of the
individuals transfers reach, and every subject-module premise structure `Lex.JointAll` joined.

The society is `JointAllII.C₃` (`Lex.JointAllIISociety`): the joint society's laws, and each of them with transfers to
the individuals of generation 2 on (save the never-created child of generation 9), budget-balanced and within what the
society's laws give each of them. `jointAllII_consistent` proves, in that one society, with one set of institutions and
one justified law:
- everything `JointAll.jointAll_consistent` proves of `JointSociety.C₁` (the parties, CG and R, the core bundle, the
  order of decision with its three rules, the fund, the further shapes, premises C, NC and AW, the animal-use limit,
  and the premise structures of the exit premise, Profession, Remedies, the guardian check, premise H, abuse, an error
  against one being, the regulation premise, a sure loss and a fair price), each with the same bite;
- the bounded transfers premise (`Contract.BoundedTransfers`) for **every finite group** of the beings transfers reach,
  an infinite set of individuals; with bite: a transfer of 1/2 between the individuals of generations 3 and 4 is
  realised from the overusing law, and the global transfers premise fails for the same pair.

Statements about one of the joint society's own laws carry over unchanged (the society with transfers gives those laws the same
welfare, `welfare_inl`). What had to be proved again are the statements about every eligible law: the justified law
(`JointAllII.justified_star`), the core's premises (`JointAllII.premisesV3T`), the order of decision, the recount, and
premise NC.
-/
import Lex.JointAllIICore

open Finset Filter

namespace Lex.JointAllII

open JointSociety
open HumansOnly (AnimalConcern)

/-! ## Carrying statements about the joint society's own laws -/

theorem superior_inl {l l' : LawS} (h : C₁.Superior l l') : C₃.Superior (.inl l) (.inl l') := h

theorem paretoBetter_inl {l l' : LawS} (h : C₁.ParetoBetter l l') : C₃.ParetoBetter (.inl l) (.inl l') := h

/-- A law the joint society rejects, the society with transfers rejects too (it has every law the joint society has). -/
theorem not_justified_inl {l : LawS} (h : ¬ C₁.Justified l) : ¬ C₃.Justified (.inl l) :=
  fun hj => h ⟨hj.1, fun l' hl' => hj.2 (.inl l') hl'⟩

/-! ## Premise R: the recount, with transfers -/

/-- **Premise R**: the society with transfers is a recount of the society with transfers and one copy per lineage. -/
noncomputable def recountT : Population.Recount C₃ C₄ where
  law := Equiv.refl _
  feasible_iff _ := Iff.rfl
  state := Equiv.refl _
  prob_eq _ := rfl
  lin := Equiv.refl _
  standing_eq _ := rfl
  horizon T L := by
    constructor
    · rintro ⟨b, hb, h⟩
      exact ⟨linS b, hb, h⟩
    · rintro ⟨b, hb, h⟩
      have hL : b = L := h
      subst hL
      obtain ⟨n, c⟩ := b
      exact ⟨(n, if c then 1 else 0), hb, by cases c <;> simp [linS]⟩
  gen₁ := copiesShareGen
  gen₂ b b' h := by
    have e : b = b' := h
    rw [e]
  u x s L := welT x s L
  uniform₁ _ _ _ := rfl
  uniform₂ _ _ _ := rfl

/-! ## Premise NC, with transfers -/

/-- **Premise NC**: under a law whose base sustains the environment and protects animals, the individual of generation
9 is not created and counts at the level 3 (transfers do not reach it). -/
def ncT : Population.NeverCreated C₃ 3 where
  created x b := ¬ ((baseT x).sustain = true ∧ (baseT x).animal ≠ 0 ∧ b = (9, 0))
  absent x s b h := by
    obtain ⟨-, -, rfl⟩ := not_not.1 h
    rw [welfare_out (by simp [DB])]
    exact ncS.absent (baseT x) s (9, 0) h

theorem ncT_real : ¬ ncT.created (.inl lStar) (9, 0) ∧ ncT.created (.inl lDeplete) (9, 0) :=
  ⟨by simp [ncT, baseT, lStar], by simp [ncT, baseT, lDeplete, lStar]⟩

/-! ## The checks and the environment bite -/

theorem not_checkedT : ¬ C₃.CheckedC instT.holder instT.toControl (.inl lNoCheck) := by
  intro hc
  obtain ⟨o', -, h1 | h1⟩ := hc.1 0
  · exact absurd h1.2.2 (by simp [baseT, lNoCheck, lStar])
  · exact absurd h1.2 (by decide)

theorem not_forGoodT : ¬ C₃.ProtectsEnvForGood (.inl lDeplete) := not_forGood rfl

/-! ## Transfers for a group of one, and for no group of two in the global form -/

theorem transfersT_one : Contract.Transfers C₃ {(0, 0)} := fun l' hl' τ hτ =>
  ⟨l', hl', fun s b => by
    have h0 := hτ s
    rw [Finset.sum_singleton] at h0
    split_ifs with hb
    · rw [Finset.mem_singleton] at hb
      subst hb
      rw [h0, add_zero]
    · rw [add_zero]⟩

/-- **The global transfers premise holds for no group of two or more** (E4 bounds every welfare). -/
theorem transfersT_card {G : Finset (ℕ × Fin 3)} (hT : Contract.Transfers C₃ G) : G.card ≤ 1 :=
  JointAllBound.premisesV3_transfers_card premisesV3T hT

/-! ## Bounded transfers: the bite -/

/-- The pair of individuals of generations 3 and 4. -/
def G34 : Finset (ℕ × Fin 3) := {(3, 0), (4, 0)}

theorem G34_D : ∀ b ∈ G34, DB b := by
  intro b hb
  simp only [G34, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl <;> simp [DB]

theorem welS_deplete_3 (s : Fin 3) : welS lDeplete s (3, false) = 1 := by
  simp [welS, sufS, restS, harmS, penS, envS, useS, lDeplete, lStar]; norm_num

theorem welS_deplete_4 (s : Fin 3) : welS lDeplete s (4, false) = 1 := by
  simp [welS, sufS, restS, harmS, penS, envS, useS, lDeplete, lStar]; norm_num

/-- The overusing law without animal protection. -/
def lDeplete0 : LawS := {lDeplete with animal := 0}

theorem welS_deplete0_4 (s : Fin 3) : welS lDeplete0 s (4, false) = -1 := by
  simp [welS, sufS, restS, harmS, penS, envS, useS, lDeplete0, lDeplete, lStar]; norm_num

theorem welS_star_3 (s : Fin 3) : welS lStar s (3, false) = 3 := by
  show envS lStar.check lStar.animal lStar.sustain 3 - sufS lStar s (3, false) = 3
  rw [sufS_star]
  simp [envS, useS, lStar]

/-- The transfer of 1/2 from the individual of generation 4 to the individual of generation 3. -/
noncomputable def τ34 : Fin 3 → ℕ × Fin 3 → ℝ := fun _ b =>
  if b = (3, 0) then 1 / 2 else if b = (4, 0) then -(1 / 2) else 0

/-- **A transfer within reach is realised**: from the overusing law, the individual of generation 4 gives 1/2 to the
individual of generation 3 (welfares 1, 1 become 3/2, 1/2). -/
theorem transfer_realisedT :
    ∃ l'' ∈ C₃.feasible, Contract.WithTransfers C₃ G34 l'' (.inl lDeplete) τ34 := by
  refine boundedTransfers_D G34_D _ (show FeasT (.inl lDeplete) by simp [FeasT, lDeplete, lStar]) _
    (fun s => ?_) (fun s b hb => ?_)
  · rw [G34, Finset.sum_pair (by decide)]
    simp [τ34]
  · simp only [G34, Finset.mem_insert, Finset.mem_singleton] at hb
    have h3 : linS ((3, 0) : ℕ × Fin 3) = (3, false) := by simp [linS]
    have h4 : linS ((4, 0) : ℕ × Fin 3) = (4, false) := by simp [linS]
    rcases hb with rfl | rfl
    · refine Contract.withinReach_of_between (l₁ := .inl lDeplete) (l₂ := .inl lStar)
        (show FeasT (.inl lDeplete) by simp [FeasT, lDeplete, lStar]) star_feasibleT ?_ ?_
      · show welS lDeplete s (linS (3, 0)) ≤ welS lDeplete s (linS (3, 0)) + τ34 s (3, 0)
        simp [τ34]
      · show welS lDeplete s (linS (3, 0)) + τ34 s (3, 0) ≤ welS lStar s (linS (3, 0))
        rw [h3, welS_deplete_3, welS_star_3]; norm_num [τ34]
    · refine Contract.withinReach_of_between (l₁ := .inl lDeplete0) (l₂ := .inl lDeplete)
        (show FeasT (.inl lDeplete0) by simp [FeasT, lDeplete0, lDeplete, lStar])
        (show FeasT (.inl lDeplete) by simp [FeasT, lDeplete, lStar]) ?_ ?_
      · show welS lDeplete0 s (linS (4, 0)) ≤ welS lDeplete s (linS (4, 0)) + τ34 s (4, 0)
        rw [h4, welS_deplete0_4, welS_deplete_4]; norm_num [τ34]
      · show welS lDeplete s (linS (4, 0)) + τ34 s (4, 0) ≤ welS lDeplete s (linS (4, 0))
        norm_num [τ34]

theorem τ34_ne : τ34 0 (3, 0) ≠ 0 := by norm_num [τ34]

theorem not_transfers_G34 : ¬ Contract.Transfers C₃ G34 := fun hT => by
  have := transfersT_card hT
  rw [G34, Finset.card_pair (by decide)] at this
  omega

/-- The beings transfers reach are infinitely many: every individual of generation 10 on. -/
theorem DB_infinite : {b : ℕ × Fin 3 | DB b}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (n + 10, (0 : Fin 3))) ?_ ?_
  · intro m n h
    simpa using h
  · intro n
    show DB (n + 10, 0)
    refine ⟨rfl, by omega, by omega⟩

/-! ## The headline -/

/-- **One society for the core, the humans-only premises, bounded transfers for every finite group of the beings
transfers reach, and every subject-module premise structure `JointAll.jointAll_consistent` joined.** Everything of
`JointAll.jointAll_consistent`, in one society whose laws carry transfers, with: the bounded transfers premise for every
finite group of the beings of `D` (an infinite set of individuals); a realised nonzero transfer within a pair of `D`;
and the global transfers premise for no group of two or more. -/
def JointII (W : World) (C : Contract W) : Prop :=
    ∃ (I : Institutions C) (l : C.Law) (F : Fund C) (permits kills bansUse : C.Law → Prop)
      (h : W.Being) (hh : W.kind h = .human) (cap : W.Being → ℝ) (w : ℝ → ℝ) (l₀ l₁ : C.Law)
      (d : C.State → W.Being → ℝ) (G : Finset W.Being) (κ : C.State → ℝ) (host b : W.Being)
      (base : C.State → ℝ) (v : C.State → Fin 4 → ℝ) (go₀ : C.State → Fin 4 → Prop) (nv gv cv : W.Being → ℝ)
      (W₂ : World) (C₂ : Contract W₂) (R : Population.Recount C C₂) (D : Set W.Being),
      -- the parties: humans only, equal standing, lineages of copies
      (∀ a : W.Being, W.kind a = .human ∨ W.kind a = .merged) ∧ (∀ L L' : W.Lineage, C.standing L = C.standing L') ∧
      (∃ a a' : W.Being, a ≠ a' ∧ W.lineage a = W.lineage a' ∧ W.kind a = .merged ∧ copies a = 2) ∧
      -- premises CG and R
      Contract.CopiesShareGen W ∧ (∀ a : W₂.Being, W₂.kind a = .human ∨ W₂.kind a = .merged) ∧
      (∀ a : W₂.Being, copies a = 1) ∧ (∀ l' : C.Law, C₂.Justified (R.law l') ↔ C.Justified l') ∧
      -- the core
      C.Justified l ∧ Derived.PremisesV3 C I l ∧ BadMinority C ∧ F.victims.Nonempty ∧
      l ∈ C.OrderL I 2 (C.TRules I.toLiberties (fun _ _ _ => False) (fun _ _ _ => False) permits kills) ∧
      (∃ l' ∈ C.feasible, l' ∉ C.PaternalismRules I.toLiberties (fun _ _ _ => False) (fun _ _ _ => False)) ∧
      (∃ l' ∈ C.feasible, permits l') ∧ (∃ l' ∈ C.feasible, kills l') ∧
      (∀ l' ∈ C.OrderL I 2 (C.TRules I.toLiberties (fun _ _ _ => False) (fun _ _ _ => False) permits kills),
        l' ∈ C.PaternalismRules I.toLiberties (fun _ _ _ => False) (fun _ _ _ => False) ∧ ¬ permits l' ∧
          ¬ kills l') ∧
      (OpenVeil.ofContract C hh).Justified l ∧ ByCapacity C cap w ∧
      (∃ l' ∈ C.feasible, ¬ C.CheckedC I.holder I.toControl l') ∧
      (∃ l' ∈ C.feasible, ¬ C.ProtectsEnvForGood l') ∧
      Contract.Spares C l₀ l d ∧ ¬ C.Justified l₀ ∧ Contract.SocialCost C G l₀ l κ 1 0 ∧ Contract.Waste C G l₀ l ∧
      Contract.Tenancy C l₀ l host b ∧ Contract.Continues C ∧ Contract.BadTogether C h h ∧
      l ∈ C.OrderR I 2 (fun _ _ _ => False) (fun _ _ _ => False) (C.TortureRule permits ∩ C.SacrificeRule kills) ∧
      (∀ l' ∈ C.OrderR I 2 (fun _ _ _ => False) (fun _ _ _ => False) (C.TortureRule permits ∩ C.SacrificeRule kills),
        ¬ permits l' ∧ ¬ kills l') ∧
      Contract.Unharmed C l₀ l b ∧ C.ParetoBetter l l₀ ∧
      Contract.Alloc C G l₀ Finset.univ base v go₀ ∧ Contract.Alloc C G l Finset.univ base v (fun s i => 0 < v s i) ∧
      Contract.Sorting v (fun s i => 0 < v s i) ∧
      (∃ s, ∃ i ∈ (Finset.univ : Finset (Fin 4)), (go₀ s i ∧ ¬ 0 < v s i ∧ v s i < 0) ∨
        (0 < v s i ∧ ¬ go₀ s i ∧ 0 < v s i)) ∧
      Contract.RegressiveTransfer C G l₀ l 2 ∧
      Contract.Captured C h l l₁ nv gv cv ∧ cv host < gv host ∧
      Contract.Saving C l₀ l b (fun _ => 1) ∧ Contract.Costlier C G l₀ l (fun _ => 1) ∧
      Contract.Burns C G l₀ l (fun _ => 1) ∧ Contract.Transfers C G ∧
      (∃ l₂ : C.Law, Contract.OperatesAs C l₀ l₂ ∧ l₀ ≠ l₂ ∧ C.Superior l l₂) ∧
      -- premise C, between lineages and within one
      Corporations.ControlTogether C I.toControl ∧
      (∃ a a' : W.Being, I.toControl.Same a a' ∧ W.lineage a ≠ W.lineage a') ∧
      (∃ a a' : W.Being, I.toControl.Same a a' ∧ a ≠ a') ∧
      -- premise NC
      (∃ (N : Population.NeverCreated C 3) (lD : C.Law) (c : W.Being), W.kind c = .human ∧ ¬ N.created l c ∧
        N.created lD c ∧ (∀ s, C.welfare lD s c < 3) ∧ C.Superior l lD ∧ ¬ C.Justified lD) ∧
      -- premise AW
      (∃ (lN : C.Law) (cost concern : C.State → W.Being → ℝ), AnimalConcern C l lN cost concern ∧
        (∀ s a, cost s a ≤ concern s a) ∧ (∃ s a, cost s a < concern s a) ∧ (∃ s a, 0 < cost s a) ∧
        lN ∈ C.feasible ∧ C.Superior l lN ∧ ¬ C.Justified lN) ∧
      -- the animal-use limit, a domain limit on the eligible laws
      (∀ l' ∈ C.feasible, ¬ bansUse l') ∧ (∃ l', bansUse l' ∧ C.ParetoBetter l l') ∧
      -- subject modules (`JointSociety`)
      (∃ (lN : C.Law) (Rm : Finset W.Being) (e : ℝ) (base' loss : C.State → W.Being → ℝ),
        Contract.ExitCap C lN l Rm e base' loss ∧ 0 < e ∧ (∃ s, ∃ r ∈ Rm, e < loss s r) ∧ ¬ C.Justified lN) ∧
      (∃ (c v' : W.Being) (lA : C.Law), Profession.FutureHarm C c v' lA l ∧ ¬ C.Justified lA) ∧
      (∃ (cl : W.Being) (lB : C.Law), Profession.OwnerLiability C cl lB l ∧ ¬ C.Justified lB) ∧
      (∃ l' : C.Law, Remedies.Burdens C l l' ∧ ¬ C.Justified l') ∧
      (∃ (k t : W.Being) (lU : C.Law), Contract.GuardianCheck C k t lU l ∧ W.actor k ∧
        (∃ s, ¬ C.bad s k ∧ C.welfare lU s t = C.welfare l s t) ∧ ¬ C.Justified lU) ∧
      -- subject modules (`JointAll`)
      (∃ (k t : W.Being) (lA : C.Law), Contract.Harms C k t lA l ∧ W.actor k ∧ ¬ C.Justified lA) ∧
      (∃ (x y : W.Being) (lN : C.Law), Contract.Abuse C x y 0 2 lN l ∧ x ≠ y) ∧
      (∃ (y : W.Being) (err : C.State → Prop) (_ : DecidablePred err) (lW : C.Law),
        Contract.WrongedOnly C y 2 err lW l ∧ ∃ s, err s) ∧
      (∃ (G' : Finset W.Being) (lr : C.Law) (base : W.Being → ℝ) (y : C.State → ℝ),
        Contract.Regulation C G' l lr base 0 y ∧ ∃ s, y s < 0) ∧
      (∃ (lD : C.Law) (w V c : W.Being → ℝ), International.SureLoss C lD l w V c ∧ (∃ b, 0 < V b) ∧
        ¬ C.Justified lD) ∧
      (∃ (G' : Finset W.Being) (lU : C.Law) (v : W.Being → ℝ), Contract.Fair C G' lU l v ∧
        ∃ s b, C.welfare lU s b < C.welfare l s b) ∧
      -- bounded transfers, for every finite group of an infinite set of individuals
      D.Infinite ∧ (∀ a ∈ D, W.kind a = .human) ∧
      (∀ G' : Finset W.Being, (∀ a ∈ G', a ∈ D) → Contract.BoundedTransfers C G') ∧
      (∃ (G' : Finset W.Being) (lT : C.Law) (τ : C.State → W.Being → ℝ), (∀ a ∈ G', a ∈ D) ∧ G'.card = 2 ∧
        lT ∈ C.feasible ∧ (∃ s a, τ s a ≠ 0) ∧ (∃ l'' ∈ C.feasible, Contract.WithTransfers C G' l'' lT τ) ∧
        ¬ Contract.Transfers C G') ∧
      -- the global transfers premise: for no group of two or more
      (∀ G' : Finset W.Being, Contract.Transfers C G' → G'.card ≤ 1)

/-- **The society with transfers meets all of it.** -/
theorem jointII_C₃ : JointII socWorld C₃ :=
  ⟨instT, .inl lStar, fundT, permitsT, killsT, bansUseT, (0, 0), kind_ind 0, fun _ => 1, fun x => x / 2,
    .inl lNoRight, .inl lNoCheck, fun _ c => if c = (0, 0) then 1 else 0, {(0, 0)},
    fun s => C₃.welfare (.inl lStar) s (0, 0),
    (1, 0), (0, 0), fun _ => -2, fun _ _ => 1, fun _ i => provS lNoRight i, fun b => C₃.welfare (.inl lStar) 0 b,
    fun b => C₃.welfare (.inl lNoCheck) 1 b, fun b => C₃.welfare (.inl lNoCheck) 0 b, recWorld, C₄, recountT,
    {b | DB b},
    kind_all, fun _ _ => rfl, ⟨(0, 1), (0, 2), by decide, by simp [linS], by simp [kindS], copies_merged⟩,
    copiesShareGen, kind_rec, copies_rec, fun l' => recountT.justified_iff l',
    justified_star, premisesV3T, badMinorityT, fundT_victims, star_mem_orderLT,
    ⟨.inl lBad, by simp [FeasT, lBad, lStar], paternalism_bitesT⟩,
    ⟨.inl lNoCheck, by simp [FeasT, lNoCheck, lStar], rfl⟩,
    ⟨.inl {lStar with measure := false}, by simp [FeasT, lStar], rfl⟩,
    fun _ hl' => orderLT_binds hl', (OpenVeil.justified_ofContract C₃ _ (.inl lStar)).2 justified_star,
    { byCapacityS with },
    ⟨.inl lNoCheck, by simp [FeasT, lNoCheck, lStar], not_checkedT⟩,
    ⟨.inl lDeplete, by simp [FeasT, lDeplete, lStar], not_forGoodT⟩,
    { spares with }, not_justified_inl noRight_not_justified, { socialCost with }, { waste with },
    { tenancy with }, continues, Contract.BadTogether.refl _, star_mem_orderRT, fun _ hl' => orderR_meetsT hl',
    unharmed, paretoBetter_one, { alloc_noRight with }, { alloc_star with }, sorting, errs, { regressive with },
    { captured with }, captured_real,
    { saving with }, { costlier with }, { burns with }, transfersT_one,
    ⟨.inl lNoLiberty, operatesAs.1, fun h => operatesAs.2 (Sum.inl.inj h), superior_noLiberty⟩,
    controlTogetherS, ⟨(0, 0), (3, 0), sameS_real.1, sameS_real.2.1⟩,
    ⟨(1, 1), (1, 2), sameS_real.2.2.1, sameS_real.2.2.2⟩,
    ⟨ncT, .inl lDeplete, (9, 0), kind_ind 9, ncT_real.1, ncT_real.2, fun s => by
        show C₁.welfare lDeplete s (9, 0) < 3
        rw [deplete_child]; norm_num,
      nc_rejectsS.1, not_justified_inl nc_rejectsS.2⟩,
    ⟨.inl lNoProt, _, _, { concernS with },
      fun s b => show (if b.1 = 2 then (1 : ℝ) else 0) ≤ 2 by split_ifs <;> norm_num,
      ⟨0, (0, 0), by norm_num⟩, ⟨0, (2, 0), by norm_num⟩, noProt_feasible, aw_superior,
      not_justified_inl aw_rejects⟩,
    fun _ hl => hl.animal, ⟨.inl lBan, ban_limit.2.1, ban_limit.2.2⟩,
    ⟨.inl lNoExit, {(4, 0)}, 1, _, _, { exitCap with }, one_pos, ⟨0, (4, 0), Finset.mem_singleton_self _, by norm_num⟩,
      not_justified_inl exit_rejected⟩,
    ⟨(5, 0), (5, 1), .inl lNoWarn, { futureHarm with }, not_justified_inl futureHarm_rejected⟩,
    ⟨(6, 0), .inl lNoOwn, { ownerLiability with }, not_justified_inl ownerLiability_rejected⟩,
    ⟨.inl lBurden, { burdens with }, not_justified_inl (burdens.not_justified star_feasible)⟩,
    ⟨(8, 0), (8, 1), .inl lNoGuard, { guardianCheckS with }, rfl, ⟨0, guardian_bite.1, guardian_bite.2⟩,
      not_justified_inl guardian_rejected⟩,
    ⟨(8, 0), (8, 1), .inl lNoGuard, { JointAll.harmsS with }, rfl, not_justified_inl guardian_rejected⟩,
    ⟨(8, 0), (8, 1), .inl lNoGuard, { JointAll.abuseS with }, by decide⟩,
    ⟨(8, 1), fun s => s = 2, inferInstance, .inl lNoGuard, { JointAll.wrongedS with }, 2, rfl⟩,
    ⟨_, .inl lNoGuard, _, _, { JointAll.regulationS with }, 2, by norm_num⟩,
    ⟨.inl lNoGuard, _, _, _, { JointAll.sureLossS with }, ⟨(8, 1), by simp [linS]⟩,
      not_justified_inl guardian_rejected⟩,
    ⟨_, .inl lNoGuard, _, { JointAll.fairS with }, 2, (8, 1), JointAll.ward_loses⟩,
    DB_infinite, fun a ha => by
      obtain ⟨n, i⟩ := a
      obtain ⟨hi, -⟩ := ha
      simp only at hi
      subst hi
      exact kind_ind n,
    fun G' hG' => boundedTransfers_D hG',
    ⟨G34, .inl lDeplete, τ34, G34_D, by decide, by simp [FeasT, lDeplete, lStar], ⟨0, (3, 0), τ34_ne⟩,
      transfer_realisedT, not_transfers_G34⟩,
    fun _ hT => transfersT_card hT⟩

/-- **One society for the core, the humans-only premises, bounded transfers for every finite group of the beings
transfers reach, and every subject-module premise structure `JointAll.jointAll_consistent` joined** (`JointII`). -/
theorem jointAllII_consistent : ∃ (W : World) (C : Contract W), JointII W C :=
  ⟨socWorld, C₃, jointII_C₃⟩

end Lex.JointAllII
