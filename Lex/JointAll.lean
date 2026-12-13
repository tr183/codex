/-
Lex.JointAll: one society for as many subject modules' premise structures as can be joined, and the one that cannot.

`JointSociety.jointSociety_consistent` builds one society (`JointSociety.C₁`: in every generation an individual and a
merged being copied twice; twelve independent provisions; the justified law `lStar`) in which the core's premises, the
humans-only premises, copied lineages, CG, a recount R, AW, the animal-use limit and several subject modules' premise
structures hold at once. `jointAll_consistent` proves that the same society, with the same institutions and the same
justified law, also meets these premise structures, each with bite:

| premise structure | module | witness in the society |
|---|---|---|
| premise H, a law that harms where an actor is bad (`Contract.Harms`) | Treaties, Peace | `harmsS` |
| abuse by a bad actor (`Contract.Abuse`) | the core, Torts, Family | `abuseS` |
| an error against one being only (`Contract.WrongedOnly`) | Courts, Evidence | `wrongedS` |
| the regulation premise (`Contract.Regulation`), the outcome depending on the regulator's badness | MarketFailures, Regulation | `regulationS` |
| a sure loss against a lottery of losses (`International.SureLoss`) | Defence, International | `sureLossS` |
| each pays its own fair price (`Contract.Fair`) | Insurance, Torts | `fairS` |

The guardian provision of the society carries all six: the guardian (the individual of generation 8) is bad in state 2
and then harms both copies of the merged being of generation 8 (2 each); checking guardians prevents it.

**The transfers premise cannot be joined.** `JointAllBound.premisesV3_not_transfers`: wherever the core's premises
hold (`Derived.PremisesV3`, E4 among them), no group of two or more meets `Contract.Transfers`; in this society,
`transfers_card`. `BoundedTransfersHyp` names, as a local hypothesis, the bounded form such a premise can take (transfers
that keep every member within given bounds); a full `Contract.Transfers` implies it (`BoundedTransfersHyp.of_transfers`).
The society's laws are finitely many, so it carries no non-trivial transfers of either form: joining a bounded transfers
premise needs laws with a transfer component, which `Lex.JointAllII` adds.
-/
import Lex.JointSociety
import Lex.JointAllBound

open Finset Filter

namespace Lex.JointAll

open JointSociety
open HumansOnly (AnimalConcern)

/-! ## Bounded transfers, as a local hypothesis -/

open Classical in
/-- **Bounded transfers** (a local hypothesis; the general premise is `Contract.BoundedTransfers`):
every budget-balanced scheme of transfers among the members of `G` that keeps each member between `lo` and `hi` is
realised by an eligible law. -/
def BoundedTransfersHyp {W : World} (C : Contract W) (G : Finset W.Being) (lo hi : W.Being → ℝ) : Prop :=
  ∀ l' ∈ C.feasible, ∀ τ : C.State → W.Being → ℝ, (∀ s, ∑ b ∈ G, τ s b = 0) →
    (∀ s, ∀ b ∈ G, lo b ≤ C.welfare l' s b + τ s b ∧ C.welfare l' s b + τ s b ≤ hi b) →
      ∃ l'' ∈ C.feasible, Contract.WithTransfers C G l'' l' τ

/-- The transfers premise gives its bounded form, for every pair of bounds. -/
theorem BoundedTransfersHyp.of_transfers {W : World} {C : Contract W} {G : Finset W.Being}
    (h : Contract.Transfers C G) (lo hi : W.Being → ℝ) : BoundedTransfersHyp C G lo hi :=
  fun l' hl' τ hτ _ => h l' hl' τ hτ

/-- **In the society the transfers premise holds for no group of two or more** (E4 bounds every welfare). -/
theorem transfers_card {G : Finset (ℕ × Fin 3)} (hT : Contract.Transfers C₁ G) : G.card ≤ 1 :=
  JointAllBound.premisesV3_transfers_card premisesV3S hT

open Classical in
/-- **The same holds for the redistribution premise of one eligible law** (`Contract.Redistributable`): wherever the
present environment is given, no eligible law has every budget-balanced scheme within a group of two, one of them on
Earth, realised. -/
theorem not_redistributable {W : World} {C : Contract W} {e0 : ℝ} (hP : PresentEnv C e0) {G : Finset W.Being}
    {b₁ b₂ : W.Being} (h₁ : b₁ ∈ G) (h₂ : b₂ ∈ G) (hne : b₁ ≠ b₂) (hE : W.place b₁ = .earth) {l : C.Law}
    (s₀ : C.State) : ¬ Contract.Redistributable C G l := by
  intro hR
  set M := C.good b₁ (C.regen .earth (JointAllBound.envCap C e0 (W.gen b₁))) (JointAllBound.envCap C e0 (W.gen b₁))
  let t : C.State → ℝ := fun s => M + 1 - C.welfare l s b₁
  let τ : C.State → W.Being → ℝ := fun s b => (if b = b₁ then t s else 0) - (if b = b₂ then t s else 0)
  have hsum : ∀ s, ∑ b ∈ G, τ s b = 0 := fun s => by
    simp only [τ, Finset.sum_sub_distrib, Finset.sum_ite_eq', h₁, h₂, ite_true, sub_self]
  obtain ⟨l'', -, hw⟩ := hR τ hsum
  have e := hw s₀ b₁
  rw [if_pos h₁] at e
  have hτ : τ s₀ b₁ = t s₀ := by simp [τ, hne]
  rw [hτ] at e
  have hle := JointAllBound.welfare_le_cap hP l'' s₀ hE
  simp only [t] at e
  linarith

/-! ## The guardian provision, read six ways -/

/-- Under the justified law no being's welfare depends on the state. -/
theorem star_indep (s : Fin 3) (b : ℕ × Fin 3) : C₁.welfare lStar s b = C₁.welfare lStar 0 b := by
  simp only [welfare_def, welS, sufS_star]

/-- Without the guardian check, the merged being of generation 8 loses 2 in state 2; nobody else is touched. -/
theorem guard_eq (s : Fin 3) (b : ℕ × Fin 3) :
    C₁.welfare lNoGuard s b = C₁.welfare lStar s b - if s = 2 ∧ linS b = (8, true) then 2 else 0 := by
  simp only [welfare_def, welS_noGuard]

/-- The wards: the two copies of the merged being of generation 8. -/
theorem mem_ward (b : ℕ × Fin 3) : b ∈ ({(8, 1), (8, 2)} : Finset (ℕ × Fin 3)) ↔ linS b = (8, true) := by
  obtain ⟨n, i⟩ := b
  fin_cases i <;> simp [linS]

theorem bad_guardian {s : Fin 3} (hs : C₁.bad s (8, 0)) : s = 2 := by
  fin_cases s <;> simp_all [linS]

/-- **Premise H** (`Contract.Harms`): unchecked, the guardian harms its ward where it is bad. -/
theorem harmsS : Contract.Harms C₁ (8, 0) (8, 1) lNoGuard lStar :=
  ⟨guardianCheckS.ward_le, guardianCheckS.ward_lt, guardianCheckS.others⟩

/-- **Abuse by a bad actor** (`Contract.Abuse`): the bad guardian imposes 2 on its ward at no cost to itself (its gain
is malice, which the veil does not count). -/
theorem abuseS : Contract.Abuse C₁ (8, 0) (8, 1) 0 2 lNoGuard lStar where
  abuser s _ := by rw [guard_eq]; simp [linS]
  victim s hs := by
    obtain rfl := bad_guardian hs
    rw [guard_eq]; simp [linS]
  others s b _ _ _ := by rw [guard_eq]; split_ifs <;> norm_num
  good s b _ := by rw [guard_eq]; split_ifs <;> norm_num

/-- **An error against one being only** (`Contract.WrongedOnly`): the ward loses 2 in the state of error (state 2). -/
theorem wrongedS : Contract.WrongedOnly C₁ (8, 1) 2 (fun s => s = 2) lNoGuard lStar where
  wronged s := by
    rw [guard_eq]
    by_cases h : s = 2 <;> simp [h, linS]
  rest s b _ := by rw [guard_eq]; split_ifs <;> norm_num

/-- **The regulation premise** (`Contract.Regulation`): under the unregulated law (here the justified one) the wards get
their level whatever the state; under the other their outcome depends on the state, falling by 2 where the one who
decides for them is bad. -/
theorem regulationS : Contract.Regulation C₁ {(8, 1), (8, 2)} lStar lNoGuard (fun b => C₁.welfare lStar 0 b) 0
    (fun s => if s = 2 then -2 else 0) where
  market s b _ := by rw [star_indep, add_zero]
  regulated s b hb := by
    have hk := (mem_ward b).1 hb
    rw [guard_eq, star_indep s b]
    by_cases h : s = 2 <;> simp [h, hk] <;> ring
  outside s b hb := by
    have hk : ¬ linS b = (8, true) := fun h => hb ((mem_ward b).2 h)
    rw [guard_eq, if_neg (fun h => hk h.2), sub_zero]

/-- **A sure loss against a lottery of losses** (`International.SureLoss`): without the check a ward lives at its
level or 2 below it; with it, at its level for sure (a sure cost of 0, no more than the expected loss). -/
theorem sureLossS : International.SureLoss C₁ lNoGuard lStar (fun b => C₁.welfare lStar 0 b)
    (fun b => if linS b = (8, true) then 2 else 0) (fun _ => 0) where
  drafted s b := by
    rw [guard_eq, star_indep s b]
    by_cases h : s = 2 ∧ linS b = (8, true)
    · right; rw [if_pos h, if_pos h.2]
    · left; rw [if_neg h, sub_zero]
  V_nonneg b := by split_ifs <;> norm_num
  paid s b := by rw [star_indep, sub_zero]
  cost_le b := by split_ifs <;> norm_num
  fair b := Finset.sum_le_sum fun s _ => by
    rw [sub_zero, ← star_indep s b]
    exact mul_le_mul_of_nonneg_left (by rw [guard_eq]; split_ifs <;> norm_num) (C₁.prob_pos s).le

/-- **Each pays its own fair price** (`Contract.Fair`): the check gives each ward its level in every state, at least
its expected welfare without it. -/
theorem fairS : Contract.Fair C₁ {(8, 1), (8, 2)} lNoGuard lStar (fun b => C₁.welfare lStar 0 b) where
  sure s b _ := star_indep s b
  mean b _ := by
    unfold Contract.mass
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
      (by rw [guard_eq, ← star_indep s b]; split_ifs <;> norm_num) (C₁.prob_pos s).le
  others s b hb := by
    have hk : ¬ linS b = (8, true) := fun h => hb ((mem_ward b).2 h)
    rw [guard_eq, if_neg (fun h => hk h.2), sub_zero]

theorem ward_loses : C₁.welfare lNoGuard 2 (8, 1) < C₁.welfare lStar 2 (8, 1) := by
  rw [guard_eq]; simp [linS]

/-! ## The headline -/

/-- **One society for the core, the humans-only premises and the subject modules' premise structures joined so far.**
Everything of `JointSociety.jointSociety_consistent`, in the same society, with: premise H, abuse by a bad actor, an
error against one being only, the regulation premise, a sure loss against a lottery of losses, and each paying its own
fair price, each with bite; and the transfers premise for no group of two or more, which the core's premise E4 rules
out (`JointAllBound.premisesV3_not_transfers`). -/
theorem jointAll_consistent :
    ∃ (W : World) (C : Contract W) (I : Institutions C) (l : C.Law) (F : Fund C) (permits kills bansUse : C.Law → Prop)
      (h : W.Being) (hh : W.kind h = .human) (cap : W.Being → ℝ) (w : ℝ → ℝ) (l₀ l₁ : C.Law)
      (d : C.State → W.Being → ℝ) (G : Finset W.Being) (κ : C.State → ℝ) (host b : W.Being)
      (base : C.State → ℝ) (v : C.State → Fin 4 → ℝ) (go₀ : C.State → Fin 4 → Prop) (nv gv cv : W.Being → ℝ)
      (W₂ : World) (C₂ : Contract W₂) (R : Population.Recount C C₂),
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
      -- subject modules
      (∃ (lN : C.Law) (Rm : Finset W.Being) (e : ℝ) (base' loss : C.State → W.Being → ℝ),
        Contract.ExitCap C lN l Rm e base' loss ∧ 0 < e ∧ (∃ s, ∃ r ∈ Rm, e < loss s r) ∧ ¬ C.Justified lN) ∧
      (∃ (c v' : W.Being) (lA : C.Law), Profession.FutureHarm C c v' lA l ∧ ¬ C.Justified lA) ∧
      (∃ (cl : W.Being) (lB : C.Law), Profession.OwnerLiability C cl lB l ∧ ¬ C.Justified lB) ∧
      (∃ l' : C.Law, Remedies.Burdens C l l' ∧ ¬ C.Justified l') ∧
      (∃ (k t : W.Being) (lU : C.Law), Contract.GuardianCheck C k t lU l ∧ W.actor k ∧
        (∃ s, ¬ C.bad s k ∧ C.welfare lU s t = C.welfare l s t) ∧ ¬ C.Justified lU) ∧
      -- further subject modules (this module)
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
      -- the transfers premise: for no group of two or more
      (∀ G' : Finset W.Being, Contract.Transfers C G' → G'.card ≤ 1) :=
  ⟨socWorld, C₁, instS, lStar, fundS, permitsS, killsS, bansUse, (0, 0), kind_ind 0, fun _ => 1, fun x => x / 2,
    lNoRight, lNoCheck, fun _ c => if c = (0, 0) then 1 else 0, {(0, 0)}, fun s => C₁.welfare lStar s (0, 0),
    (1, 0), (0, 0), fun _ => -2, fun _ _ => 1, fun _ i => provS lNoRight i, fun b => C₁.welfare lStar 0 b,
    fun b => C₁.welfare lNoCheck 1 b, fun b => C₁.welfare lNoCheck 0 b, recWorld, C₂, recountS,
    kind_all, fun _ _ => rfl, ⟨(0, 1), (0, 2), by decide, by simp [linS], by simp [kindS], copies_merged⟩,
    copiesShareGen, kind_rec, copies_rec, fun l' => recountS.justified_iff l',
    justified_star, premisesV3S, badMinority, fund_victims, star_mem_orderLS,
    ⟨lBad, by simp [lBad, lStar], paternalism_bites.1⟩, torture_bites.1, sacrifice_bites.1,
    fun _ hl' => orderLS_binds hl', (OpenVeil.justified_ofContract C₁ _ lStar).2 justified_star, byCapacityS,
    checks_biteS, environment_biteS, spares, noRight_not_justified, socialCost, waste, tenancy, continues,
    Contract.BadTogether.refl _, star_mem_orderRS, fun _ hl' => orderR_meetsS hl',
    unharmed, paretoBetter_one, alloc_noRight, alloc_star, sorting, errs, regressive, captured, captured_real,
    saving, costlier, burns, transfers_one, ⟨lNoLiberty, operatesAs.1, operatesAs.2, superior_noLiberty⟩,
    controlTogetherS, ⟨(0, 0), (3, 0), sameS_real.1, sameS_real.2.1⟩,
    ⟨(1, 1), (1, 2), sameS_real.2.2.1, sameS_real.2.2.2⟩,
    ⟨ncS, lDeplete, (9, 0), kind_ind 9, ncS_real.1, ncS_real.2, fun s => by rw [deplete_child]; norm_num,
      nc_rejectsS.1, nc_rejectsS.2⟩,
    ⟨lNoProt, _, _, concernS, fun s b => show (if b.1 = 2 then (1 : ℝ) else 0) ≤ 2 by split_ifs <;> norm_num,
      ⟨0, (0, 0), by norm_num⟩, ⟨0, (2, 0), by norm_num⟩, noProt_feasible, aw_superior, aw_rejects⟩,
    ban_limit.1, ⟨lBan, ban_limit.2.1, ban_limit.2.2⟩,
    ⟨lNoExit, {(4, 0)}, 1, _, _, exitCap, one_pos, ⟨0, (4, 0), Finset.mem_singleton_self _, by norm_num⟩,
      exit_rejected⟩,
    ⟨(5, 0), (5, 1), lNoWarn, futureHarm, futureHarm_rejected⟩,
    ⟨(6, 0), lNoOwn, ownerLiability, ownerLiability_rejected⟩,
    ⟨lBurden, burdens, burdens.not_justified star_feasible⟩,
    ⟨(8, 0), (8, 1), lNoGuard, guardianCheckS, rfl, ⟨0, guardian_bite.1, guardian_bite.2⟩, guardian_rejected⟩,
    ⟨(8, 0), (8, 1), lNoGuard, harmsS, rfl, guardian_rejected⟩,
    ⟨(8, 0), (8, 1), lNoGuard, abuseS, by decide⟩,
    ⟨(8, 1), fun s => s = 2, inferInstance, lNoGuard, wrongedS, 2, rfl⟩,
    ⟨_, lNoGuard, _, _, regulationS, 2, by norm_num⟩,
    ⟨lNoGuard, _, _, _, sureLossS, ⟨(8, 1), by simp [linS]⟩, guardian_rejected⟩,
    ⟨_, lNoGuard, _, fairS, 2, (8, 1), ward_loses⟩,
    fun _ hT => transfers_card hT⟩

end Lex.JointAll
