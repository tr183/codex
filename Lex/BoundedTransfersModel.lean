/-
Lex.BoundedTransfersModel: transfers within reach are consistent with every premise of the core.

**The model** (`Lex.BoundedTransfersModel.contractB`). The world is `Environment.animalWorld`: in every generation `n`
an individual `(n, false)` (chance and standing 2/3, an actor and a party) and a dolphin `(n, true)` (1/3), all on
Earth; three states of chance 1, in state `s` the individuals of generations `s` mod 3 bad (as `Joint.V3`). Earth's
environment is 2 in every generation under every law: each generation takes 4, and it regrows to 6. A being makes of
its share `x` in the environment `e` the welfare `e + min x 2`; nobody suffers. Every being receives 2, except the two
beings of generation 0, the group `G0`: under the **ample** law (`lAmple`) each also receives 2, and under the **lean**
laws (`lean y`) the pair receives 2 between them, `1 + y s` and `1 - y s` with `y s` in `[-1, 1]` set by the law state
by state. So the pair's welfares are `4, 4` under the ample law and `3 + y s, 3 - y s` under a lean law.

**What it shows** (`premisesV3_boundedTransfers_consistent`). Every premise of the core v3 bundle
(`Derived.PremisesV3`) holds at the ample law, which is justified, and the bounded transfers premise holds for the
group of two `G0` (`boundedTransfers_G0`). It is not met vacuously: a lean law with a transfer of 1/2 from the dolphin
to the individual is realised (`transfer_realised`), and the bounded premise rejects every lean law in favour of the
ample one (`lean_not_justified`). The global transfers premise fails for the same group (`not_transfers_G0`: the
present environment is a given fact, `Contract.not_transfers_of_presentEnv`).

The model is small, and some premises hold in it vacuously (there is no measure, every office is checked by a holder
under different control, there is one level, no liberty is curtailed, nobody suffers); `Lex.Joint` gives the core's
premises with bite. What this model adds is a group of two meeting the bounded transfers premise beside all of them.
-/
import Lex.Joint
import Lex.BoundedTransfers

open Finset

namespace Lex.BoundedTransfersModel

open Environment (animalWorld kindA chanceA)

/-- **A law of the model**: whether the pair of generation 0 receives the ample share (`ample`), and otherwise how the
lean share is split between them in each state (`y s`, the part of the individual above 1, in `[-1, 1]`). -/
structure LawB where
  ample : Bool
  y : Fin 3 → Set.Icc (-1 : ℝ) 1

/-- What a being receives under a law: 2, except the pair of generation 0 under a lean law, `1 + y s` for the
individual and `1 - y s` for the dolphin. -/
noncomputable def shareB (l : LawB) (s : Fin 3) (b : ℕ × Bool) : ℝ :=
  if b = (0, false) then (if l.ample then 2 else 1 + (l.y s : ℝ))
  else if b = (0, true) then (if l.ample then 2 else 1 - (l.y s : ℝ)) else 2

theorem shareB_nonneg (l : LawB) (s : Fin 3) (b : ℕ × Bool) : 0 ≤ shareB l s b := by
  have h1 := (l.y s).2.1
  have h2 := (l.y s).2.2
  unfold shareB
  split_ifs <;> linarith

theorem shareB_le (l : LawB) (s : Fin 3) (b : ℕ × Bool) : shareB l s b ≤ 2 := by
  have h1 := (l.y s).2.1
  have h2 := (l.y s).2.2
  unfold shareB
  split_ifs <;> linarith

/-- The shares of a generation add up to at most 4. -/
theorem sum_pair_shareB (l : LawB) (s : Fin 3) (n : ℕ) :
    shareB l s (n, false) + shareB l s (n, true) ≤ 4 := by
  have h1 := (l.y s).2.1
  have h2 := (l.y s).2.2
  rcases n with _ | n
  · unfold shareB; cases l.ample <;> simp <;> linarith
  · unfold shareB; simp; norm_num

/-- **The contract of the model.** -/
noncomputable abbrev contractB : Contract animalWorld where
  Law := LawB
  feasible := Set.univ
  State := Fin 3
  states := Finset.univ
  mem_states := Finset.mem_univ
  prob _ := 1
  prob_pos _ := one_pos
  bad s b := b.2 = false ∧ b.1 % 3 = s.val
  bad_actor _ _ h := h.1
  some_bad s := ⟨(s.val, false), rfl, Nat.mod_eq_of_lt s.isLt⟩
  some_good s := ⟨(s.val + 1, false), rfl, fun h => by
    have h2 : (s.val + 1) % 3 = s.val := h.2
    have h3 := s.isLt
    omega⟩
  bad_possible b hb := ⟨⟨⟨b.1 % 3, Nat.mod_lt _ (by norm_num)⟩, hb, rfl⟩,
    ⟨⟨(b.1 + 1) % 3, Nat.mod_lt _ (by norm_num)⟩, fun h => by
      have h2 : b.1 % 3 = (b.1 + 1) % 3 := h.2
      omega⟩⟩
  bad_chance_eq b b' hb hb' := by
    replace hb : b.2 = false := hb
    replace hb' : b'.2 = false := hb'
    simp only [Finset.sum_filter, Fin.sum_univ_three]
    have h : b.1 % 3 = 0 ∨ b.1 % 3 = 1 ∨ b.1 % 3 = 2 := by omega
    have h' : b'.1 % 3 = 0 ∨ b'.1 % 3 = 1 ∨ b'.1 % 3 = 2 := by omega
    rcases h with h | h | h <;> rcases h' with h' | h' | h' <;> simp [h, h', hb, hb']
  chance := chanceA
  chance_pos b := by rcases b with ⟨n, _ | _⟩ <;> norm_num [chanceA]
  standing := chanceA
  standing_split L := by
    have h : (animalWorld.finite_lineage L).toFinset = {L} := by ext b; simp
    rw [h, Finset.sum_singleton]
  copies_equal b b' h := by rw [show b = b' from h]
  persons_equal b b' hb hb' := by
    rcases b with ⟨n, _ | _⟩ <;> rcases b' with ⟨n', _ | _⟩ <;> simp_all [kindA, chanceA]
  animal_lower b b' hb hb' := by
    rcases b with ⟨n, _ | _⟩ <;> rcases b' with ⟨n', _ | _⟩ <;> simp [kindA] at hb hb'
    norm_num [chanceA]
  welfare l s b := 2 + min (shareB l s b) 2 - 0
  suffering _ _ _ := 0
  share := shareB
  good _ x e := e + min x 2
  env _ _ _ _ := 2
  use _ _ _ _ := 4
  regen _ _ := 6
  suffering_nonneg _ _ _ := le_rfl
  suffering_sentient _ _ _ _ := rfl
  consents _ _ _ := False
  consents_party _ _ _ h := h.elim
  welfare_eq _ _ _ := rfl
  good_mono_share _ e x x' h := by
    show e + min x 2 ≤ e + min x' 2
    linarith [min_le_min_right 2 h]
  good_mono_env _ x e e' h := by
    show e + min x 2 ≤ e' + min x 2
    linarith
  use_nonneg _ _ _ _ := by norm_num
  env_nonneg _ _ _ _ := by norm_num
  env_step _ _ _ _ := by norm_num
  regen_mono _ _ _ _ := le_rfl
  share_nonneg := shareB_nonneg
  budget l s p n g hg := by
    have hsub : g ⊆ {(n, false), (n, true)} := by
      intro b hb
      obtain ⟨-, hn⟩ := hg b hb
      rcases b with ⟨m, _ | _⟩ <;> simp_all
    calc ∑ b ∈ g, shareB l s b ≤ ∑ b ∈ ({(n, false), (n, true)} : Finset (ℕ × Bool)), shareB l s b :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun b _ _ => shareB_nonneg l s b
      _ = shareB l s (n, false) + shareB l s (n, true) := Finset.sum_pair (by simp)
      _ ≤ 4 := sum_pair_shareB l s n
  Action := Unit
  act _ _ _ := ()
  payoffIf l s b _ := 2 + min (shareB l s b) 2 - 0
  malice _ _ _ := 0
  malice_nonneg _ _ _ := le_rfl
  malice_good _ _ _ _ := rfl
  payoff_act _ _ _ := (add_zero _).symm
  selfish _ _ := True
  self_interest _ _ _ _ _ _ := le_rfl
  mostly_selfish _ _ := by norm_num
  holds _ _ _ := True
  free _ _ _ := True
  Measure := Empty
  inForce _ _ := False
  without l _ := l
  without_feasible _ _ _ _ := Set.mem_univ _
  Office := Fin 2
  Act := Unit
  coercive _ := True
  checks _ o' o := o' ≠ o
  needs _ _ := Set.univ
  power _ _ _ _ := 0
  power_nonneg _ _ _ _ := le_rfl
  power_total _ _ _ _ := by simp
  Level := Unit
  Task := Unit
  smaller _ _ := False
  scope _ := Set.univ
  affected _ := Set.univ
  able _ _ := True
  assigned _ _ := ()
  smaller_scope _ _ h := h.elim
  smaller_irrefl _ h := h
  able_scope _ _ _ := subset_rfl

/-- **The institutions of the model.** No liberty is curtailed, so the lift is the law itself; office `i` is held by
the individual of generation `i`, each its own controller; there is one level. -/
noncomputable def instB : Institutions contractB where
  lift l _ _ := l
  isLift := ⟨fun _ _ _ => trivial, fun _ _ _ _ _ _ => trivial⟩
  competent _ _ := True
  holder o := (o.val, false)
  holder_actor _ := rfl
  move l _ _ := l
  move_assigned _ _ _ := rfl
  can _ _ := True
  seat _ := .earth
  Ann := Unit
  ann _ := ()
  owner h := Sum.elim id (fun _ => (0, false)) h
  owner_member _ := Set.mem_singleton _

/-- The ample law. -/
def lAmple : LawB := ⟨true, fun _ => ⟨0, by norm_num, by norm_num⟩⟩

/-- The lean law with the split `y`. -/
def lean (y : Fin 3 → Set.Icc (-1 : ℝ) 1) : LawB := ⟨false, y⟩

/-- The group of two: the individual and the dolphin of generation 0. -/
def G0 : Finset (ℕ × Bool) := {(0, false), (0, true)}

@[simp] theorem welfare_def (l : LawB) (s : Fin 3) (b : ℕ × Bool) :
    contractB.welfare l s b = 2 + min (shareB l s b) 2 - 0 := rfl

/-- Welfare is the environment 2 plus the share. -/
theorem welfare_eq_share (l : LawB) (s : Fin 3) (b : ℕ × Bool) : contractB.welfare l s b = 2 + shareB l s b := by
  rw [welfare_def, min_eq_left (shareB_le l s b), sub_zero]

theorem welfare_le (l : LawB) (s : Fin 3) (b : ℕ × Bool) : contractB.welfare l s b ≤ 4 := by
  rw [welfare_eq_share]; linarith [shareB_le l s b]

theorem welfare_ge (l : LawB) (s : Fin 3) (b : ℕ × Bool) : 2 ≤ contractB.welfare l s b := by
  rw [welfare_eq_share]; linarith [shareB_nonneg l s b]

theorem welfare_out (l : LawB) (s : Fin 3) {b : ℕ × Bool} (hb : b ∉ G0) : contractB.welfare l s b = 4 := by
  have h1 : b ≠ (0, false) := fun h => hb (by simp [G0, h])
  have h2 : b ≠ (0, true) := fun h => hb (by simp [G0, h])
  rw [welfare_eq_share]; unfold shareB; rw [ite_eq_right h1, ite_eq_right h2]; norm_num

theorem welfare_ample' (y : Fin 3 → Set.Icc (-1 : ℝ) 1) (s : Fin 3) (b : ℕ × Bool) :
    contractB.welfare ⟨true, y⟩ s b = 4 := by
  rw [welfare_eq_share]; norm_num [shareB]

theorem welfare_ample (s : Fin 3) (b : ℕ × Bool) : contractB.welfare lAmple s b = 4 :=
  welfare_ample' _ s b

theorem welfare_lean_ind (y : Fin 3 → Set.Icc (-1 : ℝ) 1) (s : Fin 3) :
    contractB.welfare ⟨false, y⟩ s (0, false) = 3 + (y s : ℝ) := by
  rw [welfare_eq_share]; unfold shareB; simp; ring

theorem welfare_lean_dol (y : Fin 3 → Set.Icc (-1 : ℝ) 1) (s : Fin 3) :
    contractB.welfare ⟨false, y⟩ s (0, true) = 3 - (y s : ℝ) := by
  rw [welfare_eq_share]; unfold shareB; simp; ring

/-! ## Every premise of the core v3 bundle -/

theorem same_iff {b b' : ℕ × Bool} : instB.toControl.Same b b' ↔ b = b' :=
  ⟨fun h => h.elim id id, fun h => Or.inl (congrArg _ h)⟩

theorem not_same_01 : ¬ instB.toControl.Same (instB.holder 0) (instB.holder 1) := fun h => by
  rw [same_iff] at h; simp [instB] at h

theorem not_same_10 : ¬ instB.toControl.Same (instB.holder 1) (instB.holder 0) := fun h => by
  rw [same_iff] at h; simp [instB] at h

/-- P1's premise: no right is ever withheld, so the condition of branch (a) is empty. -/
theorem premiseAmong (alike : ℕ × Bool → ℕ × Bool → Prop) : EqualRights.PremiseAmong contractB alike :=
  ⟨fun _ => Or.inl ⟨fun _ _ _ _ hn => absurd trivial hn⟩⟩

/-- P2's premise M: there is no measure. -/
theorem measuresMatter : Proportionality.MeasuresMatter contractB :=
  ⟨fun _ m => m.elim⟩

/-- P3's premise with common control: each office is checked by the other, whose holder is under different control,
and every coercive act needs both. -/
theorem checkPremiseC : Checks.CheckPremiseC contractB instB.holder instB.toControl where
  holder_actor _ := rfl
  office l _ o hn := by
    fin_cases o
    · exact absurd ⟨1, not_same_10, show (1 : Fin 2) ≠ 0 by decide⟩ hn
    · exact absurd ⟨0, not_same_01, show (0 : Fin 2) ≠ 1 by decide⟩ hn
  act l _ a _ hn := absurd ⟨0, 1, not_same_01, Set.mem_univ _, Set.mem_univ _⟩ hn

/-- P4's premise R: there is one level, and moving a task there changes nothing. -/
theorem reassign : Subsidiarity.Reassign contractB instB.move instB.can where
  feasible _ _ _ _ _ := Set.mem_univ _
  assigned _ _ _ := rfl
  self _ _ _ _ := rfl
  twice _ _ _ _ _ _ := rfl

/-- P4's premise H: no level is smaller than another. -/
theorem devolution : Subsidiarity.DevolutionC contractB instB.move instB.can :=
  ⟨fun _ _ _ _ _ hjk _ _ => hjk.elim⟩

/-- The one level is capable of the task. -/
theorem capable (j : Unit) (t : Unit) : Contract.Capable contractB instB.move instB.can j t :=
  ⟨fun _ _ => trivial, trivial, fun _ _ _ hjk _ => hjk.elim⟩

/-- P4's premise U. -/
theorem unable : Subsidiarity.UnableC contractB instB.move instB.can :=
  ⟨fun _ _ t hn => absurd (capable _ t) hn⟩

/-- Nobody suffers, so no law spares anyone anything. -/
theorem not_spares (l l' : LawB) : ¬ Suffering.Spares contractB l' l := by
  rintro ⟨-, s, b, h⟩
  exact lt_irrefl _ h

/-- P5's premise, local to the ample law. -/
theorem triageAt : Suffering.TriageAt contractB lAmple where
  goods_fixed l' h := absurd h (not_spares _ l')
  stateless _ _ _ := rfl
  stateless_sparing l' h := absurd h (not_spares _ l')
  one_victim _ _ _ h := absurd h (lt_irrefl 0)
  one_victim_sparing l' h := absurd h (not_spares _ l')
  victims_equal l' h := absurd h (not_spares _ l')
  suffering_first l' h := absurd h (not_spares _ l')

/-- P7's premise, sovereignty: no liberty is curtailed. -/
theorem sovereign : Freedom.Sovereign contractB instB.competent instB.lift :=
  ⟨fun _ _ _ _ _ hn _ _ => absurd trivial hn⟩

/-- E4's premise, one Earth read per generation. -/
theorem oneEarthGen : Environment.OneEarthGen contractB where
  on_earth _ := rfl
  gen_surjective n := ⟨(n, false), rfl⟩
  weight_eq n := by
    rw [Environment.atGen_animal n, Environment.atGen_animal 0, Finset.sum_pair (by simp),
      Finset.sum_pair (by simp)]
    simp [chanceA]
  nonempty := ⟨0⟩

/-- E4's premise: the present environment is a given fact, 2 under every law. -/
theorem presentEnv : PresentEnv contractB 2 := ⟨fun _ _ => rfl⟩

/-- E4's premise: the environment matters enough at 2, with sustainable welfare 4, `a = 0`, amenity `c = 1` and
`ρ = 0`. -/
theorem mattersEnough : Environment.MattersEnough contractB 2 4 0 1 0 where
  tangents :=
    { a_nonneg := le_rfl
      good_le := fun _ x e _ _ => by
        show e + min x 2 ≤ 4 + 0 * (x - (6 - 2)) + 1 * (e - 2)
        linarith [min_le_right x 2]
      regen_le := fun e _ => by
        show (6 : ℝ) ≤ 6 + 0 * (e - 2)
        linarith }
  margin := by norm_num

/-- The ample law meets the sustainability floor 4. -/
theorem floor_ample : contractB.Floor 4 lAmple := fun s b => (welfare_ample s b).ge

/-- **The ample law is justified**: nobody fares better under any law. -/
theorem justified_ample : contractB.Justified lAmple :=
  ⟨Set.mem_univ _, fun _ _ => Contract.not_superior_of_le fun s b => by
    rw [welfare_ample]; exact welfare_le _ s b⟩

/-- **Every premise of core v3 at once** (`Derived.PremisesV3`) in the model, at the ample law. -/
theorem premisesV3 : Derived.PremisesV3 contractB instB lAmple where
  equal_rights := premiseAmong _
  measures_matter := measuresMatter
  checks := checkPremiseC
  reassign := reassign
  devolution := devolution
  unable := unable
  triage := triageAt
  sovereign := sovereign
  one_earth := oneEarthGen
  environment := ⟨2, 4, 0, 1, 0, presentEnv, mattersEnough, lAmple, Set.mem_univ _, floor_ample⟩

/-! ## Transfers within reach for the pair -/

/-- **The bounded transfers premise holds for the pair `G0`.** Every eligible welfare of a member lies in `[2, 4]`.
From the ample law a scheme within reach can move nothing (both members are at 4, and the scheme balances); from a lean
law it moves the split, which stays in `[-1, 1]`. -/
theorem boundedTransfers_G0 : Contract.BoundedTransfers contractB G0 := by
  intro l' _ τ hτ hreach
  have hsum : ∀ s, τ s (0, false) + τ s (0, true) = 0 := fun s => by
    have := hτ s; rwa [G0, Finset.sum_pair (by simp)] at this
  have hup : ∀ s b, b ∈ G0 → contractB.welfare l' s b + τ s b ≤ 4 := fun s b hb => by
    obtain ⟨l₂, -, h₂⟩ := (hreach s b hb).2; linarith [welfare_le l₂ s b]
  have hlo : ∀ s b, b ∈ G0 → 2 ≤ contractB.welfare l' s b + τ s b := fun s b hb => by
    obtain ⟨l₁, -, h₁⟩ := (hreach s b hb).1; linarith [welfare_ge l₁ s b]
  have hf : (0, false) ∈ G0 := by simp [G0]
  have ht : (0, true) ∈ G0 := by simp [G0]
  rcases l' with ⟨_ | _, y⟩
  · -- a lean law: move the split by the individual's transfer
    have hI : ∀ s, (-1 : ℝ) ≤ (y s : ℝ) + τ s (0, false) ∧ (y s : ℝ) + τ s (0, false) ≤ 1 := fun s => by
      have h1 := hup s _ hf
      have h2 := hlo s _ hf
      rw [welfare_lean_ind] at h1 h2
      constructor <;> linarith
    refine ⟨lean fun s => ⟨(y s : ℝ) + τ s (0, false), hI s⟩, Set.mem_univ _, fun s b => ?_⟩
    by_cases hb : b ∈ G0
    · rw [ite_eq_left hb]
      have hb' : b = (0, false) ∨ b = (0, true) := by simpa [G0] using hb
      rcases hb' with rfl | rfl
      · rw [lean, welfare_lean_ind, welfare_lean_ind]; ring
      · rw [lean, welfare_lean_dol, welfare_lean_dol]
        have := hsum s; linarith
    · rw [ite_eq_right hb, welfare_out _ s hb, welfare_out _ s hb, add_zero]
  · -- the ample law: both members are at 4, so the scheme moves nothing
    refine ⟨⟨true, y⟩, Set.mem_univ _, fun s b => ?_⟩
    by_cases hb : b ∈ G0
    · rw [ite_eq_left hb]
      have hw : ∀ c, contractB.welfare ⟨true, y⟩ s c = 4 := fun c => welfare_ample' y s c
      have h1 := hup s _ hf
      have h2 := hup s _ ht
      rw [hw] at h1 h2
      have hs := hsum s
      have hz : τ s b = 0 := by
        have hb' : b = (0, false) ∨ b = (0, true) := by simpa [G0] using hb
        rcases hb' with rfl | rfl <;> linarith
      rw [hz, add_zero]
    · rw [ite_eq_right hb, add_zero]

/-- **The global transfers premise fails for the same pair**: the present environment is a given fact. -/
theorem not_transfers_G0 : ¬ Contract.Transfers contractB G0 :=
  Contract.not_transfers_of_presentEnv presentEnv (a := (0, false)) (c := (0, true)) (by simp [G0]) (by simp [G0])
    (by simp) rfl ⟨lAmple, Set.mem_univ _⟩

/-- The even split. -/
def y0 : Fin 3 → Set.Icc (-1 : ℝ) 1 := fun _ => ⟨0, by norm_num, by norm_num⟩

/-- **A transfer within reach is realised**: from the lean law with the even split, a transfer of 1/2 from the
dolphin to the individual, in every state. -/
theorem transfer_realised :
    ∃ l'' ∈ contractB.feasible, Contract.WithTransfers contractB G0 l'' (lean y0)
      (fun _ b => if b = (0, false) then 1 / 2 else if b = (0, true) then -(1 / 2) else 0) := by
  unfold lean
  refine boundedTransfers_G0 _ (Set.mem_univ _) _ (fun s => ?_) (fun s b hb => ?_)
  · rw [G0, Finset.sum_pair (by simp)]; simp
  · have hb' : b = (0, false) ∨ b = (0, true) := by simpa [G0] using hb
    rcases hb' with rfl | rfl
    · refine Contract.withinReach_of_between (l₁ := ⟨false, y0⟩) (l₂ := lAmple) (Set.mem_univ _) (Set.mem_univ _) ?_ ?_
      · rw [welfare_lean_ind]; simp [y0]
      · rw [welfare_lean_ind, welfare_ample]; simp [y0]; norm_num
    · refine Contract.withinReach_of_between (l₁ := ⟨false, fun _ => ⟨1, by norm_num, by norm_num⟩⟩) (l₂ := lAmple)
        (Set.mem_univ _) (Set.mem_univ _) ?_ ?_
      · rw [welfare_lean_dol, welfare_lean_dol]; simp [y0]; norm_num
      · rw [welfare_lean_dol, welfare_ample]; simp [y0]; norm_num

/-- **The bounded premise bites**: every lean law is rejected, by every chooser, given transfers within reach (the ample
law gives the pair 8 in every state, a lean law 6, and nobody else less). -/
theorem lean_not_justified (y : Fin 3 → Set.Icc (-1 : ℝ) 1) : ¬ contractB.Justified (lean y) := by
  have ht : ∀ (l : LawB) s, Contract.total contractB G0 l s = contractB.welfare l s (0, false) +
      contractB.welfare l s (0, true) := fun l s => by
    unfold Contract.total; rw [G0, Finset.sum_pair (by simp)]
  unfold lean
  refine boundedTransfers_G0.not_justified_of_redistribution (l' := lAmple) (Set.mem_univ _)
    (fun s b hb => by rw [welfare_out _ s hb, welfare_out _ s hb]) (fun s => ?_) ⟨0, ?_⟩
  · rw [ht, ht, welfare_lean_ind, welfare_lean_dol, welfare_ample, welfare_ample]; linarith
  · rw [ht, ht, welfare_lean_ind, welfare_lean_dol, welfare_ample, welfare_ample]; linarith

end Lex.BoundedTransfersModel

open Lex.BoundedTransfersModel in
/-- **The bounded transfers premise is consistent with every premise of the core, for a group of two.** Some world,
contract, institutions and law satisfy `C.Justified l` and every premise of `Derived.PremisesV3`, with an animal sharing
the world with a person, and a group of two distinct beings for which the bounded transfers premise holds while the
global one fails; the bounded premise is not met vacuously (a nonzero transfer within reach is realised, and a law is
rejected through it). -/
theorem Lex.premisesV3_boundedTransfers_consistent :
    ∃ (W : Lex.World) (C : Lex.Contract W) (I : Lex.Institutions C) (l : C.Law) (G : Finset W.Being),
      C.Justified l ∧ Lex.Derived.PremisesV3 C I l ∧ (∃ b b', W.kind b = .animal ∧ W.kind b' = .human) ∧
      2 ≤ G.card ∧ Lex.Contract.BoundedTransfers C G ∧ ¬ Lex.Contract.Transfers C G ∧
      (∃ l' ∈ C.feasible, ¬ C.Justified l') :=
  ⟨_, contractB, instB, lAmple, G0, justified_ample, premisesV3, ⟨(0, true), (0, false), rfl, rfl⟩,
    by decide, boundedTransfers_G0, not_transfers_G0, ⟨lean y0, Set.mem_univ _, lean_not_justified y0⟩⟩
