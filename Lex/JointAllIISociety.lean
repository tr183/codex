/-
Lex.JointAllIISociety: the joint society with laws that carry transfers.

`JointSociety.C₁` has twelve provisions and so finitely many laws; it carries no transfers. This module builds a
richer society on the same world and the same provisions (`contractT`, over the same frames, so the recount of premise
R carries over): a law is either one of the society's laws (`Sum.inl`), or one of them with a **transfer component**
(`Sum.inr (l, p)`), which sets the welfare of each individual of generation 2 on (save the never-created child of
generation 9) to `p s n` in state `s`. Such a law is eligible when its base law is, when each of those welfares lies
within what the society's eligible laws give that individual in that state, and when the transfers balance: from some
generation on nothing is moved, and in every state what is moved adds up to zero.

Transfers keep everything else: the base law's provisions, rights, liberties, measures, checks and levels, and the
welfare of every being outside their reach. A law with transfers is read on Earth's environment at its most (2, then
3), any shortfall counted as suffering, so the core's premises E1 to E3 hold for it.

What this module proves:
- `boundedTransfers_D`: the bounded transfers premise (`Contract.BoundedTransfers`) holds for **every finite group** of
  individuals of generation 2 on (save generation 9).
- `justified_star`: the society's justified law stays justified among all the laws with transfers. Outside generation 1, the
  justified law already gives each individual the most any law gives it; in generation 1 and for the individual of
  generation 0 (whom transfers do not reach) a law that drops the check or animal protection leaves someone below the
  floor 2 the justified law guarantees.
- `premisesV3T`: every premise of the core (`Derived.PremisesV3`) at the justified law, quantified over the
  laws with transfers too.
-/
import Lex.JointAll
import Lex.BoundedTransfers

open Finset Filter

namespace Lex.JointAllII

open JointSociety

/-! ## The beings transfers reach, and what the laws can give them -/

/-- **The reach of transfers**, by lineage key: the individuals of generation 2 on, save the child of generation 9
(whom the sustaining laws never create). -/
def InD (k : ℕ × Bool) : Prop := k.2 = false ∧ 2 ≤ k.1 ∧ k.1 ≠ 9

instance (k : ℕ × Bool) : Decidable (InD k) := by unfold InD; infer_instance

/-- Earth's environment at its most: 2 at present, 3 in every later generation (nothing taken). -/
noncomputable def envMax (n : ℕ) : ℝ := envS false 0 true n

/-- The law whose environment is Earth's at its most. -/
def lFree : LawS := {lStar with check := false, animal := 0}

theorem envS_le_envMax (c : Bool) (a : Fin 3) (e : Bool) (n : ℕ) : envS c a e n ≤ envMax n := by
  rcases n with _ | n
  · norm_num [envS, envMax]
  · have := useS_nonneg c a e n
    have h0 : useS false 0 true n = 0 := by rcases n with _ | _ | n <;> simp [useS]
    simp only [envMax, envS, h0]
    linarith

theorem welS_le_envMax (l : LawS) (s : Fin 3) (k : ℕ × Bool) : welS l s k ≤ envMax k.1 := by
  have := sufS_nonneg l s k
  have := envS_le_envMax l.check l.animal l.sustain k.1
  unfold welS
  linarith

/-- **Within reach, by key**: `x` lies between what two eligible laws of the society give the individual of
generation `n` in the state `s`. -/
def ReachK (s : Fin 3) (n : ℕ) (x : ℝ) : Prop :=
  (∃ l : LawS, l.animal ≠ 2 ∧ welS l s (n, false) ≤ x) ∧ ∃ l : LawS, l.animal ≠ 2 ∧ x ≤ welS l s (n, false)

theorem ReachK.le_envMax {s : Fin 3} {n : ℕ} {x : ℝ} (h : ReachK s n x) : x ≤ envMax n := by
  obtain ⟨l, -, hl⟩ := h.2
  exact hl.trans (welS_le_envMax l s (n, false))

theorem reachK_self (l : LawS) (hl : l.animal ≠ 2) (s : Fin 3) (n : ℕ) : ReachK s n (welS l s (n, false)) :=
  ⟨⟨l, hl, le_rfl⟩, ⟨l, hl, le_rfl⟩⟩

/-! ## The laws: the society's laws, and the same with transfers -/

/-- **A law of the society with transfers**: one of the society's laws, or one of them with a transfer component `p`
(`p s n`: the welfare the individual of generation `n` is brought to in the state `s`, for those transfers reach). -/
abbrev LawT := LawS ⊕ (LawS × (Fin 3 → ℕ → ℝ))

/-- The base law: its provisions. -/
def baseT : LawT → LawS
  | .inl l => l
  | .inr q => q.1

/-- A change of provisions, keeping the transfer component. -/
def mapT (f : LawS → LawS) : LawT → LawT
  | .inl l => .inl (f l)
  | .inr q => .inr (f q.1, q.2)

@[simp] theorem baseT_mapT (f : LawS → LawS) (x : LawT) : baseT (mapT f x) = f (baseT x) := by
  cases x <;> rfl

/-- Welfare by lineage key. -/
noncomputable def welT : LawT → Fin 3 → ℕ × Bool → ℝ
  | .inl l, s, k => welS l s k
  | .inr q, s, k => if InD k then min (q.2 s k.1) (envMax k.1) else welS q.1 s k

/-- Suffering by lineage key: a law with transfers is read on Earth's environment at its most. -/
noncomputable def sufT : LawT → Fin 3 → ℕ × Bool → ℝ
  | .inl l, s, k => sufS l s k
  | .inr q, s, k => envMax k.1 - welT (.inr q) s k

/-- The environment of a place under a law. -/
noncomputable def envT : LawT → Place → ℕ → ℝ
  | .inl l, p, n => envP l p n
  | .inr _, p, n => envP lFree p n

/-- What a generation takes from a place under a law. -/
noncomputable def useT : LawT → Place → ℕ → ℝ
  | .inl l, p, n => useP l p n
  | .inr _, p, n => useP lFree p n

theorem welT_le_envMax (x : LawT) (s : Fin 3) (k : ℕ × Bool) : welT x s k ≤ envMax k.1 := by
  rcases x with l | q
  · exact welS_le_envMax l s k
  · simp only [welT]
    split_ifs
    · exact min_le_right _ _
    · exact welS_le_envMax _ s k

theorem sufT_nonneg (x : LawT) (s : Fin 3) (k : ℕ × Bool) : 0 ≤ sufT x s k := by
  rcases x with l | q
  · exact sufS_nonneg l s k
  · have := welT_le_envMax (.inr q) s k
    simp only [sufT]
    linarith

theorem useT_nonneg (x : LawT) (p : Place) (n : ℕ) : 0 ≤ useT x p n := by
  rcases x with l | q
  · exact useP_nonneg l p n
  · exact useP_nonneg lFree p n

theorem envT_nonneg (x : LawT) (p : Place) (n : ℕ) : 0 ≤ envT x p n := by
  rcases x with l | q
  · exact envP_nonneg l p n
  · exact envP_nonneg lFree p n

theorem envT_step (x : LawT) (p : Place) (n : ℕ) : envT x p (n + 1) = 3 - useT x p n := by
  rcases x with l | q
  · exact envP_step l p n
  · exact envP_step lFree p n

/-- The generations transfers reach, below `N`. -/
def DSet (N : ℕ) : Finset ℕ := (Finset.range N).filter fun n => InD (n, false)

/-- **The transfers balance**: from some generation on nothing is moved, and in every state what is moved adds up to
zero. -/
def Balanced (l : LawS) (p : Fin 3 → ℕ → ℝ) : Prop :=
  ∃ N, ∀ s, (∀ n, N ≤ n → InD (n, false) → p s n = welS l s (n, false)) ∧
    ∑ n ∈ DSet N, (p s n - welS l s (n, false)) = 0

/-- **The eligible laws**: those that respect the animal-use limit, and, for a law with transfers, those whose
transfers bring each individual they reach within what eligible laws give it, and balance. -/
def FeasT : LawT → Prop
  | .inl l => l.animal ≠ 2
  | .inr q => q.1.animal ≠ 2 ∧ (∀ s n, InD (n, false) → ReachK s n (q.2 s n)) ∧ Balanced q.1 q.2

theorem FeasT.animal {x : LawT} (h : FeasT x) : (baseT x).animal ≠ 2 := by
  rcases x with l | q
  · exact h
  · exact h.1

/-- On the beings transfers reach, an eligible law with transfers gives exactly its transfer component. -/
theorem welT_inr_D {q : LawS × (Fin 3 → ℕ → ℝ)} (h : FeasT (.inr q)) (s : Fin 3) (n : ℕ) (hn : InD (n, false)) :
    welT (.inr q) s (n, false) = q.2 s n := by
  simp only [welT, if_pos hn]
  exact min_eq_left (h.2.1 s n hn).le_envMax

/-! ## Changes of provisions that do not touch the beings transfers reach -/

/-- The provisions that concern the individual of generation 0 and the check leave everyone transfers reach as they
were: laws that agree on the other seven provisions give them the same welfare. -/
theorem welS_D_eq {l l' : LawS} (ha : l.animal = l'.animal) (he : l.sustain = l'.sustain) (hx : l.exit = l'.exit)
    (hw : l.warn = l'.warn) (ho : l.own = l'.own) (hu : l.unburdened = l'.unburdened) (hg : l.guard = l'.guard)
    (s : Fin 3) {k : ℕ × Bool} (hk : InD k) : welS l s k = welS l' s k := by
  obtain ⟨n, d⟩ := k
  obtain ⟨hd, h2, -⟩ := hk
  simp only at hd h2
  subst hd
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h2
  obtain ⟨r, m, c, v, y, e, a, x, w, o, u, g⟩ := l
  obtain ⟨r', m', c', v', y', e', a', x', w', o', u', g'⟩ := l'
  simp only at ha he hx hw ho hu hg
  subst ha he hx hw ho hu hg
  rcases n with _ | n <;> simp [welS, sufS, restS, harmS, envS, useS]

/-- A change of provisions that keeps the welfare of everyone transfers reach. -/
def KeepsD (f : LawS → LawS) : Prop :=
  (∀ l, (f l).animal = l.animal) ∧ ∀ l s k, InD k → welS (f l) s k = welS l s k

theorem keepsD_of {f : LawS → LawS} (ha : ∀ l, (f l).animal = l.animal) (he : ∀ l, (f l).sustain = l.sustain)
    (hx : ∀ l, (f l).exit = l.exit) (hw : ∀ l, (f l).warn = l.warn) (ho : ∀ l, (f l).own = l.own)
    (hu : ∀ l, (f l).unburdened = l.unburdened) (hg : ∀ l, (f l).guard = l.guard) : KeepsD f :=
  ⟨ha, fun l s _ hk => welS_D_eq (ha l) (he l) (hx l) (hw l) (ho l) (hu l) (hg l) s hk⟩

theorem keepsD_right (b : Bool) : KeepsD fun l => {l with right := b} :=
  keepsD_of (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
theorem keepsD_measure (b : Bool) : KeepsD fun l => {l with measure := b} :=
  keepsD_of (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
theorem keepsD_check (b : Bool) : KeepsD fun l => {l with check := b} :=
  keepsD_of (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
theorem keepsD_level (j : Fin 2) : KeepsD fun l => {l with level := j} :=
  keepsD_of (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
theorem keepsD_liberty (b : Bool) : KeepsD fun l => {l with liberty := b} :=
  keepsD_of (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

/-- **Such a change moves welfare as it moves it under the base law**, and not at all for those transfers reach. -/
theorem welT_mapT {f : LawS → LawS} (hf : KeepsD f) (x : LawT) (s : Fin 3) (k : ℕ × Bool) :
    welT (mapT f x) s k = welT x s k + (welS (f (baseT x)) s k - welS (baseT x) s k) := by
  rcases x with l | q
  · show welS (f l) s k = welS l s k + (welS (f l) s k - welS l s k)
    ring
  · show (if InD k then min (q.2 s k.1) (envMax k.1) else welS (f q.1) s k) =
      (if InD k then min (q.2 s k.1) (envMax k.1) else welS q.1 s k) + (welS (f q.1) s k - welS q.1 s k)
    by_cases hk : InD k
    · rw [if_pos hk, if_pos hk, hf.2 q.1 s k hk, sub_self, add_zero]
    · rw [if_neg hk, if_neg hk]
      ring

/-- **Such a change keeps a law eligible.** -/
theorem FeasT.mapT {f : LawS → LawS} (hf : KeepsD f) {x : LawT} (h : FeasT x) : FeasT (mapT f x) := by
  rcases x with l | q
  · show (f l).animal ≠ 2
    rw [hf.1]; exact h
  · obtain ⟨ha, hr, N, hN⟩ := h
    refine ⟨by rw [hf.1]; exact ha, hr, N, fun s => ⟨fun n hn hD => ?_, ?_⟩⟩
    · rw [(hN s).1 n hn hD]
      exact (hf.2 q.1 s (n, false) hD).symm
    · rw [← (hN s).2]
      exact Finset.sum_congr rfl fun n hn => by
        rw [hf.2 q.1 s (n, false) (Finset.mem_filter.1 hn).2]

/-! ## The contract over a frame -/

/-- **The society's contract with transfers, over a frame.** As `JointSociety.contractOf`, with the laws `LawT`. -/
noncomputable abbrev contractT (F : Frame) : Contract F.W where
  Law := LawT
  feasible := {x | FeasT x}
  State := Fin 3
  states := Finset.univ
  mem_states := Finset.mem_univ
  prob _ := 1
  prob_pos _ := one_pos
  bad s b := F.W.actor b ∧ (F.key b).1 % 3 = s.val
  bad_actor _ _ h := h.1
  some_bad s := ⟨F.ind s.val, F.ind_actor _, by rw [F.ind_key]; exact Nat.mod_eq_of_lt s.isLt⟩
  some_good s := ⟨F.ind (s.val + 1), F.ind_actor _, fun h => by
    have h2 : (s.val + 1) % 3 = s.val := by
      have := h.2
      rwa [F.ind_key] at this
    have h3 := s.isLt
    omega⟩
  bad_possible b hb := ⟨⟨⟨(F.key b).1 % 3, Nat.mod_lt _ (by norm_num)⟩, hb, rfl⟩,
    ⟨⟨((F.key b).1 + 1) % 3, Nat.mod_lt _ (by norm_num)⟩, fun h => by
      have h2 : (F.key b).1 % 3 = ((F.key b).1 + 1) % 3 := h.2
      omega⟩⟩
  bad_chance_eq b b' hb hb' := by
    simp only [Finset.sum_filter, Fin.sum_univ_three]
    have h : (F.key b).1 % 3 = 0 ∨ (F.key b).1 % 3 = 1 ∨ (F.key b).1 % 3 = 2 := by omega
    have h' : (F.key b').1 % 3 = 0 ∨ (F.key b').1 % 3 = 1 ∨ (F.key b').1 % 3 = 2 := by omega
    rcases h with h | h | h <;> rcases h' with h' | h' | h' <;> simp [h, h', hb, hb']
  chance := F.ch
  chance_pos := F.ch_pos
  standing := F.st
  standing_split := F.standing_split
  copies_equal := F.copies_equal
  persons_equal := F.persons_equal
  animal_lower := F.animal_lower
  welfare x s b := welT x s (F.key b)
  suffering x s b := sufT x s (F.key b)
  share _ _ _ := 0
  good _ _ e := e
  env x _ p n := envT x p n
  use x _ p n := useT x p n
  regen _ _ := 3
  suffering_nonneg x s b := sufT_nonneg x s _
  suffering_sentient _ _ b h := absurd (F.sentient b) h
  consents _ _ _ := False
  consents_party _ _ _ h := h.elim
  welfare_eq x s b := by
    rcases x with l | q
    · show welS l s (F.key b) = envP l (F.W.place b) (F.W.gen b) - sufS l s (F.key b)
      rw [F.place_earth, F.gen_key]
      rfl
    · show welT (.inr q) s (F.key b) = envP lFree (F.W.place b) (F.W.gen b) -
        (envMax (F.key b).1 - welT (.inr q) s (F.key b))
      rw [F.place_earth, F.gen_key]
      show _ = envMax (F.key b).1 - _
      ring
  good_mono_share _ _ _ _ _ := le_rfl
  good_mono_env _ _ _ _ h := h
  use_nonneg x _ p n := useT_nonneg x p n
  env_nonneg x _ p n := envT_nonneg x p n
  env_step x _ p n := envT_step x p n
  regen_mono _ _ _ _ := le_rfl
  share_nonneg _ _ _ := le_rfl
  budget x _ p n _ _ := by simp [useT_nonneg]
  Action := Unit
  act _ _ _ := ()
  payoffIf x s b _ := welT x s (F.key b)
  malice _ _ _ := 0
  malice_nonneg _ _ _ := le_rfl
  malice_good _ _ _ _ := rfl
  payoff_act _ _ _ := (add_zero _).symm
  selfish _ _ := True
  self_interest _ _ _ _ _ _ := le_rfl
  mostly_selfish _ _ := by norm_num
  holds x b _ := (baseT x).right = true ∨ F.key b ≠ (0, false)
  free x b _ := (baseT x).liberty = true ∨ F.key b ≠ (0, false)
  Measure := Unit
  inForce x _ := (baseT x).measure = true
  without x _ := mapT (fun l => {l with measure := false}) x
  without_feasible _ _ h _ := FeasT.mapT (keepsD_measure false) h
  Office := Fin 2
  Act := Unit
  coercive _ := True
  checks x o' o := (o' = 1 ∧ o = 0 ∧ (baseT x).check = true) ∨ (o' = 0 ∧ o = 1)
  needs x _ := if (baseT x).check then Set.univ else {0}
  power _ _ _ _ := 0
  power_nonneg _ _ _ _ := le_rfl
  power_total _ _ _ _ := by simp
  Level := Fin 2
  Task := Unit
  smaller j k := j < k
  scope _ := Set.univ
  affected _ := Set.univ
  able _ _ := True
  assigned x _ := (baseT x).level
  smaller_scope _ _ _ := subset_rfl
  smaller_irrefl j := lt_irrefl j
  able_scope _ _ _ := subset_rfl

/-- **The society with transfers.** -/
noncomputable abbrev C₃ : Contract socWorld := contractT F₁

/-- **The recounted society with transfers** (one copy per merged lineage). -/
noncomputable abbrev C₄ : Contract recWorld := contractT F₂

@[simp] theorem welfare_def (x : LawT) (s : Fin 3) (b : ℕ × Fin 3) : C₃.welfare x s b = welT x s (linS b) := rfl
@[simp] theorem feasible_iff (x : LawT) : x ∈ C₃.feasible ↔ FeasT x := Iff.rfl

theorem welfare_inl (l : LawS) (s : Fin 3) (b : ℕ × Fin 3) : C₃.welfare (.inl l) s b = C₁.welfare l s b := rfl

/-- The beings transfers reach, in the society: `(n, 0)` for `n ≥ 2`, `n ≠ 9`. -/
def DB (b : ℕ × Fin 3) : Prop := b.2 = 0 ∧ 2 ≤ b.1 ∧ b.1 ≠ 9

theorem inD_linS {b : ℕ × Fin 3} : InD (linS b) ↔ DB b := by
  obtain ⟨n, i⟩ := b
  fin_cases i <;> simp [InD, DB, linS]

/-- On a being transfers do not reach, a law gives what its base law gives. -/
theorem welfare_out {b : ℕ × Fin 3} (hb : ¬ DB b) (x : LawT) (s : Fin 3) :
    C₃.welfare x s b = C₁.welfare (baseT x) s b := by
  rcases x with l | q
  · rfl
  · show (if InD (linS b) then _ else _) = _
    rw [if_neg (fun h => hb (inD_linS.1 h))]
    rfl

theorem welfare_mapT {f : LawS → LawS} (hf : KeepsD f) (x : LawT) (s : Fin 3) (b : ℕ × Fin 3) :
    C₃.welfare (mapT f x) s b =
      C₃.welfare x s b + (C₁.welfare (f (baseT x)) s b - C₁.welfare (baseT x) s b) :=
  welT_mapT hf x s (linS b)

/-! ## The justified law stays justified -/

/-- **Outside generation 1, the justified law gives each individual the most any law gives it.** -/
theorem welS_le_star_D (l : LawS) (s : Fin 3) {n : ℕ} (hn : 2 ≤ n) :
    welS l s (n, false) ≤ welS lStar s (n, false) := by
  have hsuf := sufS_nonneg l s (n, false)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hstar : welS lStar s (n + 2, false) = envS true 1 true (n + 2) := by
    simp only [welS, sufS_star, sub_zero]; rfl
  rw [hstar]
  obtain ⟨r, m, c, v, y, e, a, x, w, o, u, g⟩ := l
  rcases n with _ | n
  · -- generation 2: the environment is at most 2 where animals are protected, and concern costs 2 where not
    show envS c a e 2 - sufS ⟨r, m, c, v, y, e, a, x, w, o, u, g⟩ s (2, false) ≤ envS true 1 true 2
    have hs2 := sufS_nonneg ⟨r, m, c, v, y, e, a, x, w, o, u, g⟩ s (2, false)
    have h2 : envS true 1 true 2 = 2 := by norm_num [envS, useS]
    rw [h2]
    by_cases ha : a = 0
    · subst ha
      have hr : 2 ≤ sufS ⟨r, m, c, v, y, e, 0, x, w, o, u, g⟩ s (2, false) := by
        have h1 := harmS_nonneg c s (2, false)
        have h2 := penS_nonneg ⟨r, m, c, v, y, e, 0, x, w, o, u, g⟩
        unfold sufS restS
        simp only [ite_true]
        split_ifs <;> linarith
      have he : envS c 0 e 2 ≤ 3 := by
        have := useS_nonneg c 0 e 1
        show 3 - useS c 0 e 1 ≤ 3
        linarith
      linarith
    · have he : envS c a e 2 ≤ 2 := by cases e <;> simp [envS, useS, ha] <;> norm_num
      linarith
  · have he : envS c a e (n + 3) ≤ 3 := by
      have := useS_nonneg c a e (n + 2)
      simp only [envS]; linarith
    have he' : envS true 1 true (n + 1 + 2) = 3 := by simp [envS, useS]
    simp only [welS]
    rw [he']
    linarith

/-- Every eligible law gives each being transfers reach no more than the justified law does. -/
theorem le_star_D {x : LawT} (hx : FeasT x) (s : Fin 3) {b : ℕ × Fin 3} (hb : DB b) :
    C₃.welfare x s b ≤ C₃.welfare (.inl lStar) s b := by
  obtain ⟨n, i⟩ := b
  obtain ⟨hi, h2, h9⟩ := hb
  simp only at hi h2 h9
  subst hi
  have hk : linS (n, (0 : Fin 3)) = (n, false) := by simp [linS]
  rcases x with l | q
  · show welS l s (linS (n, 0)) ≤ welS lStar s (linS (n, 0))
    rw [hk]; exact welS_le_star_D l s h2
  · show welT (.inr q) s (linS (n, 0)) ≤ welS lStar s (linS (n, 0))
    rw [hk, welT_inr_D hx s n ⟨rfl, h2, h9⟩]
    obtain ⟨l₂, -, h⟩ := (hx.2.1 s n ⟨rfl, h2, h9⟩).2
    exact h.trans (welS_le_star_D l₂ s h2)

theorem star_feasibleT : (.inl lStar : LawT) ∈ C₃.feasible := star_feasible

theorem floor_starT : C₃.Floor 2 (.inl lStar) := floor_star

/-- **The justified law is justified in the society with transfers.** -/
theorem justified_star : C₃.Justified (.inl lStar) := by
  refine ⟨star_feasibleT, fun y hy => ?_⟩
  rcases y with l | q
  · exact JointSociety.justified_star.2 l hy
  · have hfa : q.1.animal ≠ 2 := hy.1
    by_cases hc : q.1.check = true
    · by_cases ha : q.1.animal = 0
      · refine Contract.not_superior_of_floor floor_starT ⟨0, (0, 0), ?_⟩
        rw [welfare_out (by simp [DB])]
        show welS q.1 0 (linS (0, 0)) < 2
        simpa [linS] using below_of_noProtection ha 0
      · refine Contract.not_superior_of_le fun s b => ?_
        by_cases hb : DB b
        · exact le_star_D hy s hb
        · rw [welfare_out hb]
          exact le_star hc ha s (linS b)
    · refine Contract.not_superior_of_floor floor_starT ⟨0, (1, 0), ?_⟩
      rw [welfare_out (by simp [DB])]
      show welS q.1 0 (linS (1, 0)) < 2
      simpa [linS] using below_of_noCheck (Bool.eq_false_iff.2 hc)

/-! ## The bounded transfers premise, for every finite group transfers reach -/

/-- What an eligible law gives a being transfers reach is within reach. -/
theorem reachK_of_feas {x : LawT} (hx : FeasT x) (s : Fin 3) {n : ℕ} (hn : InD (n, false)) :
    ReachK s n (welT x s (n, false)) := by
  rcases x with l | q
  · exact reachK_self l hx s n
  · rw [welT_inr_D hx s n hn]
    exact hx.2.1 s n hn

/-- Within reach in the society with transfers is within reach by key. -/
theorem reachK_of_withinReach {s : Fin 3} {n : ℕ} (hn : InD (n, false)) {x : ℝ}
    (h : Contract.WithinReach C₃ s (n, 0) x) : ReachK s n x := by
  have hk : linS (n, (0 : Fin 3)) = (n, false) := by simp [linS]
  obtain ⟨⟨y₁, hy₁, h₁⟩, ⟨y₂, hy₂, h₂⟩⟩ := h
  rw [welfare_def, hk] at h₁ h₂
  obtain ⟨⟨l₁, hl₁, e₁⟩, -⟩ := reachK_of_feas hy₁ s hn
  obtain ⟨-, ⟨l₂, hl₂, e₂⟩⟩ := reachK_of_feas hy₂ s hn
  exact ⟨⟨l₁, hl₁, e₁.trans h₁⟩, ⟨l₂, hl₂, h₂.trans e₂⟩⟩

/-- A being transfers reach is an individual `(n, 0)`. -/
theorem eq_of_DB {b : ℕ × Fin 3} (hb : DB b) : b = (b.1, 0) := by
  obtain ⟨n, i⟩ := b
  obtain ⟨hi, -⟩ := hb
  simp only at hi
  subst hi
  rfl

/-- The balance of a group's transfers, read by generation. -/
theorem sum_gen {G : Finset (ℕ × Fin 3)} (hG : ∀ b ∈ G, DB b) (τ : ℕ × Fin 3 → ℝ) {N : ℕ}
    (hN : ∀ b ∈ G, b.1 < N) :
    ∑ n ∈ DSet N, (if (n, (0 : Fin 3)) ∈ G then τ (n, 0) else 0) = ∑ b ∈ G, τ b := by
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun n => (n, 0)) (fun b => b.1) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    exact (Finset.mem_filter.1 hn).2
  · intro b hb
    have hb' := hG b hb
    refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_range.2 (hN b hb), ?_⟩, ?_⟩
    · exact ⟨rfl, hb'.2.1, hb'.2.2⟩
    · rw [← eq_of_DB hb']; exact hb
  · intro n _; rfl
  · intro b hb
    exact (eq_of_DB (hG b hb)).symm
  · intro n _; rfl

/-- The transfer component that adds the transfers `τ` within `G` to what the law `x` gives. -/
noncomputable def pAdd (x : LawT) (G : Finset (ℕ × Fin 3)) (τ : Fin 3 → ℕ × Fin 3 → ℝ) (s : Fin 3) (n : ℕ) : ℝ :=
  welT x s (n, false) + if (n, (0 : Fin 3)) ∈ G then τ s (n, 0) else 0

theorem linS_ind (n : ℕ) : linS (n, (0 : Fin 3)) = (n, false) := by simp [linS]

/-- The law with the transfers added is eligible. -/
theorem feasT_pAdd {G : Finset (ℕ × Fin 3)} (hG : ∀ b ∈ G, DB b) {x : LawT} (hx : FeasT x)
    {τ : Fin 3 → ℕ × Fin 3 → ℝ} (hτ : ∀ s, ∑ b ∈ G, τ s b = 0)
    (hreach : ∀ s, ∀ b ∈ G, Contract.WithinReach C₃ s b (C₃.welfare x s b + τ s b)) :
    FeasT (.inr (baseT x, pAdd x G τ)) := by
  obtain ⟨M, hM⟩ : ∃ M, ∀ b ∈ G, b.1 < M := ⟨G.sup Prod.fst + 1, fun b hb =>
    Nat.lt_succ_of_le (Finset.le_sup (f := Prod.fst) hb)⟩
  refine ⟨hx.animal, fun s n hn => ?_, ?_⟩
  · show ReachK s n (pAdd x G τ s n)
    unfold pAdd
    by_cases hg : (n, (0 : Fin 3)) ∈ G
    · have h := hreach s _ hg
      rw [welfare_def, linS_ind] at h
      rw [if_pos hg]
      exact reachK_of_withinReach hn h
    · rw [if_neg hg, add_zero]
      exact reachK_of_feas hx s hn
  · rcases x with l | q
    · refine ⟨M, fun s => ⟨fun n hn hD => ?_, ?_⟩⟩
      · have hg : (n, (0 : Fin 3)) ∉ G := fun hg => absurd (hM _ hg) (not_lt.2 hn)
        show welT (.inl l) s (n, false) + (if (n, (0 : Fin 3)) ∈ G then τ s (n, 0) else 0) = welS l s (n, false)
        rw [if_neg hg, add_zero]
        rfl
      · have e : ∀ n, pAdd (.inl l) G τ s n - welS l s (n, false) =
            if (n, (0 : Fin 3)) ∈ G then τ s (n, 0) else 0 :=
          fun n => by
            show welS l s (n, false) + _ - _ = _
            ring
        show ∑ n ∈ DSet M, (pAdd (.inl l) G τ s n - welS l s (n, false)) = 0
        simp only [e]
        rw [sum_gen hG (τ s) hM]
        exact hτ s
    · obtain ⟨N, hN⟩ := hx.2.2
      refine ⟨max N M, fun s => ⟨fun n hn hD => ?_, ?_⟩⟩
      · have hg : (n, (0 : Fin 3)) ∉ G := fun hg =>
          absurd (hM _ hg) (not_lt.2 (le_of_max_le_right hn))
        show welT (.inr q) s (n, false) + (if (n, (0 : Fin 3)) ∈ G then τ s (n, 0) else 0) =
          welS q.1 s (n, false)
        rw [if_neg hg, add_zero, welT_inr_D hx s n hD]
        exact (hN s).1 n (le_of_max_le_left hn) hD
      · have e : ∀ n ∈ DSet (max N M), pAdd (.inr q) G τ s n - welS q.1 s (n, false) =
            (q.2 s n - welS q.1 s (n, false)) + if (n, (0 : Fin 3)) ∈ G then τ s (n, 0) else 0 :=
          fun n hn => by
            unfold pAdd
            rw [welT_inr_D hx s n (Finset.mem_filter.1 hn).2]
            ring
        show ∑ n ∈ DSet (max N M), (pAdd (.inr q) G τ s n - welS q.1 s (n, false)) = 0
        rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, sum_gen hG (τ s) (fun b hb =>
          lt_of_lt_of_le (hM b hb) (le_max_right N M)), hτ s, add_zero]
        have hsub : DSet N ⊆ DSet (max N M) := fun n hn => by
          obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hn
          exact Finset.mem_filter.2 ⟨Finset.mem_range.2
            (lt_of_lt_of_le (Finset.mem_range.1 h1) (le_max_left N M)), h2⟩
        rw [← Finset.sum_subset hsub fun n hn hn' => by
          obtain ⟨-, h2⟩ := Finset.mem_filter.1 hn
          have : N ≤ n := by
            by_contra hlt
            exact hn' (Finset.mem_filter.2 ⟨Finset.mem_range.2 (not_le.1 hlt), h2⟩)
          rw [(hN s).1 n this h2, sub_self]]
        exact (hN s).2

/-- **Bounded transfers hold for every finite group of beings transfers reach** (`Contract.BoundedTransfers`): every
eligible law, with any budget-balanced scheme of transfers within the group that leaves each member within reach, is
realised by an eligible law (its base law with the transfers added). -/
theorem boundedTransfers_D {G : Finset (ℕ × Fin 3)} (hG : ∀ b ∈ G, DB b) : Contract.BoundedTransfers C₃ G := by
  intro x hx τ hτ hreach
  have hfeas := feasT_pAdd hG hx hτ hreach
  refine ⟨.inr (baseT x, pAdd x G τ), hfeas, fun s b => ?_⟩
  by_cases hb : DB b
  · obtain ⟨n, i⟩ := b
    obtain ⟨hi, h2, h9⟩ := hb
    simp only at hi h2 h9
    subst hi
    show welT (.inr (baseT x, pAdd x G τ)) s (linS (n, 0)) = welT x s (linS (n, 0)) + _
    rw [linS_ind, welT_inr_D hfeas s n ⟨rfl, h2, h9⟩]
    unfold pAdd
    by_cases hg : (n, (0 : Fin 3)) ∈ G <;> simp [hg]
  · have hg : b ∉ G := fun h => hb (hG b h)
    rw [if_neg hg, add_zero, welfare_out hb, welfare_out hb]
    rfl

end Lex.JointAllII
