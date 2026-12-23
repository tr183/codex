import Lex.Assemble
import Lex.HumansOnly

open Finset Filter

namespace Lex.JointSociety

open HumansOnly (AnimalConcern)

structure LawS where
  right : Bool
  measure : Bool
  check : Bool
  level : Fin 2
  liberty : Bool
  sustain : Bool
  animal : Fin 3
  exit : Bool
  warn : Bool
  own : Bool
  unburdened : Bool
  guard : Bool

def lStar : LawS := ⟨true, true, true, 0, true, true, 1, true, true, true, true, true⟩

noncomputable def penS (l : LawS) : ℝ :=
  (if l.right then 0 else 1) + (if l.measure then 0 else 1) + (if l.level = 0 then 0 else 1) +
    (if l.liberty then 0 else 1)

noncomputable def harmS (check : Bool) (s : Fin 3) (k : ℕ × Bool) : ℝ :=
  if check = false ∧ s = 0 ∧ k = (1, false) then 8 else 0

noncomputable def restS (l : LawS) (s : Fin 3) (k : ℕ × Bool) : ℝ :=
  (if k = (0, false) then penS l else 0) + (if l.animal = 0 then 2 else 0) +
    (if l.exit = false ∧ s = 0 ∧ k = (4, false) then 2 else 0) +
    (if l.warn = false ∧ s = 2 ∧ k = (5, true) then 2 else 0) +
    (if l.own = false ∧ k = (6, false) then 2 else 0) +
    (if l.unburdened = false ∧ k = (7, false) then 2 else 0) +
    (if l.guard = false ∧ s = 2 ∧ k = (8, true) then 2 else 0) +
    (if l.animal = 2 ∧ k = (10, false) then 2 else 0)

noncomputable def sufS (l : LawS) (s : Fin 3) (k : ℕ × Bool) : ℝ := harmS l.check s k + restS l s k

noncomputable def useS (k : Bool) (a : Fin 3) (e : Bool) : ℕ → ℝ
  | 0 => (if k then 1 else 0) + (if e then 0 else 2)
  | 1 => (if a = 0 then 0 else 1) + (if e then 0 else 2)
  | _ + 2 => if e then 0 else 2

noncomputable def envS (k : Bool) (a : Fin 3) (e : Bool) : ℕ → ℝ
  | 0 => 2
  | n + 1 => 3 - useS k a e n

noncomputable def envP (l : LawS) : Place → ℕ → ℝ
  | .earth, n => envS l.check l.animal l.sustain n
  | .colony _, _ => 3

noncomputable def useP (l : LawS) : Place → ℕ → ℝ
  | .earth, n => useS l.check l.animal l.sustain n
  | .colony _, _ => 0

noncomputable def welS (l : LawS) (s : Fin 3) (k : ℕ × Bool) : ℝ :=
  envS l.check l.animal l.sustain k.1 - sufS l s k

theorem penS_nonneg (l : LawS) : 0 ≤ penS l := by
  unfold penS; split_ifs <;> norm_num

theorem harmS_nonneg (c : Bool) (s : Fin 3) (k : ℕ × Bool) : 0 ≤ harmS c s k := by
  unfold harmS; split_ifs <;> norm_num

theorem restS_nonneg (l : LawS) (s : Fin 3) (k : ℕ × Bool) : 0 ≤ restS l s k := by
  unfold restS
  have := penS_nonneg l
  split_ifs <;> linarith

theorem sufS_nonneg (l : LawS) (s : Fin 3) (k : ℕ × Bool) : 0 ≤ sufS l s k :=
  add_nonneg (harmS_nonneg _ _ _) (restS_nonneg _ _ _)

theorem useS_nonneg (k : Bool) (a : Fin 3) (e : Bool) (n : ℕ) : 0 ≤ useS k a e n := by
  rcases n with _ | _ | n <;> simp only [useS] <;> split_ifs <;> norm_num

theorem useS_le (k : Bool) (a : Fin 3) (e : Bool) (n : ℕ) : useS k a e n ≤ 3 := by
  rcases n with _ | _ | n <;> simp only [useS] <;> split_ifs <;> norm_num

theorem envS_nonneg (k : Bool) (a : Fin 3) (e : Bool) (n : ℕ) : 0 ≤ envS k a e n := by
  rcases n with _ | n
  · norm_num [envS]
  · simp only [envS]; linarith [useS_le k a e n]

theorem useP_nonneg (l : LawS) (p : Place) (n : ℕ) : 0 ≤ useP l p n := by
  cases p
  · exact useS_nonneg _ _ _ n
  · exact le_rfl

theorem envP_nonneg (l : LawS) (p : Place) (n : ℕ) : 0 ≤ envP l p n := by
  cases p
  · exact envS_nonneg _ _ _ n
  · norm_num [envP]

theorem envP_step (l : LawS) (p : Place) (n : ℕ) : envP l p (n + 1) = 3 - useP l p n := by
  cases p
  · rfl
  · norm_num [envP, useP]

structure Frame where
  W : World
  key : W.Being → ℕ × Bool
  gen_key : ∀ b, W.gen b = (key b).1
  place_earth : ∀ b, W.place b = .earth
  sentient : ∀ b, W.sentient b
  ind : ℕ → W.Being
  ind_key : ∀ n, key (ind n) = (n, false)
  ind_actor : ∀ n, W.actor (ind n)
  ch : W.Being → ℝ
  ch_pos : ∀ b, 0 < ch b
  st : W.Lineage → ℝ
  standing_split : ∀ L, ∑ b ∈ (W.finite_lineage L).toFinset, ch b = st L
  copies_equal : ∀ b b', W.lineage b = W.lineage b' → ch b = ch b'
  persons_equal : ∀ b b', W.kind b ≠ .animal → W.kind b' ≠ .animal → st (W.lineage b) = st (W.lineage b')
  animal_lower : ∀ b b', W.kind b = .animal → W.kind b' = .human → st (W.lineage b) ≤ st (W.lineage b')

noncomputable abbrev contractOf (F : Frame) : Contract F.W :=
  Assemble.assemble LawS {l | l.animal ≠ 2}
    { State := Fin 3, states := Finset.univ, bad := fun s b => F.W.actor b ∧ (F.key b).1 % 3 = s.val
      bad_actor := fun _ _ h => h.1
      some_bad := fun s => ⟨F.ind s.val, F.ind_actor _, by rw [F.ind_key]; exact Nat.mod_eq_of_lt s.isLt⟩
      some_good := fun s => ⟨F.ind (s.val + 1), F.ind_actor _, fun h => by
        have h2 : (s.val + 1) % 3 = s.val := by
          have := h.2
          rwa [F.ind_key] at this
        have h3 := s.isLt
        omega⟩
      bad_possible := fun b hb => ⟨⟨⟨(F.key b).1 % 3, Nat.mod_lt _ (by norm_num)⟩, hb, rfl⟩,
        ⟨⟨((F.key b).1 + 1) % 3, Nat.mod_lt _ (by norm_num)⟩, fun h => by
          have h2 : (F.key b).1 % 3 = ((F.key b).1 + 1) % 3 := h.2
          omega⟩⟩
      chance := F.ch, chance_pos := F.ch_pos, standing := F.st, standing_split := F.standing_split
      copies_equal := F.copies_equal, persons_equal := F.persons_equal, animal_lower := F.animal_lower }
    { welfare := fun l s b => welS l s (F.key b), suffering := fun l s b => sufS l s (F.key b)
      share := fun _ _ _ => 0, good := fun _ _ e => e, env := fun l _ p n => envP l p n
      use := fun l _ p n => useP l p n, regen := fun _ _ => 3
      suffering_nonneg := fun l s b => sufS_nonneg l s _
      suffering_sentient := fun _ _ b h => absurd (F.sentient b) h
      welfare_eq := fun l s b => by
        show welS l s (F.key b) = envP l (F.W.place b) (F.W.gen b) - sufS l s (F.key b)
        rw [F.place_earth, F.gen_key]
        rfl
      good_mono_share := fun _ _ _ _ _ => le_rfl, good_mono_env := fun _ _ _ _ h => h
      use_nonneg := fun l _ p n => useP_nonneg l p n, env_nonneg := fun l _ p n => envP_nonneg l p n
      env_step := fun l _ p n => envP_step l p n, regen_mono := fun _ _ _ _ => le_rfl
      budget := fun l _ p n _ _ => by simp [useP_nonneg] }
    (N := { holds := fun l b _ => l.right = true ∨ F.key b ≠ (0, false)
            free := fun l b _ => l.liberty = true ∨ F.key b ≠ (0, false), inForce := fun l _ => l.measure = true
            without := fun l _ => {l with measure := false}, without_feasible := fun _ _ h _ => h
            Office := Fin 2, coercive := fun _ => True
            checks := fun l o' o => (o' = 1 ∧ o = 0 ∧ l.check = true) ∨ (o' = 0 ∧ o = 1)
            needs := fun l _ => if l.check then Set.univ else {0}, Level := Fin 2, smaller := fun j k => j < k
            assigned := fun l _ => l.level, smaller_scope := fun _ _ _ => subset_rfl
            smaller_irrefl := fun j => lt_irrefl j })

def kindS (i : Fin 3) : Kind := if i = 0 then .human else .merged

def linS (b : ℕ × Fin 3) : ℕ × Bool := (b.1, decide (b.2 ≠ 0))

abbrev socWorld : World where
  Being := ℕ × Fin 3
  Entity := Unit
  kind b := kindS b.2
  substrate _ := .body
  place _ := .earth
  gen b := b.1
  sentient _ := True
  party _ := True
  actor b := b.2 = 0
  members _ := {(0, 0)}
  Right := Unit
  capable _ _ := True
  Liberty := Unit
  Lineage := ℕ × Bool
  lineage := linS
  lives b := by
    obtain ⟨n, i⟩ := b
    show (kindS i).Lives .body
    unfold kindS
    split_ifs <;> simp [Kind.Lives]
  entity_backed _ := ⟨(0, 0), Set.mem_singleton _⟩
  animal_sentient _ _ := trivial
  animal_not_party b h := by
    obtain ⟨n, i⟩ := b
    change kindS i = .animal at h
    unfold kindS at h
    split_ifs at h
  earth_now _ _ := rfl
  finite_upto T := ((Set.finite_le_nat T).prod Set.finite_univ).subset fun _ hb =>
    Set.mem_prod.2 ⟨hb, Set.mem_univ _⟩
  lineage_kind b b' h := by
    obtain ⟨n, i⟩ := b
    obtain ⟨n', i'⟩ := b'
    change linS (n, i) = linS (n', i') at h
    show kindS i = kindS i'
    fin_cases i <;> fin_cases i' <;> simp_all [linS, kindS]
  finite_lineage L := ((Set.finite_le_nat L.1).prod Set.finite_univ).subset fun b hb =>
    Set.mem_prod.2 ⟨show b.1 ≤ L.1 by
      have h : linS b = L := hb
      rw [← h]; exact le_rfl, Set.mem_univ _⟩
  lineage_single b b' h hk := by
    obtain ⟨n, i⟩ := b
    obtain ⟨n', i'⟩ := b'
    change linS (n, i) = linS (n', i') at h
    change kindS i = .animal at hk
    fin_cases i <;> fin_cases i' <;> simp_all [linS, kindS]

theorem linS_eq_ind (b : ℕ × Fin 3) (n : ℕ) : linS b = (n, false) ↔ b = (n, 0) := by
  obtain ⟨m, i⟩ := b
  fin_cases i <;> simp [linS]

theorem linS_eq_merged (b : ℕ × Fin 3) (n : ℕ) : linS b = (n, true) ↔ b.1 = n ∧ b.2 ≠ 0 := by
  obtain ⟨m, i⟩ := b
  fin_cases i <;> simp [linS]

theorem copiesS_false (m : ℕ) : (socWorld.finite_lineage (m, false)).toFinset = {(m, 0)} := by
  ext b
  rw [Set.Finite.mem_toFinset, Finset.mem_singleton]
  exact linS_eq_ind b m

theorem copiesS_true (m : ℕ) : (socWorld.finite_lineage (m, true)).toFinset = {(m, 1), (m, 2)} := by
  ext ⟨n, i⟩
  rw [Set.Finite.mem_toFinset]
  fin_cases i <;> simp [linS]

noncomputable def chS (b : ℕ × Fin 3) : ℝ := if b.2 = 0 then 1 / 2 else 1 / 4

noncomputable abbrev F₁ : Frame where
  W := socWorld
  key := linS
  gen_key _ := rfl
  place_earth _ := rfl
  sentient _ := trivial
  ind n := (n, 0)
  ind_key n := by simp [linS]
  ind_actor _ := rfl
  ch := chS
  ch_pos b := by unfold chS; split_ifs <;> norm_num
  st _ := 1 / 2
  standing_split L := by
    rcases L with ⟨m, _ | _⟩
    · show ∑ b ∈ (socWorld.finite_lineage (m, false)).toFinset, chS b = 1 / 2
      rw [copiesS_false, Finset.sum_singleton]; simp [chS]
    · show ∑ b ∈ (socWorld.finite_lineage (m, true)).toFinset, chS b = 1 / 2
      rw [copiesS_true, Finset.sum_pair (by simp)]
      norm_num [chS]
  copies_equal b b' h := by
    obtain ⟨n, i⟩ := b
    obtain ⟨n', i'⟩ := b'
    change linS (n, i) = linS (n', i') at h
    show chS (n, i) = chS (n', i')
    fin_cases i <;> fin_cases i' <;> simp_all [linS, chS]
  persons_equal _ _ _ _ := rfl
  animal_lower b _ hb _ := by
    apply le_of_lt
    obtain ⟨n, i⟩ := b
    change kindS i = .animal at hb
    unfold kindS at hb
    split_ifs at hb

noncomputable abbrev C₁ : Contract socWorld := contractOf F₁

@[simp] theorem welfare_def (l : LawS) (s : Fin 3) (b : ℕ × Fin 3) : C₁.welfare l s b = welS l s (linS b) := rfl
@[simp] theorem suffering_def (l : LawS) (s : Fin 3) (b : ℕ × Fin 3) : C₁.suffering l s b = sufS l s (linS b) := rfl
@[simp] theorem prob_def (s : Fin 3) : C₁.prob s = 1 := rfl
@[simp] theorem states_def : C₁.states = Finset.univ := rfl
@[simp] theorem chance_def (b : ℕ × Fin 3) : C₁.chance b = chS b := rfl
@[simp] theorem bad_iff (s : Fin 3) (b : ℕ × Fin 3) : C₁.bad s b ↔ b.2 = 0 ∧ b.1 % 3 = s.val := Iff.rfl
@[simp] theorem feasible_iff (l : LawS) : l ∈ C₁.feasible ↔ l.animal ≠ 2 := Iff.rfl

theorem star_feasible : lStar ∈ C₁.feasible := by simp [lStar]

theorem sufS_star (s : Fin 3) (k : ℕ × Bool) : sufS lStar s k = 0 := by
  simp [sufS, restS, penS, harmS, lStar]

theorem floor_star : C₁.Floor 2 lStar := fun s b => by
  show 2 ≤ welS lStar s (linS b)
  unfold welS
  rw [sufS_star]
  rcases (linS b) with ⟨_ | _ | _ | n, d⟩ <;> norm_num [envS, useS, lStar]

theorem le_star {l : LawS} (hc : l.check = true) (ha : l.animal ≠ 0) (s : Fin 3) (k : ℕ × Bool) :
    welS l s k ≤ welS lStar s k := by
  have h1 := sufS_nonneg l s k
  have h0 := sufS_star s k
  obtain ⟨r, m, c, v, y, e, a, x, w, o, u, g⟩ := l
  simp only at hc ha
  subst hc
  have h2 : envS true a e k.1 ≤ envS true 1 true k.1 := by
    rcases k with ⟨_ | _ | _ | n, d⟩ <;> cases e <;> simp [envS, useS, ha] <;> norm_num
  simp only [welS, lStar] at h0 ⊢
  linarith

theorem below_of_noCheck {l : LawS} (h : l.check = false) : welS l 0 (1, false) < 2 := by
  have h1 := sufS_nonneg l 0 (1, false)
  have hu := useS_nonneg l.check l.animal l.sustain 0
  have : 8 ≤ sufS l 0 (1, false) := by
    have := restS_nonneg l 0 (1, false)
    have hh : harmS l.check 0 (1, false) = 8 := by simp [harmS, h]
    unfold sufS
    rw [hh]
    linarith
  simp only [welS, envS]
  linarith

theorem below_of_noProtection {l : LawS} (h : l.animal = 0) (s : Fin 3) : welS l s (0, false) < 2 := by
  have : 2 ≤ sufS l s (0, false) := by
    unfold sufS restS
    have := penS_nonneg l
    have := harmS_nonneg l.check s (0, false)
    simp only [h, ite_true]
    split_ifs <;> linarith
  simp only [welS, envS]
  linarith

theorem justified_star : C₁.Justified lStar := by
  refine ⟨star_feasible, fun l' _ => ?_⟩
  by_cases hc : l'.check = true
  · by_cases ha : l'.animal = 0
    · exact Contract.not_superior_of_floor floor_star ⟨0, (0, 0), by simpa [linS] using below_of_noProtection ha 0⟩
    · exact Contract.not_superior_of_le fun s b => le_star hc ha s (linS b)
  · exact Contract.not_superior_of_floor floor_star
      ⟨0, (1, 0), by simpa [linS] using below_of_noCheck (Bool.eq_false_iff.2 hc)⟩

theorem envS_check (a : Fin 3) (e : Bool) (n : ℕ) :
    envS true a e n = envS false a e n - if n = 1 then 1 else 0 := by
  rcases n with _ | _ | _ | n <;> simp [envS, useS] <;> ring

theorem welS_check {l : LawS} (hl : l.check = false) (s : Fin 3) (k : ℕ × Bool) :
    welS {l with check := true} s k =
      welS l s k + (if s = 0 ∧ k = (1, false) then 8 else 0) - (if k.1 = 1 then 1 else 0) := by
  have hr : restS {l with check := true} s k = restS l s k := rfl
  simp only [welS, sufS, hr, hl]
  rw [envS_check]
  simp [harmS]
  ring

theorem welS_right {l : LawS} (h : l.right = false) (s : Fin 3) (k : ℕ × Bool) :
    welS {l with right := true} s k = welS l s k + if k = (0, false) then 1 else 0 := by
  obtain ⟨r, m, c, v, y, e, a, x, w, o, u, g⟩ := l
  simp only at h
  subst h
  by_cases hk : k = (0, false) <;> simp [welS, sufS, restS, penS, hk] <;> ring

theorem welS_measure {l : LawS} (h : l.measure = true) (s : Fin 3) (k : ℕ × Bool) :
    welS {l with measure := false} s k = welS l s k - if k = (0, false) then 1 else 0 := by
  obtain ⟨r, m, c, v, y, e, a, x, w, o, u, g⟩ := l
  simp only at h
  subst h
  by_cases hk : k = (0, false) <;> simp [welS, sufS, restS, penS, hk] <;> ring

theorem welS_level (l : LawS) (s : Fin 3) (k : ℕ × Bool) :
    welS {l with level := 0} s k = welS {l with level := 1} s k + if k = (0, false) then 1 else 0 := by
  obtain ⟨r, m, c, v, y, e, a, x, w, o, u, g⟩ := l
  by_cases hk : k = (0, false) <;> simp [welS, sufS, restS, penS, hk] <;> ring

theorem welS_liberty {l : LawS} (h : l.liberty = false) (s : Fin 3) (k : ℕ × Bool) :
    welS {l with liberty := true} s k = welS l s k + if k = (0, false) then 1 else 0 := by
  obtain ⟨r, m, c, v, y, e, a, x, w, o, u, g⟩ := l
  simp only at h
  subst h
  by_cases hk : k = (0, false) <;> simp [welS, sufS, restS, penS, hk] <;> ring

theorem welfare_right {l : LawS} (h : l.right = false) (s : Fin 3) (c : ℕ × Fin 3) :
    C₁.welfare {l with right := true} s c = C₁.welfare l s c + if c = (0, 0) then 1 else 0 := by
  simp only [welfare_def, welS_right h, linS_eq_ind]

theorem welfare_measure {l : LawS} (h : l.measure = true) (s : Fin 3) (c : ℕ × Fin 3) :
    C₁.welfare {l with measure := false} s c = C₁.welfare l s c - if c = (0, 0) then 1 else 0 := by
  simp only [welfare_def, welS_measure h, linS_eq_ind]

theorem welfare_level (l : LawS) (s : Fin 3) (c : ℕ × Fin 3) :
    C₁.welfare {l with level := 0} s c = C₁.welfare {l with level := 1} s c + if c = (0, 0) then 1 else 0 := by
  simp only [welfare_def, welS_level, linS_eq_ind]

theorem welfare_liberty {l : LawS} (h : l.liberty = false) (s : Fin 3) (c : ℕ × Fin 3) :
    C₁.welfare {l with liberty := true} s c = C₁.welfare l s c + if c = (0, 0) then 1 else 0 := by
  simp only [welfare_def, welS_liberty h, linS_eq_ind]

theorem le_liberty (l : LawS) (s : Fin 3) (c : ℕ × Fin 3) :
    C₁.welfare l s c ≤ C₁.welfare {l with liberty := true} s c := by
  cases h : l.liberty
  · rw [welfare_liberty h]
    split_ifs <;> norm_num
  · obtain ⟨r, m, k, v, y, e, a, x, w, o, u, g⟩ := l
    simp only at h
    subst h
    exact le_rfl

theorem linS_zero_false {b c : ℕ × Fin 3} (hc : linS c = (0, false)) (hb : linS b = (0, false)) : c = b := by
  obtain ⟨n, i⟩ := b
  obtain ⟨m, j⟩ := c
  simp only [linS, Prod.mk.injEq, decide_eq_false_iff_not, not_not] at hb hc
  rw [hb.1, hb.2, hc.1, hc.2]

def ownerS : socWorld.Being ⊕ socWorld.Entity → socWorld.Being
  | .inl b => if b = (3, 0) then (0, 0) else b
  | .inr _ => (0, 0)

noncomputable def instS : Institutions C₁ where
  lift l _ _ := {l with liberty := true}
  isLift := ⟨fun _ _ _ => Or.inl rfl, fun _ _ _ _ _ _ => Or.inl rfl⟩
  exact l b x hx _ := by
    have hb : linS b = (0, false) := by by_contra h; exact hx (Or.inr h)
    exact { frees := Or.inl rfl
            free_else := fun c _ hc => iff_of_true (Or.inl rfl)
              (Or.inr fun e => hc ⟨linS_zero_false e hb, Subsingleton.elim _ _⟩)
            holds_eq := fun _ _ => Iff.rfl, checks_eq := fun _ _ => Iff.rfl, needs_eq := fun _ => rfl
            assigned_eq := fun _ => rfl, inForce_eq := fun _ => Iff.rfl }
  feasible_of_exact _ _ _ hl _ _ _ _ := hl
  competent _ _ := True
  holder o := (o.val, 0)
  holder_actor _ := rfl
  move l _ j := {l with level := j}
  move_assigned _ _ _ := rfl
  can _ _ := True
  seat _ := .earth
  Ann := LawS
  ann l := l
  owner := ownerS
  owner_member _ := Set.mem_singleton _

@[simp] theorem holder_def (o : Fin 2) : instS.holder o = (o.val, 0) := rfl

theorem bad_ownerS (s : Fin 3) (b : ℕ × Fin 3) : C₁.bad s (ownerS (.inl b)) ↔ C₁.bad s b := by
  simp only [ownerS]
  split_ifs with h
  · subst h; simp [linS]
  · exact Iff.rfl

theorem not_sameS_01 : ¬ instS.toControl.Same (instS.holder 0) (instS.holder 1) := fun h => by
  rcases h with h | h
  · simp [linS] at h
  · simp [instS, ownerS] at h

theorem not_sameS_10 : ¬ instS.toControl.Same (instS.holder 1) (instS.holder 0) := fun h => by
  rcases h with h | h
  · simp [linS] at h
  · simp [instS, ownerS] at h

theorem stops_iff (s : Fin 3) :
    (C₁.bad s (instS.holder 0) ∧ ¬ C₁.bad s (instS.holder 1)) ↔ s = 0 := by
  fin_cases s <;> simp [linS]

noncomputable def remedyS (l : LawS) (hl : l.check = false) :
    Checks.Remedy C₁ instS.holder l {l with check := true} where
  acting := 0
  checking := 1
  distinct := by decide
  affected := {(1, 0), (1, 1), (1, 2)}
  harm b := if b = (1, 0) then 8 else 0
  cost _ b := if b.1 = 1 then 1 else 0
  harm_nonneg b := by split_ifs <;> norm_num
  cost_nonneg _ b := by split_ifs <;> norm_num
  harm_out b hb := by
    have : b ≠ (1, 0) := fun h => hb (by simp [h])
    simp [this]
  cost_out _ b hb := by
    have : b.1 ≠ 1 := fun h => hb (by
      obtain ⟨n, i⟩ := b
      simp only at h
      subst h
      fin_cases i <;> simp)
    simp [this]
  welfare_eq s b := by
    obtain ⟨n, i⟩ := b
    fin_cases s <;> fin_cases i <;> simp [linS, welS_check hl]

theorem prevented_eq (l : LawS) (hl : l.check = false) (s : Fin 3) (b : ℕ × Fin 3) :
    (remedyS l hl).prevented s b = if s = 0 ∧ b = (1, 0) then 8 else 0 := by
  unfold Checks.Remedy.prevented
  fin_cases s <;> simp [remedyS, linS]

theorem worth (l : LawS) (hl : l.check = false) : (remedyS l hl).Worth := by
  unfold Checks.Remedy.Worth Checks.Remedy.burden Checks.Remedy.gain
  simp only [prevented_eq]
  simp [remedyS, chS, Fin.sum_univ_three]
  norm_num

theorem restS_one (l : LawS) (s : Fin 3) (d : Bool) :
    restS l s (1, d) = if l.animal = 0 then 2 else 0 := by
  simp [restS]

theorem wp_eq (l : LawS) (hl : l.check = false) (s : Fin 3) (b : ℕ × Fin 3) (hb : b.1 = 1) :
    C₁.welfare l s b + (remedyS l hl).prevented s b =
      envS false l.animal l.sustain 1 - if l.animal = 0 then 2 else 0 := by
  rw [prevented_eq]
  obtain ⟨n, i⟩ := b
  simp only at hb
  subst hb
  simp only [welfare_def, welS, sufS, linS, restS_one, hl]
  by_cases hs : s = 0 <;> fin_cases i <;> simp [hs, harmS] <;> ring

theorem progressive (l : LawS) (hl : l.check = false) : (remedyS l hl).Progressive := by
  intro s b s' b' hp hc
  have hb' : b'.1 = 1 := by
    by_contra h
    have : (remedyS l hl).cost s' b' = 0 := by simp [remedyS, h]
    linarith
  have hsb : s = 0 ∧ b = (1, 0) := by
    rw [prevented_eq] at hp
    by_contra h
    rw [if_neg h] at hp
    exact lt_irrefl _ hp
  obtain ⟨rfl, rfl⟩ := hsb
  have hc1 : (remedyS l hl).cost s' b' = 1 := by simp [remedyS, hb']
  have e1 := wp_eq l hl 0 (1, 0) rfl
  have e2 := wp_eq l hl s' b' hb'
  have e3 : (remedyS l hl).prevented 0 (1, 0) = 8 := by rw [prevented_eq]; simp
  have e4 := (remedyS l hl).prevented_nonneg s' b'
  rw [(remedyS l hl).welfare_eq' s' b', hc1]
  constructor <;> linarith

theorem checkPremiseS : Checks.CheckPremiseC C₁ instS.holder instS.toControl where
  holder_actor _ := rfl
  office l hf o hn := by
    fin_cases o
    · have hl : l.check = false := by
        cases h : l.check
        · rfl
        · exact absurd ⟨1, not_sameS_10, Or.inl ⟨rfl, rfl, h⟩⟩ hn
      exact ⟨{l with check := true}, hf, remedyS l hl, rfl, Or.inl ⟨rfl, rfl, rfl⟩, worth l hl, progressive l hl⟩
    · exact absurd ⟨0, not_sameS_01, Or.inr ⟨rfl, rfl⟩⟩ hn
  act l hf a _ hn := by
    have hl : l.check = false := by
      cases h : l.check
      · rfl
      · exact absurd ⟨0, 1, not_sameS_01, by simp [h], by simp [h]⟩ hn
    exact ⟨{l with check := true}, hf, remedyS l hl, by simp [remedyS], by simp [remedyS], worth l hl,
      progressive l hl⟩

theorem nonRival (r : Unit) : EqualRights.NonRival C₁ r := ⟨fun l hf b _ hn => by
  have hn' : ¬ (l.right = true ∨ linS b ≠ (0, false)) := hn
  have hr : l.right = false := by
    cases h : l.right
    · rfl
    · exact absurd (Or.inl h) hn'
  have hb : b = (0, 0) := (linS_eq_ind b 0).1 (by by_contra h; exact hn' (Or.inr h))
  subst hb
  refine ⟨{l with right := true}, hf, fun s c hc => ?_, fun s => ?_, 0, ?_⟩
  · rw [welfare_right hr, if_neg hc, add_zero]
  · rw [welfare_right hr, if_pos rfl]; linarith
  · rw [welfare_right hr, if_pos rfl]; linarith⟩

theorem premiseAmong (alike : ℕ × Fin 3 → ℕ × Fin 3 → Prop) : EqualRights.PremiseAmong C₁ alike :=
  ⟨fun r => Or.inl (nonRival r)⟩

theorem measuresMatter : Proportionality.MeasuresMatter C₁ :=
  ⟨fun l m hm hidle => by
    have h := hidle 0 (0, 0)
    rw [show C₁.without l m = {l with measure := false} from rfl, welfare_measure hm] at h
    simp at h⟩

theorem reassign : Subsidiarity.Reassign C₁ instS.move instS.can where
  feasible _ hf _ _ _ := hf
  assigned _ _ _ := rfl
  self _ _ _ _ := rfl
  twice _ _ _ _ _ _ := rfl

theorem level_paretoBetter (l : LawS) (t : Unit) :
    C₁.ParetoBetter (instS.move l t 0) (instS.move l t 1) :=
  ⟨fun s c => by
    show C₁.welfare {l with level := 1} s c ≤ C₁.welfare {l with level := 0} s c
    rw [welfare_level]; split_ifs <;> norm_num,
  0, (0, 0), by
    show C₁.welfare {l with level := 1} 0 (0, 0) < C₁.welfare {l with level := 0} 0 (0, 0)
    rw [welfare_level, if_pos rfl]; linarith⟩

theorem capable_all (j : Fin 2) (t : Unit) : Contract.Capable C₁ instS.move instS.can j t := by
  refine ⟨fun _ _ => trivial, trivial, fun l _ k hjk _ => ?_⟩
  obtain ⟨rfl, rfl⟩ := Joint.smaller_eq (show j < k from hjk)
  exact Contract.prefers_of_le (level_paretoBetter l t).1

theorem devolution : Subsidiarity.DevolutionC C₁ instS.move instS.can :=
  ⟨fun l _ t j k hjk _ _ => by
    obtain ⟨rfl, rfl⟩ := Joint.smaller_eq (show j < k from hjk)
    exact (Contract.superior_of_paretoBetter (level_paretoBetter l t)).2⟩

theorem unable : Subsidiarity.UnableC C₁ instS.move instS.can :=
  ⟨fun _ _ t hn => absurd (capable_all _ t) hn⟩

theorem suffering_star (s : Fin 3) (b : ℕ × Fin 3) : C₁.suffering lStar s b = 0 := sufS_star s _

theorem not_spares (l' : LawS) : ¬ Suffering.Spares C₁ l' lStar :=
  Joint.not_spares_of_no_suffering (C := C₁) suffering_star l'

theorem triageAt : Suffering.TriageAt C₁ lStar := Joint.triageAt_of_no_suffering (C := C₁) suffering_star

theorem sovereign : Freedom.Sovereign C₁ instS.competent instS.lift :=
  ⟨fun l b _ s _ _ _ _ => le_liberty l s b⟩

theorem atGenS (n : ℕ) : socWorld.atGen .earth n = {(n, 0), (n, 1), (n, 2)} := by
  ext ⟨m, i⟩
  have h : (m, i) ∈ socWorld.atGen .earth n ↔ m = n := by
    unfold World.atGen
    rw [Finset.mem_filter, World.mem_upto]
    exact ⟨fun h => h.2.2, fun h => ⟨le_of_eq h, rfl, h⟩⟩
  rw [h]
  fin_cases i <;> simp

theorem oneEarthGen_of_chS (C : Contract socWorld) (hc : ∀ b, C.chance b = chS b) (hne : Nonempty C.State) :
    Environment.OneEarthGen C where
  on_earth _ := rfl
  gen_surjective n := ⟨(n, 0), rfl⟩
  weight_eq n := by
    rw [atGenS n, atGenS 0]
    simp [hc, chS]
  nonempty := hne

theorem oneEarthGen : Environment.OneEarthGen C₁ := oneEarthGen_of_chS C₁ (fun _ => rfl) ⟨0⟩

theorem presentEnv : PresentEnv C₁ 2 := ⟨fun _ _ => rfl⟩

theorem mattersEnough : Environment.MattersEnough C₁ 2 2 0 1 0 :=
  Joint.mattersEnough_of_amenity (fun _ _ e _ _ => show e ≤ 2 + (e - 2) by linarith) (fun _ _ => le_rfl)

theorem pBad_eq {b : ℕ × Fin 3} (hb : socWorld.actor b) : C₁.pBad b = 1 := by
  replace hb : b.2 = 0 := hb
  simp only [Contract.pBad, Finset.sum_filter, Fin.sum_univ_three]
  have h : b.1 % 3 = 0 ∨ b.1 % 3 = 1 ∨ b.1 % 3 = 2 := by omega
  rcases h with h | h | h <;> simp [h, hb, linS]

theorem badMinority : BadMinority C₁ :=
  ⟨fun b hb => by
    rw [pBad_eq hb]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num⟩

theorem premisesV3S : Derived.PremisesV3 C₁ instS lStar where
  equal_rights := premiseAmong _
  measures_matter := measuresMatter
  checks := checkPremiseS
  reassign := reassign
  devolution := devolution
  unable := unable
  triage := triageAt
  sovereign := sovereign
  one_earth := oneEarthGen
  environment := ⟨2, 2, 0, 1, 0, presentEnv, mattersEnough, lStar, star_feasible, floor_star⟩

def permitsS (l : LawS) : Prop := l.check = false

def killsS (l : LawS) : Prop := l.measure = false

noncomputable abbrev rulesS : List (Set LawS) :=
  C₁.TRulesV5 instS.toLiberties (fun _ _ _ => False) (fun _ _ _ => False) permitsS killsS

theorem star_meets_rulesS : ∀ R ∈ rulesS, lStar ∈ R := by
  intro R hR
  simp only [rulesS, Contract.TRulesV5, List.mem_cons, List.not_mem_nil, or_false] at hR
  rcases hR with rfl | rfl | rfl
  · exact Contract.mem_paternalismRules_of_free instS.toLiberties fun _ _ => Or.inl rfl
  · show ¬ permitsS lStar
    simp [permitsS, lStar]
  · show ¬ killsS lStar
    simp [killsS, lStar]

theorem star_mem_orderLS : lStar ∈ C₁.OrderL instS 2 rulesS := by
  have hP := Derived.justified_principlesV3 instS justified_star premisesV3S
  exact Contract.mem_stepFloor (Contract.justifiedRules_of_justified justified_star star_meets_rulesS)
    (Derived.justified_veiledV3 instS justified_star premisesV3S) (Contract.weighedFreedomStrict_of_free fun _ _ => Or.inl rfl)
    hP.checks_and_balances hP.equal_rights floor_star

theorem orderL_meetsS {l : LawS} (hl : l ∈ C₁.OrderL instS 2 rulesS) : ∀ R ∈ rulesS, l ∈ R :=
  Contract.orderL_mem_rules hl ⟨lStar, star_feasible, star_meets_rulesS⟩

theorem orderLS_binds {l : LawS} (hl : l ∈ C₁.OrderL instS 2 rulesS) :
    l ∈ C₁.PaternalismRules instS.toLiberties (fun _ _ _ => False) (fun _ _ _ => False) ∧ ¬ permitsS l ∧
      ¬ killsS l :=
  ⟨orderL_meetsS hl (C₁.PaternalismRules instS.toLiberties (fun _ _ _ => False) (fun _ _ _ => False))
      (by simp [rulesS, Contract.TRulesV5]),
    orderL_meetsS hl (Contract.TortureRule C₁ permitsS) (by simp [rulesS, Contract.TRulesV5]),
    orderL_meetsS hl (Contract.SacrificeRule C₁ killsS) (by simp [rulesS, Contract.TRulesV5])⟩

noncomputable def furtherS : Set LawS := C₁.TortureRule permitsS ∩ C₁.SacrificeRule killsS

theorem star_mem_orderRS :
    lStar ∈ C₁.OrderR instS 2 (fun _ _ _ => False) (fun _ _ _ => False) furtherS := by
  have hP := Derived.justified_principlesV3 instS justified_star premisesV3S
  have hmem : lStar ∈ C₁.PaternalismRules instS.toLiberties (fun _ _ _ => False) (fun _ _ _ => False) ∩
      furtherS :=
    ⟨Contract.mem_paternalismRules_of_free instS.toLiberties fun _ _ => Or.inl rfl,
      by show ¬ permitsS lStar; simp [permitsS, lStar], by show ¬ killsS lStar; simp [killsS, lStar]⟩
  exact Contract.mem_stepFloor
    ⟨fun _ => Contract.justifiedWithin_of_justified justified_star hmem,
      fun h => absurd ⟨lStar, hmem, star_feasible⟩ h⟩
    (Derived.justified_veiledV3 instS justified_star premisesV3S) (Contract.weighedFreedomStrict_of_free fun _ _ => Or.inl rfl)
    hP.checks_and_balances hP.equal_rights floor_star

theorem orderR_meetsS {l : LawS}
    (hl : l ∈ C₁.OrderR instS 2 (fun _ _ _ => False) (fun _ _ _ => False) furtherS) : l ∈ furtherS :=
  Contract.orderR_no_derogation hl
    ⟨lStar, ⟨Contract.mem_paternalismRules_of_free instS.toLiberties fun _ _ => Or.inl rfl,
      by show ¬ permitsS lStar; simp [permitsS, lStar], by show ¬ killsS lStar; simp [killsS, lStar]⟩,
      star_feasible⟩

noncomputable def fundS : Fund C₁ where
  victims := {(1, 0)}
  payers := {(2, 0)}
  base l s b := C₁.welfare l s b - (if b = (1, 0) then harmS l.check s (1, false) else 0) +
    (if b = (2, 0) then harmS l.check s (1, false) else 0)
  fromFines _ _ := 0
  levy l s b := if b = (2, 0) then harmS l.check s (1, false) else 0
  payout l s b := if b = (1, 0) then harmS l.check s (1, false) else 0
  fromFines_nonneg _ _ := le_rfl
  levy_nonneg l s b := by
    split_ifs
    · exact harmS_nonneg _ _ _
    · exact le_rfl
  payout_nonneg l s b := by
    split_ifs
    · exact harmS_nonneg _ _ _
    · exact le_rfl
  levy_out l s b hb := by
    simp only [Finset.mem_singleton] at hb
    simp [hb]
  payout_out l s b hb := by
    simp only [Finset.mem_singleton] at hb
    simp [hb]
  balance l s := by simp
  welfare_eq _ _ _ := by ring

theorem fund_victims : fundS.victims.Nonempty := ⟨(1, 0), Finset.mem_singleton_self _⟩

def lNoCheck : LawS := {lStar with check := false}

def lDeplete : LawS := {lStar with sustain := false}

def lBad : LawS := {lStar with right := false, check := false, level := 1, liberty := false, sustain := false}

theorem not_checkedS {l : LawS} (h : l.check = false) : ¬ C₁.CheckedC instS.holder instS.toControl l := by
  intro hc
  obtain ⟨o', -, h1 | h1⟩ := hc.1 0
  · rw [h] at h1; exact absurd h1.2.2 (by decide)
  · exact absurd h1.2 (by decide)

theorem not_forGood {l : LawS} (h : l.sustain = false) : ¬ C₁.ProtectsEnvForGood l := by
  refine fun hp => hp ⟨1, one_pos, fun s => Filter.eventually_atTop.2 ⟨1, fun n hn => ?_⟩⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨r, m, c, v, y, e, a, x, w, o, u, g⟩ := l
  simp only at h
  subst h
  show envS c a false (k + 1) ≤ envS c a false 0 - 1
  rcases (em (a = 0)) with ha | ha <;> rcases k with _ | _ | k <;> cases c <;> simp [envS, useS, ha] <;> norm_num

theorem checks_biteS : ∃ l' ∈ C₁.feasible, ¬ C₁.CheckedC instS.holder instS.toControl l' :=
  ⟨lNoCheck, by simp [lNoCheck, lStar], not_checkedS rfl⟩

theorem environment_biteS : ∃ l' ∈ C₁.feasible, ¬ C₁.ProtectsEnvForGood l' :=
  ⟨lDeplete, by simp [lDeplete, lStar], not_forGood rfl⟩

theorem paternalism_bites :
    lBad ∉ C₁.PaternalismRules instS.toLiberties (fun _ _ _ => False) (fun _ _ _ => False) ∧
      ∀ l ∈ C₁.OrderL instS 2 rulesS,
        l ∈ C₁.PaternalismRules instS.toLiberties (fun _ _ _ => False) (fun _ _ _ => False) := by
  refine ⟨fun h => h.1 (0, 0) () (by simp [lBad, lStar, linS]) (by simp [instS, lBad, lStar]) ?_, fun l hl =>
    orderL_meetsS hl _ (by simp [rulesS, Contract.TRulesV5])⟩
  have e : C₁.judged instS.competent lBad (instS.lift lBad (0, 0) ()) (0, 0) =
      C₁.welfare {lBad with liberty := true} := by
    funext s c
    simp only [Contract.judged]
    split_ifs
    · exact max_eq_left (le_liberty lBad s c)
    · rfl
  rw [e]
  exact (Contract.superior_of_paretoBetter (C := C₁) ⟨le_liberty lBad, 0, (0, 0), by
    rw [welfare_liberty rfl, if_pos rfl]; linarith⟩).1

theorem torture_bites :
    (∃ l ∈ C₁.feasible, permitsS l) ∧ ∀ l ∈ C₁.OrderL instS 2 rulesS, ¬ permitsS l :=
  ⟨⟨lNoCheck, by simp [lNoCheck, lStar], rfl⟩, fun _ hl => (orderLS_binds hl).2.1⟩

theorem sacrifice_bites :
    (∃ l ∈ C₁.feasible, killsS l) ∧ ∀ l ∈ C₁.OrderL instS 2 rulesS, ¬ killsS l :=
  ⟨⟨{lStar with measure := false}, by simp [lStar], rfl⟩, fun _ hl => (orderLS_binds hl).2.2⟩

theorem kind_ind (n : ℕ) : socWorld.kind (n, 0) = .human := by simp [kindS]

theorem kind_all (a : ℕ × Fin 3) : socWorld.kind a = .human ∨ socWorld.kind a = .merged := by
  show kindS a.2 = .human ∨ kindS a.2 = .merged
  unfold kindS
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem byCapacityS : ByCapacity C₁ (fun _ => 1) (fun x => x / 2) :=
  ⟨fun x y h => by linarith, fun _ => by norm_num⟩

def lNoRight : LawS := {lStar with right := false}

theorem welfare_noRight (s : Fin 3) (c : ℕ × Fin 3) :
    C₁.welfare lStar s c = C₁.welfare lNoRight s c + if c = (0, 0) then 1 else 0 :=
  welfare_right (l := lNoRight) rfl s c

theorem noRight_feasible : lNoRight ∈ C₁.feasible := by simp [lNoRight, lStar]

theorem spares : Contract.Spares C₁ lNoRight lStar (fun _ c => if c = (0, 0) then 1 else 0) :=
  ⟨fun s c => by rw [welfare_noRight s c]; ring, fun _ c => by split_ifs <;> norm_num,
    ⟨0, (0, 0), by simp⟩⟩

theorem noRight_not_justified : ¬ C₁.Justified lNoRight :=
  spares.not_justified star_feasible

theorem socialCost : Contract.SocialCost C₁ {(0, 0)} lNoRight lStar (fun s => C₁.welfare lStar s (0, 0)) 1 0 :=
  ⟨fun s => by
      rw [Contract.total, Finset.sum_singleton]
      have h := welfare_noRight s (0, 0)
      rw [if_pos rfl] at h
      linarith,
    fun s => by rw [Contract.total, Finset.sum_singleton]; ring,
    fun s c hc => by
      have hne : c ≠ (0, 0) := fun h => hc (by simp [h])
      have h := welfare_noRight s c
      rw [if_neg hne] at h
      linarith⟩

theorem waste : Contract.Waste C₁ {(0, 0)} lNoRight lStar := socialCost.toWaste (by norm_num)

theorem tenancy : Contract.Tenancy C₁ lNoRight lStar (1, 0) (0, 0) :=
  ⟨by decide, fun s => by rw [welfare_noRight]; simp, ⟨0, by rw [welfare_noRight]; simp⟩,
    fun s => by rw [welfare_noRight]; simp,
    fun s c hc _ => by rw [welfare_noRight]; simp [hc]⟩

theorem continues : Contract.Continues C₁ :=
  Catastrophe.continues_of_humans C₁ fun n => ⟨(n, 0), rfl, kind_ind n,
    fun b' h => (linS_eq_ind b' n).1 (h.trans (show linS (n, 0) = (n, false) by simp [linS]))⟩

theorem welfare_star_zero (s : Fin 3) : C₁.welfare lStar s (0, 0) = 2 := by
  simp [welS, sufS_star, envS, linS]

theorem unharmed : Contract.Unharmed C₁ lNoRight lStar (0, 0) := fun s c hc => by
  rw [welfare_noRight s c, if_neg hc, add_zero]

theorem paretoBetter_one : C₁.ParetoBetter lStar lNoRight :=
  Contract.paretoBetter_of_one unharmed (fun s => by rw [welfare_noRight s]; simp)
    ⟨0, by rw [welfare_noRight 0]; simp⟩

def provS (l : LawS) : Fin 4 → Prop
  | 0 => l.right = true
  | 1 => l.measure = true
  | 2 => l.level = 0
  | 3 => l.liberty = true

theorem welfare_noRight_zero (s : Fin 3) : C₁.welfare lNoRight s (0, 0) = 1 := by
  have h := welfare_noRight s (0, 0)
  rw [if_pos rfl, welfare_star_zero] at h
  linarith

theorem alloc_noRight :
    Contract.Alloc C₁ {(0, 0)} lNoRight Finset.univ (fun _ => -2) (fun _ _ => 1) (fun _ i => provS lNoRight i) := by
  refine ⟨fun s => ?_⟩
  rw [Contract.total, Finset.sum_singleton, welfare_noRight_zero]
  simp [Fin.sum_univ_four, provS, Contract.gated, lNoRight, lStar]
  norm_num

theorem alloc_star :
    Contract.Alloc C₁ {(0, 0)} lStar Finset.univ (fun _ => -2) (fun _ _ => 1)
      (fun s i => 0 < (fun (_ : Fin 3) (_ : Fin 4) => (1 : ℝ)) s i) := by
  refine ⟨fun s => ?_⟩
  rw [Contract.total, Finset.sum_singleton, welfare_star_zero]
  simp only [Fin.sum_univ_four, Contract.gated, zero_lt_one, ↓reduceIte]
  norm_num

theorem sorting :
    Contract.Sorting (fun (_ : Fin 3) (_ : Fin 4) => (1 : ℝ))
      (fun s i => 0 < (fun (_ : Fin 3) (_ : Fin 4) => (1 : ℝ)) s i) :=
  ⟨fun _ _ _ => zero_le_one, fun _ _ h => absurd one_pos h⟩

theorem errs : ∃ _ : Fin 3, ∃ i ∈ (Finset.univ : Finset (Fin 4)),
    (provS lNoRight i ∧ ¬ (0 : ℝ) < 1 ∧ (1 : ℝ) < 0) ∨ ((0 : ℝ) < 1 ∧ ¬ provS lNoRight i ∧ (0 : ℝ) < 1) :=
  ⟨0, 0, Finset.mem_univ _, Or.inr ⟨one_pos, by simp [provS, lNoRight, lStar], one_pos⟩⟩

theorem regressive : Contract.RegressiveTransfer C₁ {(0, 0)} lNoRight lStar 2 := by
  have hne : ∀ s b, b ≠ (0, 0) → C₁.welfare lNoRight s b = C₁.welfare lStar s b := fun s b hb => by
    rw [welfare_noRight s b, if_neg hb, add_zero]
  refine ⟨fun s b => ?_, fun s b hb => hne s b fun e => hb (by simp [e]), fun s => ?_, ⟨0, (0, 0), ?_⟩⟩
  · unfold Contract.Sorted
    by_cases hb : b = (0, 0)
    · subst hb
      rw [welfare_noRight_zero, welfare_star_zero]
      norm_num
    · rw [hne s b hb]
      exact ⟨fun h' => absurd h' (lt_irrefl _), fun h' => absurd h' (lt_irrefl _)⟩
  · rw [Finset.sum_singleton, welfare_noRight_zero, welfare_star_zero]
    have hc : (0 : ℝ) < C₁.chance (0, 0) := C₁.chance_pos _
    nlinarith
  · rw [welfare_noRight_zero, welfare_star_zero]
    norm_num

theorem restS_noCheck (s : Fin 3) (k : ℕ × Bool) : restS lNoCheck s k = 0 := by
  simp [restS, penS, lNoCheck, lStar]

theorem captured :
    Contract.Captured C₁ (0, 0) lStar lNoCheck (fun b => C₁.welfare lStar 0 b)
      (fun b => C₁.welfare lNoCheck 1 b) (fun b => C₁.welfare lNoCheck 0 b) := by
  refine ⟨fun s b => ?_, fun s b hs => ?_, fun s b hs => ?_⟩
  · simp only [welfare_def, welS, sufS_star]
  · have hs0 : s ≠ 0 := fun e => hs (by subst e; simp [linS])
    simp only [welfare_def, welS, sufS, restS_noCheck]
    simp [harmS, hs0]
  · have hs0 : s = 0 := by fin_cases s <;> simp_all [linS]
    subst hs0
    rfl

theorem captured_real : C₁.welfare lNoCheck 0 (1, 0) < C₁.welfare lNoCheck 1 (1, 0) := by
  simp only [welfare_def, welS, sufS, restS_noCheck]
  norm_num [harmS, linS, lNoCheck, lStar, envS, useS]

theorem saving : Contract.Saving C₁ lNoRight lStar (0, 0) (fun _ => 1) where
  gain s := by rw [welfare_noRight_zero, welfare_star_zero]; norm_num
  others s b hb := by rw [welfare_noRight s b, if_neg hb, add_zero]
  nonneg _ := zero_le_one
  pos := ⟨0, one_pos⟩

theorem costlier : Contract.Costlier C₁ {(0, 0)} lNoRight lStar (fun _ => 1) where
  out s b hb := by
    rw [Finset.mem_singleton] at hb
    rw [welfare_noRight s b, if_neg hb, add_zero]
  cost s := by
    simp only [Contract.total, Finset.sum_singleton]
    show C₁.welfare lNoRight s (0, 0) + 1 ≤ C₁.welfare lStar s (0, 0)
    rw [welfare_noRight_zero, welfare_star_zero]; norm_num
  nonneg _ := zero_le_one
  pos := ⟨0, one_pos⟩

theorem burns : Contract.Burns C₁ {(0, 0)} lNoRight lStar (fun _ => 1) where
  out s b hb := by
    rw [Finset.mem_singleton] at hb
    rw [welfare_noRight s b, if_neg hb, add_zero]
  total_eq s := by
    simp only [Contract.total, Finset.sum_singleton]
    show C₁.welfare lNoRight s (0, 0) = C₁.welfare lStar s (0, 0) - 1
    rw [welfare_noRight_zero, welfare_star_zero]; norm_num
  cost_nonneg _ := zero_le_one
  cost_pos := ⟨0, one_pos⟩

def lNoLiberty : LawS := {lStar with liberty := false}

theorem operatesAs : Contract.OperatesAs C₁ lNoRight lNoLiberty ∧ lNoRight ≠ lNoLiberty := by
  refine ⟨fun s b => ?_, fun h => by simpa [lNoRight, lNoLiberty, lStar] using congrArg LawS.right h⟩
  simp [welS, sufS, restS, penS, lNoRight, lNoLiberty, lStar]

theorem superior_noLiberty : C₁.Superior lStar lNoLiberty :=
  Contract.superior_of_operatesAs (Contract.superior_of_paretoBetter paretoBetter_one)
    fun s b => (operatesAs.1 s b).symm

theorem controlTogetherS : Corporations.ControlTogether C₁ instS.toControl := fun s b b' h => by
  rcases h with h | h
  · obtain ⟨n, i⟩ := b
    obtain ⟨n', i'⟩ := b'
    change linS (n, i) = linS (n', i') at h
    fin_cases i <;> fin_cases i' <;> simp_all [linS]
  · have h' : ownerS (.inl b) = ownerS (.inl b') := h
    rw [← bad_ownerS s b, h', bad_ownerS]

theorem sameS_real : instS.toControl.Same (0, 0) (3, 0) ∧ socWorld.lineage (0, 0) ≠ socWorld.lineage (3, 0) ∧
    instS.toControl.Same (1, 1) (1, 2) ∧ ((1, 1) : ℕ × Fin 3) ≠ (1, 2) :=
  ⟨Or.inr (by simp [instS, ownerS]), by simp [linS], Or.inl (by simp [linS]), by decide⟩

def ncS : Population.NeverCreated C₁ 3 where
  created l b := ¬ (l.sustain = true ∧ l.animal ≠ 0 ∧ b = (9, 0))
  absent l s b h := by
    obtain ⟨hs, ha, rfl⟩ := not_not.1 h
    obtain ⟨r, m, c, v, y, e, a, x, w, o, u, g⟩ := l
    simp only at hs ha
    subst hs
    simp [welS, sufS, restS, harmS, envS, useS, linS, ha]

theorem ncS_real : ¬ ncS.created lStar (9, 0) ∧ ncS.created lDeplete (9, 0) :=
  ⟨by simp [ncS, lStar], by simp [ncS, lDeplete, lStar]⟩

theorem deplete_child (s : Fin 3) : C₁.welfare lDeplete s (9, 0) = 1 := by
  simp [welS, sufS, restS, harmS, penS, envS, useS, linS, lDeplete, lStar]
  norm_num

theorem nc_rejectsS : C₁.Superior lStar lDeplete ∧ ¬ C₁.Justified lDeplete :=
  Population.creation_below_rejected ncS star_feasible ncS_real.1
    (fun s => by rw [deplete_child]; norm_num) ⟨0, by rw [deplete_child]; norm_num⟩
    (fun s c _ => le_star rfl (by simp [lDeplete, lStar]) s (linS c))

def lNoProt : LawS := {lStar with animal := 0}

theorem concernS :
    AnimalConcern C₁ lStar lNoProt (fun _ b => if b.1 = 2 then 1 else 0) (fun _ _ => 2) := by
  refine ⟨fun s b => ?_⟩
  obtain ⟨n, i⟩ := b
  rcases n with _ | _ | _ | n <;> simp [welS, sufS, restS, harmS, penS, envS, useS, linS, lStar, lNoProt] <;>
    norm_num

theorem noProt_feasible : lNoProt ∈ C₁.feasible := by simp [lNoProt, lStar]

theorem aw_superior : C₁.Superior lStar lNoProt :=
  concernS.superior (fun s b => show (if b.1 = 2 then (1 : ℝ) else 0) ≤ 2 by split_ifs <;> norm_num) ⟨0, (0, 0), by norm_num⟩

theorem aw_rejects : ¬ C₁.Justified lNoProt :=
  concernS.unprotected_rejected star_feasible (fun s b => show (if b.1 = 2 then (1 : ℝ) else 0) ≤ 2 by split_ifs <;> norm_num)
    ⟨0, (0, 0), by norm_num⟩

def bansUse (l : LawS) : Prop := l.animal = 2

def lBan : LawS := {lStar with animal := 2}

theorem welS_ban (s : Fin 3) (k : ℕ × Bool) :
    welS lBan s k = welS lStar s k - if k = (10, false) then 2 else 0 := by
  rcases k with ⟨_ | _ | _ | n, d⟩ <;> simp [welS, sufS, restS, harmS, penS, envS, useS, lStar, lBan]

theorem ban_limit : (∀ l ∈ C₁.feasible, ¬ bansUse l) ∧ bansUse lBan ∧ C₁.ParetoBetter lStar lBan := by
  refine ⟨fun l hl => hl, rfl, fun s b => ?_, 0, (10, 0), ?_⟩
  · simp only [welfare_def, welS_ban]; split_ifs <;> norm_num
  · simp only [welfare_def, welS_ban]; norm_num [linS]

def lNoExit : LawS := {lStar with exit := false}
def lNoWarn : LawS := {lStar with warn := false}
def lNoOwn : LawS := {lStar with own := false}
def lBurden : LawS := {lStar with unburdened := false}
def lNoGuard : LawS := {lStar with guard := false}

theorem welS_noExit (s : Fin 3) (k : ℕ × Bool) :
    welS lNoExit s k = welS lStar s k - if s = 0 ∧ k = (4, false) then 2 else 0 := by
  simp [welS, sufS, restS, harmS, penS, lStar, lNoExit]

theorem welS_noWarn (s : Fin 3) (k : ℕ × Bool) :
    welS lNoWarn s k = welS lStar s k - if s = 2 ∧ k = (5, true) then 2 else 0 := by
  simp [welS, sufS, restS, harmS, penS, lStar, lNoWarn]

theorem welS_noOwn (s : Fin 3) (k : ℕ × Bool) :
    welS lNoOwn s k = welS lStar s k - if k = (6, false) then 2 else 0 := by
  simp [welS, sufS, restS, harmS, penS, lStar, lNoOwn]

theorem welS_burden (s : Fin 3) (k : ℕ × Bool) :
    welS lBurden s k = welS lStar s k - if k = (7, false) then 2 else 0 := by
  simp [welS, sufS, restS, harmS, penS, lStar, lBurden]

theorem welS_noGuard (s : Fin 3) (k : ℕ × Bool) :
    welS lNoGuard s k = welS lStar s k - if s = 2 ∧ k = (8, true) then 2 else 0 := by
  simp [welS, sufS, restS, harmS, penS, lStar, lNoGuard]

theorem exitCap : Contract.ExitCap C₁ lNoExit lStar {(4, 0)} 1 (fun _ r => C₁.welfare lStar 0 r + 1)
    (fun s _ => if s = 0 then 3 else 1) := by
  refine ⟨fun s r hr => ?_, fun s r hr => ?_, fun s b hb => ?_⟩
  · rw [Finset.mem_singleton] at hr
    subst hr
    simp only [welfare_def, welS_noExit]
    simp only [welS, sufS_star]
    fin_cases s <;> norm_num [envS, useS, linS, lStar]
  · have hm : min (if s = 0 then (3 : ℝ) else 1) 1 = 1 := by split_ifs <;> norm_num
    rw [hm]
    simp only [welfare_def, welS, sufS_star]
    ring
  · have hb' : b ≠ (4, 0) := by simpa using hb
    simp only [welfare_def, welS_noExit, linS_eq_ind, hb', and_false, if_false, sub_zero]

theorem exit_rejected : ¬ C₁.Justified lNoExit := fun h =>
  h.2 lStar star_feasible (Contract.superior_of_paretoBetter ⟨exitCap.le, 0, (4, 0), by
    simp only [welfare_def, welS_noExit]; norm_num [linS]⟩)

theorem futureHarm : Profession.FutureHarm C₁ (5, 0) (5, 1) lNoWarn lStar where
  client s := by simp only [welfare_def, welS_noWarn]; norm_num [linS]
  victim s := by simp only [welfare_def, welS_noWarn]; split_ifs <;> norm_num
  rest s b _ _ := by simp only [welfare_def, welS_noWarn]; split_ifs <;> norm_num
  prevents := ⟨2, by norm_num [linS], by simp only [welfare_def, welS_noWarn]; norm_num [linS]⟩

theorem futureHarm_rejected : ¬ C₁.Justified lNoWarn := fun h =>
  h.2 lStar star_feasible (Contract.superior_of_paretoBetter futureHarm.paretoBetter)

theorem ownerLiability : Profession.OwnerLiability C₁ (6, 0) lNoOwn lStar where
  client s := by simp only [welfare_def, welS_noOwn]; split_ifs <;> norm_num
  rest s b _ := by simp only [welfare_def, welS_noOwn]; split_ifs <;> norm_num
  gain := ⟨0, (6, 0), by simp only [welfare_def, welS_noOwn]; norm_num [linS]⟩

theorem ownerLiability_rejected : ¬ C₁.Justified lNoOwn := fun h =>
  h.2 lStar star_feasible ownerLiability.superior

theorem burdens : Remedies.Burdens C₁ lStar lBurden where
  no_better s b := by simp only [welfare_def, welS_burden]; split_ifs <;> norm_num
  some_worse := ⟨0, (7, 0), by simp only [welfare_def, welS_burden]; norm_num [linS]⟩

theorem guardianCheckS : Contract.GuardianCheck C₁ (8, 0) (8, 1) lNoGuard lStar where
  ward_le s := by simp only [welfare_def, welS_noGuard]; split_ifs <;> norm_num
  ward_lt s hs := by
    have hs2 : s = 2 := by fin_cases s <;> simp_all [linS]
    subst hs2
    simp only [welfare_def, welS_noGuard]; norm_num [linS]
  others s c _ := by simp only [welfare_def, welS_noGuard]; split_ifs <;> norm_num

theorem guardian_bite : ¬ C₁.bad 0 (8, 0) ∧ C₁.welfare lNoGuard 0 (8, 1) = C₁.welfare lStar 0 (8, 1) := by
  refine ⟨by simp [linS], ?_⟩
  simp only [welfare_def, welS_noGuard]; norm_num [linS]

theorem guardian_rejected : ¬ C₁.Justified lNoGuard := fun h =>
  h.2 lStar star_feasible (guardianCheckS.superior rfl)

abbrev recWorld : World where
  Being := ℕ × Bool
  Entity := Unit
  kind b := if b.2 then .merged else .human
  substrate _ := .body
  place _ := .earth
  gen b := b.1
  sentient _ := True
  party _ := True
  actor b := b.2 = false
  members _ := {(0, false)}
  Right := Unit
  capable _ _ := True
  Liberty := Unit
  Lineage := ℕ × Bool
  lineage b := b
  lives b := by obtain ⟨n, _ | _⟩ := b <;> simp [Kind.Lives]
  entity_backed _ := ⟨(0, false), Set.mem_singleton _⟩
  animal_sentient _ _ := trivial
  animal_not_party b h := by obtain ⟨n, _ | _⟩ := b <;> simp at h
  earth_now _ _ := rfl
  finite_upto T := ((Set.finite_le_nat T).prod Set.finite_univ).subset fun _ hb =>
    Set.mem_prod.2 ⟨hb, Set.mem_univ _⟩
  lineage_kind b b' h := by
    have e : b = b' := h
    rw [e]
  finite_lineage L := (Set.finite_singleton L).subset fun b hb => hb
  lineage_single b b' h _ := h

theorem recLineage (L : ℕ × Bool) : (recWorld.finite_lineage L).toFinset = {L} := by
  ext b
  simp

noncomputable abbrev F₂ : Frame where
  W := recWorld
  key b := b
  gen_key _ := rfl
  place_earth _ := rfl
  sentient _ := trivial
  ind n := (n, false)
  ind_key _ := rfl
  ind_actor _ := rfl
  ch _ := 1 / 2
  ch_pos _ := by norm_num
  st _ := 1 / 2
  standing_split L := by
    show ∑ b ∈ (recWorld.finite_lineage L).toFinset, (1 / 2 : ℝ) = 1 / 2
    rw [recLineage, Finset.sum_singleton]
  copies_equal _ _ _ := rfl
  persons_equal _ _ _ _ := rfl
  animal_lower b _ hb _ := by
    apply le_of_lt
    obtain ⟨n, _ | _⟩ := b <;> simp at hb

noncomputable abbrev C₂ : Contract recWorld := contractOf F₂

theorem copiesShareGen : Contract.CopiesShareGen socWorld := fun b b' h => by
  have e : linS b = linS b' := h
  have e1 := congrArg Prod.fst e
  exact e1

noncomputable def recountS : Population.Recount C₁ C₂ where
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
  u l s L := welS l s L
  uniform₁ _ _ _ := rfl
  uniform₂ _ _ _ := rfl

theorem copies_merged : copies (W := socWorld) (0, 1) = 2 := by
  unfold copies
  have e : (socWorld.finite_lineage (socWorld.lineage (0, 1))).toFinset = {(0, 1), (0, 2)} := copiesS_true 0
  rw [e, Finset.card_pair (by simp)]

theorem copies_rec (a : ℕ × Bool) : copies (W := recWorld) a = 1 := by
  unfold copies
  rw [recLineage, Finset.card_singleton]

theorem kind_rec (a : ℕ × Bool) : recWorld.kind a = .human ∨ recWorld.kind a = .merged := by
  obtain ⟨n, _ | _⟩ := a
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem transfers_one : Contract.Transfers C₁ {(0, 0)} := fun l' hl' τ hτ =>
  ⟨l', hl', fun s b => by
    have h0 := hτ s
    rw [Finset.sum_singleton] at h0
    split_ifs with hb
    · rw [Finset.mem_singleton] at hb
      subst hb
      rw [h0, add_zero]
    · rw [add_zero]⟩

theorem jointSociety_consistent :
    ∃ (W : World) (C : Contract W) (I : Institutions C) (l : C.Law) (F : Fund C) (permits kills bansUse : C.Law → Prop)
      (h : W.Being) (hh : W.kind h = .human) (cap : W.Being → ℝ) (w : ℝ → ℝ) (l₀ l₁ : C.Law)
      (d : C.State → W.Being → ℝ) (G : Finset W.Being) (κ : C.State → ℝ) (host b : W.Being)
      (base : C.State → ℝ) (v : C.State → Fin 4 → ℝ) (go₀ : C.State → Fin 4 → Prop) (nv gv cv : W.Being → ℝ)
      (W₂ : World) (C₂ : Contract W₂) (R : Population.Recount C C₂),

      (∀ a : W.Being, W.kind a = .human ∨ W.kind a = .merged) ∧ (∀ L L' : W.Lineage, C.standing L = C.standing L') ∧
      (∃ a a' : W.Being, a ≠ a' ∧ W.lineage a = W.lineage a' ∧ W.kind a = .merged ∧ copies a = 2) ∧

      Contract.CopiesShareGen W ∧ (∀ a : W₂.Being, W₂.kind a = .human ∨ W₂.kind a = .merged) ∧
      (∀ a : W₂.Being, copies a = 1) ∧ (∀ l' : C.Law, C₂.Justified (R.law l') ↔ C.Justified l') ∧

      C.Justified l ∧ Derived.PremisesV3 C I l ∧ BadMinority C ∧ F.victims.Nonempty ∧
      l ∈ C.OrderL I 2 (C.TRulesV5 I.toLiberties (fun _ _ _ => False) (fun _ _ _ => False) permits kills) ∧
      (∃ l' ∈ C.feasible, l' ∉ C.PaternalismRules I.toLiberties (fun _ _ _ => False) (fun _ _ _ => False)) ∧
      (∃ l' ∈ C.feasible, permits l') ∧ (∃ l' ∈ C.feasible, kills l') ∧
      (∀ l' ∈ C.OrderL I 2 (C.TRulesV5 I.toLiberties (fun _ _ _ => False) (fun _ _ _ => False) permits kills),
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

      Corporations.ControlTogether C I.toControl ∧
      (∃ a a' : W.Being, I.toControl.Same a a' ∧ W.lineage a ≠ W.lineage a') ∧
      (∃ a a' : W.Being, I.toControl.Same a a' ∧ a ≠ a') ∧

      (∃ (N : Population.NeverCreated C 3) (lD : C.Law) (c : W.Being), W.kind c = .human ∧ ¬ N.created l c ∧
        N.created lD c ∧ (∀ s, C.welfare lD s c < 3) ∧ C.Superior l lD ∧ ¬ C.Justified lD) ∧

      (∃ (lN : C.Law) (cost concern : C.State → W.Being → ℝ), AnimalConcern C l lN cost concern ∧
        (∀ s a, cost s a ≤ concern s a) ∧ (∃ s a, cost s a < concern s a) ∧ (∃ s a, 0 < cost s a) ∧
        lN ∈ C.feasible ∧ C.Superior l lN ∧ ¬ C.Justified lN) ∧

      (∀ l' ∈ C.feasible, ¬ bansUse l') ∧ (∃ l', bansUse l' ∧ C.ParetoBetter l l') ∧

      (∃ (lN : C.Law) (Rm : Finset W.Being) (e : ℝ) (base' loss : C.State → W.Being → ℝ),
        Contract.ExitCap C lN l Rm e base' loss ∧ 0 < e ∧ (∃ s, ∃ r ∈ Rm, e < loss s r) ∧ ¬ C.Justified lN) ∧
      (∃ (c v' : W.Being) (lA : C.Law), Profession.FutureHarm C c v' lA l ∧ ¬ C.Justified lA) ∧
      (∃ (cl : W.Being) (lB : C.Law), Profession.OwnerLiability C cl lB l ∧ ¬ C.Justified lB) ∧
      (∃ l' : C.Law, Remedies.Burdens C l l' ∧ ¬ C.Justified l') ∧
      (∃ (k t : W.Being) (lU : C.Law), Contract.GuardianCheck C k t lU l ∧ W.actor k ∧
        (∃ s, ¬ C.bad s k ∧ C.welfare lU s t = C.welfare l s t) ∧ ¬ C.Justified lU) :=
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
    ⟨(8, 0), (8, 1), lNoGuard, guardianCheckS, rfl, ⟨0, guardian_bite.1, guardian_bite.2⟩, guardian_rejected⟩⟩

end Lex.JointSociety
