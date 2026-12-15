import Lex.Assemble
import Lex.JointAll
import Lex.BoundedTransfers

open Finset Filter

namespace Lex.JointAllII

open JointSociety

def InD (k : ℕ × Bool) : Prop := k.2 = false ∧ 2 ≤ k.1 ∧ k.1 ≠ 9

instance (k : ℕ × Bool) : Decidable (InD k) := by unfold InD; infer_instance

noncomputable def envMax (n : ℕ) : ℝ := envS false 0 true n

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

def ReachK (s : Fin 3) (n : ℕ) (x : ℝ) : Prop :=
  (∃ l : LawS, l.animal ≠ 2 ∧ welS l s (n, false) ≤ x) ∧ ∃ l : LawS, l.animal ≠ 2 ∧ x ≤ welS l s (n, false)

theorem ReachK.le_envMax {s : Fin 3} {n : ℕ} {x : ℝ} (h : ReachK s n x) : x ≤ envMax n := by
  obtain ⟨l, -, hl⟩ := h.2
  exact hl.trans (welS_le_envMax l s (n, false))

theorem reachK_self (l : LawS) (hl : l.animal ≠ 2) (s : Fin 3) (n : ℕ) : ReachK s n (welS l s (n, false)) :=
  ⟨⟨l, hl, le_rfl⟩, ⟨l, hl, le_rfl⟩⟩

abbrev LawT := LawS ⊕ (LawS × (Fin 3 → ℕ → ℝ))

def baseT : LawT → LawS
  | .inl l => l
  | .inr q => q.1

def mapT (f : LawS → LawS) : LawT → LawT
  | .inl l => .inl (f l)
  | .inr q => .inr (f q.1, q.2)

@[simp] theorem baseT_mapT (f : LawS → LawS) (x : LawT) : baseT (mapT f x) = f (baseT x) := by
  cases x <;> rfl

noncomputable def welT : LawT → Fin 3 → ℕ × Bool → ℝ
  | .inl l, s, k => welS l s k
  | .inr q, s, k => if InD k then min (q.2 s k.1) (envMax k.1) else welS q.1 s k

noncomputable def sufT : LawT → Fin 3 → ℕ × Bool → ℝ
  | .inl l, s, k => sufS l s k
  | .inr q, s, k => envMax k.1 - welT (.inr q) s k

noncomputable def envT : LawT → Place → ℕ → ℝ
  | .inl l, p, n => envP l p n
  | .inr _, p, n => envP lFree p n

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

def DSet (N : ℕ) : Finset ℕ := (Finset.range N).filter fun n => InD (n, false)

def Balanced (l : LawS) (p : Fin 3 → ℕ → ℝ) : Prop :=
  ∃ N, ∀ s, (∀ n, N ≤ n → InD (n, false) → p s n = welS l s (n, false)) ∧
    ∑ n ∈ DSet N, (p s n - welS l s (n, false)) = 0

def FeasT : LawT → Prop
  | .inl l => l.animal ≠ 2
  | .inr q => q.1.animal ≠ 2 ∧ (∀ s n, InD (n, false) → ReachK s n (q.2 s n)) ∧ Balanced q.1 q.2

theorem FeasT.animal {x : LawT} (h : FeasT x) : (baseT x).animal ≠ 2 := by
  rcases x with l | q
  · exact h
  · exact h.1

theorem welT_inr_D {q : LawS × (Fin 3 → ℕ → ℝ)} (h : FeasT (.inr q)) (s : Fin 3) (n : ℕ) (hn : InD (n, false)) :
    welT (.inr q) s (n, false) = q.2 s n := by
  simp only [welT, if_pos hn]
  exact min_eq_left (h.2.1 s n hn).le_envMax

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

noncomputable abbrev contractT (F : Frame) : Contract F.W :=
  Assemble.assemble LawT {x | FeasT x}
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
    { welfare := fun x s b => welT x s (F.key b), suffering := fun x s b => sufT x s (F.key b)
      share := fun _ _ _ => 0, good := fun _ _ e => e, env := fun x _ p n => envT x p n
      use := fun x _ p n => useT x p n, regen := fun _ _ => 3
      suffering_nonneg := fun x s b => sufT_nonneg x s _
      suffering_sentient := fun _ _ b h => absurd (F.sentient b) h
      welfare_eq := fun x s b => by
        rcases x with l | q
        · show welS l s (F.key b) = envP l (F.W.place b) (F.W.gen b) - sufS l s (F.key b)
          rw [F.place_earth, F.gen_key]
          rfl
        · show welT (.inr q) s (F.key b) = envP lFree (F.W.place b) (F.W.gen b) -
            (envMax (F.key b).1 - welT (.inr q) s (F.key b))
          rw [F.place_earth, F.gen_key]
          show _ = envMax (F.key b).1 - _
          ring
      good_mono_share := fun _ _ _ _ _ => le_rfl, good_mono_env := fun _ _ _ _ h => h
      use_nonneg := fun x _ p n => useT_nonneg x p n, env_nonneg := fun x _ p n => envT_nonneg x p n
      env_step := fun x _ p n => envT_step x p n, regen_mono := fun _ _ _ _ => le_rfl
      budget := fun x _ p n _ _ => by simp [useT_nonneg] }
    (N := { holds := fun x b _ => (baseT x).right = true ∨ F.key b ≠ (0, false)
            free := fun x b _ => (baseT x).liberty = true ∨ F.key b ≠ (0, false)
            inForce := fun x _ => (baseT x).measure = true
            without := fun x _ => mapT (fun l => {l with measure := false}) x
            without_feasible := fun _ _ h _ => FeasT.mapT (keepsD_measure false) h
            Office := Fin 2, coercive := fun _ => True
            checks := fun x o' o => (o' = 1 ∧ o = 0 ∧ (baseT x).check = true) ∨ (o' = 0 ∧ o = 1)
            needs := fun x _ => if (baseT x).check then Set.univ else {0}, Level := Fin 2
            smaller := fun j k => j < k, assigned := fun x _ => (baseT x).level
            smaller_scope := fun _ _ _ => subset_rfl, smaller_irrefl := fun j => lt_irrefl j })

noncomputable abbrev C₃ : Contract socWorld := contractT F₁

noncomputable abbrev C₄ : Contract recWorld := contractT F₂

@[simp] theorem welfare_def (x : LawT) (s : Fin 3) (b : ℕ × Fin 3) : C₃.welfare x s b = welT x s (linS b) := rfl
@[simp] theorem feasible_iff (x : LawT) : x ∈ C₃.feasible ↔ FeasT x := Iff.rfl

theorem welfare_inl (l : LawS) (s : Fin 3) (b : ℕ × Fin 3) : C₃.welfare (.inl l) s b = C₁.welfare l s b := rfl

def DB (b : ℕ × Fin 3) : Prop := b.2 = 0 ∧ 2 ≤ b.1 ∧ b.1 ≠ 9

theorem inD_linS {b : ℕ × Fin 3} : InD (linS b) ↔ DB b := by
  obtain ⟨n, i⟩ := b
  fin_cases i <;> simp [InD, DB, linS]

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

theorem welS_le_star_D (l : LawS) (s : Fin 3) {n : ℕ} (hn : 2 ≤ n) :
    welS l s (n, false) ≤ welS lStar s (n, false) := by
  have hsuf := sufS_nonneg l s (n, false)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hstar : welS lStar s (n + 2, false) = envS true 1 true (n + 2) := by
    simp only [welS, sufS_star, sub_zero]; rfl
  rw [hstar]
  obtain ⟨r, m, c, v, y, e, a, x, w, o, u, g⟩ := l
  rcases n with _ | n
  ·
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

theorem reachK_of_feas {x : LawT} (hx : FeasT x) (s : Fin 3) {n : ℕ} (hn : InD (n, false)) :
    ReachK s n (welT x s (n, false)) := by
  rcases x with l | q
  · exact reachK_self l hx s n
  · rw [welT_inr_D hx s n hn]
    exact hx.2.1 s n hn

theorem reachK_of_withinReach {s : Fin 3} {n : ℕ} (hn : InD (n, false)) {x : ℝ}
    (h : Contract.WithinReach C₃ s (n, 0) x) : ReachK s n x := by
  have hk : linS (n, (0 : Fin 3)) = (n, false) := by simp [linS]
  obtain ⟨⟨y₁, hy₁, h₁⟩, ⟨y₂, hy₂, h₂⟩⟩ := h
  rw [welfare_def, hk] at h₁ h₂
  obtain ⟨⟨l₁, hl₁, e₁⟩, -⟩ := reachK_of_feas hy₁ s hn
  obtain ⟨-, ⟨l₂, hl₂, e₂⟩⟩ := reachK_of_feas hy₂ s hn
  exact ⟨⟨l₁, hl₁, e₁.trans h₁⟩, ⟨l₂, hl₂, h₂.trans e₂⟩⟩

theorem eq_of_DB {b : ℕ × Fin 3} (hb : DB b) : b = (b.1, 0) := by
  obtain ⟨n, i⟩ := b
  obtain ⟨hi, -⟩ := hb
  simp only at hi
  subst hi
  rfl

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

noncomputable def pAdd (x : LawT) (G : Finset (ℕ × Fin 3)) (τ : Fin 3 → ℕ × Fin 3 → ℝ) (s : Fin 3) (n : ℕ) : ℝ :=
  welT x s (n, false) + if (n, (0 : Fin 3)) ∈ G then τ s (n, 0) else 0

theorem linS_ind (n : ℕ) : linS (n, (0 : Fin 3)) = (n, false) := by simp [linS]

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
